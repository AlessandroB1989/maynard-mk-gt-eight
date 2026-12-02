"""Verify the explicit witness for Maynard’s variational constant."""
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

root = Path(__file__).resolve().parent
cache = root / ".deps"
src = Path(os.environ.get("PRIME_GAPS_SRC", cache / "PrimeGapsLib")).resolve()
project = Path(os.environ.get("FORMAL_CONJECTURES_SRC", cache / "formal-conjectures")).resolve()

def checkout(path, url, revision):
    if not path.exists():
        path.parent.mkdir(parents=True, exist_ok=True)
        subprocess.run(["git", "init", "-q", str(path)], check=True)
        subprocess.run(["git", "fetch", "--depth=1", url, revision], cwd=path, check=True)
        subprocess.run(["git", "checkout", "--detach", "FETCH_HEAD"], cwd=path, check=True)
    actual = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=path, text=True).strip()
    if actual != revision:
        sys.exit(f"Unexpected revision in {path}: {actual}, expected {revision}")

checkout(src, "https://github.com/AxiomMath/PrimeGapsLib.git", "1faa7b14e82ddebc2772dfb9153922f01b106477")
checkout(project, "https://github.com/google-deepmind/formal-conjectures.git", "9097e2f90e66d2f6244209cb1c07f7120d17ec53")
if sys.argv[1:] != ["--lake-env"]:
    env = dict(os.environ, PATH=str(Path.home() / ".elan/bin") + ":" + os.environ["PATH"])
    if not (project / ".lake/packages/mathlib/.lake/build/lib/lean/Mathlib.olean").is_file():
        subprocess.run(["lake", "exe", "cache", "get"], cwd=project, env=env, check=True)
    sys.exit(subprocess.run(["lake", "env", sys.executable, __file__, "--lake-env"],
                            cwd=project, env=env).returncode)

with tempfile.TemporaryDirectory(prefix="lean-968-") as tmp:
    build = Path(tmp)
    paths = [str(Path(p).resolve()) for p in os.environ["LEAN_PATH"].split(":")]
    os.environ["LEAN_PATH"] = ":".join([str(build), *paths])
    seen = set()

    def compile_module(name):
        relative = Path(*name.split(".")).with_suffix(".lean")
        file = src / relative
        if name in seen or not file.is_file():
            return
        seen.add(name)
        for dep in re.findall(r"^(?:(?:public|meta) )*import\s+(\S+)", file.read_text(), re.M):
            compile_module(dep)
        obj = (build / relative).with_suffix(".olean")
        obj.parent.mkdir(parents=True, exist_ok=True)
        subprocess.run(["lean", "-o", obj, relative], cwd=src, check=True)

    compile_module("PrimeGapsTheory.Variational.MkVerified")
    subprocess.run(["lean", "-o", build / "Erdos968Product.olean", "Erdos968Product.lean"],
                   cwd=root, check=True)
    subprocess.run(["lean", "Erdos968Maynard.lean"], cwd=root, check=True)
