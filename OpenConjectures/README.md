# OpenConjectures

Source-checked mathematical statements and the supporting definitions they use. Each unproved target
is a closed `def` of type `Prop`: importing it supplies no proof of the claim, and no conjecture is
assumed or proved here. The library holds no `theorem_wanted`, `sorry` or axiom. Supporting
definitions are fully implemented, and lemmas about them (small cases checked by proof, for example)
are proved; they are not conjectures. A shared helper-only file has an empty `statements` list, not a
fake target. It still requires the same source review, byte binding, upstream notices and licenses;
the compiled inventory checks that it defines no closed propositions, including inductive types.
Closed `structure`, `class` and `inductive` propositions must instead be expressed as reviewed
`def` targets; parameterized proposition-valued helpers remain allowed.

Some sources pose questions without proposing an answer. Such files explicitly label any selected
answer case; encoding that case neither answers the question nor attributes that view to the source.

- Only `OpenConjecturesTest` imports this library; it may import `MathlibExt`, `CSLibExt`,
  `PhyslibExt` and `Domains` ([Library roles](../REVIEWING.md#library-roles)).
- It is built, audited and checked for declaration collisions with the other libraries, but it is not
  a default target. Wiki generation and dependency extraction exclude both conjecture libraries, and
  the compiled Autoform library index does not include them. No graph pages or proof credit are
  generated for these statements. Autoform's source snapshot used to validate existing page links
  may still read their bytes.
- Every Lean file has a record in [`provenance/open-conjectures.json`](../provenance/open-conjectures.json),
  checked by `scripts/check_open_conjectures_provenance.py` in `scripts/check.sh preflight`. A record
  pins the file's SHA-256, the immutable public upstream code it was copied from (repository, commit,
  path, file hash, license file under `LICENSES/` and the notice kept in the file), and a source review
  of its definitions and any conjectures it states: the sources compared and a clause-by-clause summary, with status
  `faithful`. The record lists exactly the closed propositions the file defines: after the build,
  `scripts/check.sh build` compares, module by module, the definitions Lean compiled whose type is
  `Prop` with the record (preflight checks only explicit `: Prop` signatures).
  Historical status or adequacy labels from an upstream are informational and never replace the
  review. Statements that are unreviewed, refuted, degenerate or a different claim are left out.

Conjectures arrive in small, source-coherent pull requests, with one provenance record per source file
and an individual comparison for every closed target. With the first Lean file, add `OpenConjectures` and `OpenConjecturesTest` to the source-diagnostic scanner
roots (`.github/workflows/source-diagnostics.yml`, `scripts/test_week2_ci.py`): the scanners reject a
root with no Lean file, and a test requires the roots once the library has one.
