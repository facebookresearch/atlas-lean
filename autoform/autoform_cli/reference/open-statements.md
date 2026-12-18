# Autoform open statements

## Open statements

By default a project runs the strict policy: CI rejects every `sorry`, so a
theorem's statement lands only with its proof, and a statement waits until the
proof's prerequisites are proved. `open_statements: allowed` in
`roadmap/README.md` lets a theorem's statement land with a `sorry` proof. Such
an article, a theorem whose statement is formalized and whose proof is not, is
an open statement; CI audits it only through the declarations its `lean:` names.
A proof that uses open statements compiles and records `proof: formalized`, but
is reported as conditionally proved, never fully proved. Status, `work`, and the
site derive that from the Markdown dependencies and CI from what the Lean uses,
so CI can print `sorry-free` for an article the site shows as conditional. CI is
never the looser of the two: a Lean reach the Markdown does not declare fails.

State every theorem as a `theorem` with a `sorry` proof, not with
`theorem_wanted` or `proof_wanted`. A dependent can cite the `sorry` proof, but
not a wanted placeholder: `theorem_wanted foo : T` declares a private `def` of
type `ProofWanted T`, not a theorem of `T`. Readiness still counts a
prerequisite that records `statement: formalized` against a wanted target as
stated, so restate or prove such a prerequisite before a dependent cites it.

What is open:

- A retracted theorem (`statement: retracted`) stays open, `sorry` or not,
  until Formalize restates and proves it or the marker and `lean:` are removed.
- A theorem never stated is not open even with `lean:`; CI rejects its `sorry`.
- A definition is never open: CI rejects a `sorry` in it, and its statement
  phase waits until its proof prerequisites are stated. What rests on a
  retracted definition assumes the open statements its body reaches.
- A module catalog is never open, even while pending: CI rejects a `sorry` in
  a declaration only it lists and nothing assumes it, though what rests on one
  with `lean:` assumes the open statements its own dependencies reach.

Turn the policy back off only once no open statement remains: strict status
shows a proof resting on one as proved, not conditional.

Write an open statement's proof as exactly `sorry`: never in its type, a helper,
a definition or a `where` clause, never inherited from outside the root package,
and never as one case of a recursive proof, since Lean-generated auxiliaries
count as helpers. `lake build --wfail` and `warningAsError` cannot be combined
with open statements.
