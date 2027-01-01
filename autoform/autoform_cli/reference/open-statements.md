# Autoform open statements

## Open statements

By default a project runs the strict policy: CI rejects every `sorry`, so a
theorem's statement lands only with its proof. `open_statements: allowed` in
`roadmap/README.md` lets it land with a `sorry` proof instead. Such a theorem,
stated but not proved, is an open statement.

A proof that uses one compiles and records `proof: formalized`, but is reported
as conditionally proved, never fully proved. Status, `task` and the site derive
this from the Markdown dependencies, and CI from what the Lean uses. So CI may
print `sorry-free` for an article the site shows as conditional, but it fails
when the Lean reaches an open statement the Markdown does not declare.

Write an open statement as a `theorem` whose whole proof is `sorry`. In the article's
[annotation](links.md), give the theorem's Lean name and set `status` to `stated`, so that CI
expects its `sorry`. CI rejects one anywhere else: in the theorem's type, a helper, a
definition, a `where` clause, one case of a recursive proof, or code from outside the root
package. `lake build --wfail` and `warningAsError` cannot be combined with open statements.

Do not use `theorem_wanted` or `proof_wanted`: each declares a private
placeholder, which no dependent can cite. Readiness still counts an article that
records `statement: formalized` against one as stated, so restate or prove it
before a dependent cites it.

What counts as open:

- A retracted theorem (`statement: retracted`) stays open, `sorry` or not, until
  it is restated and proved, or its status and `lean` name are removed.
- A theorem never stated is not open, even with a `lean` name, so CI rejects its
  `sorry`.
- A definition or a module catalog is never open: CI rejects a `sorry` in a
  definition, or in a declaration only a catalog lists. What rests on a
  retracted definition, or on a catalog with `lean` names, assumes the open
  statements that one reaches.

Turn the policy off only once no open statement remains, since strict status
shows a proof that rests on one as proved.
