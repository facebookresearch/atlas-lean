# Remaining Atlas development material

Part of [#5408](https://github.com/facebookresearch/atlas-lean/issues/5408).
The Formal Conjectures migration and the CPython listsort migration in
[PR #1315](https://github.com/facebookresearch/atlas-lean/pull/1315) do not
retire every development under `Atlas/`.

## StatisticalMechanics

Retired. `Atlas/StatisticalMechanics/` is no longer in the tree. The
[statistical-mechanics migration record](statistical-mechanics-migration.md)
maps each ported source file to its root module, gives every Lean file under
`Code/` that was not ported its category, and links the development as archived
at revision `b3e6456f202e219dc2713f0ef14afb0f7a4c9c2d`, from which a later port
can restore any of those files.

## CDISProbability

[`Atlas/CDISProbability/`](../../Atlas/CDISProbability/README.md) is also outside
the root Lake build. It is a separate Lean/Mathlib 4.34.0 package with `Code.*`
modules in namespace `CDIS`; it does not import the root extension libraries.
Its [notice](../../Atlas/CDISProbability/NOTICE.md), source chapters, roadmap,
and verification tooling must accompany any migration or documented archive.

Inventory at upstream main `49fb838d2859c4cd95077ad36d5948a6a953b68b`:
139 tracked files, including 17 `Code` Lean modules, three verification Lean
modules, 111 roadmap files, and the build/provenance assets. These counts are a
revision-specific inventory, not proof or migration coverage.

Disposition work still required:

- Reconcile the course statements and existing root/Mathlib providers named by
  the roadmap; do not create duplicate APIs where canonical declarations suffice.
- Select reusable probability, measure-theory, and analysis material for the
  corresponding subjects in `MathlibExt`, with focused `MathlibExtTest` clients.
  Review each statement and its hypotheses before choosing its final path.
- Replace the generic module prefix and port the selected modules to the current
  root toolchain. Preserve the `CDIS` public names where appropriate, source
  attribution, corrected course statements, and verification provenance.
- Give examples, verification tooling, and unresolved development material an
  explicit test/tooling destination or documented archival disposition. Preserve
  the immutable source references and notice; do not silently discard them.

No CDIS file is moved or newly admitted to the root build by either batch. Its final
module-by-module destinations or archive are pending in #5408.

## Completion boundary

Keep #5408 open until the two remaining directories (`Atlas/CPythonListsort/`,
which PR #1315 moves, and `Atlas/CDISProbability/`) have documented destinations
or archival dispositions and `Atlas/` is retired as a development directory.
Approval or completion of the CPython batch alone does not meet that boundary.
