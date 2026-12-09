# Remaining Atlas development material

Part of [#5408](https://github.com/facebookresearch/atlas-lean/issues/5408).
The Formal Conjectures migration did not retire every development that lived
beside the root libraries. Each of the three that remained is now retired: its
Lean files are ported into the root libraries, and the rest of the development
is kept at a fixed revision.

## StatisticalMechanics

Retired. The
[statistical-mechanics migration record](statistical-mechanics-migration.md)
maps each ported source file to its root module, gives every Lean file under
`Code/` that was not ported its category, and links the development as archived
at revision `b3e6456f202e219dc2713f0ef14afb0f7a4c9c2d`, from which a later port
can restore any of those files.

## CPythonListsort

Retired. The [CPython listsort migration record](cpython-listsort-migration.md)
maps each of its 117 Lean modules to its `CSLibExt` module, records the changes
the port to the root toolchain needed, and links the development, with its
roadmap, pinned sources and verification scripts, as archived at revision
`257af1d307d1ca9a6b5fe7c96b20d70592305014`.

## CDISProbability

Retired. The [CDIS probability migration record](cdis-probability-migration.md)
maps each of its 17 `Code` modules to its `MathlibExt` module, lists the two
declarations replaced by existing ones, accounts for the verification modules,
roadmap, sources and notice, and links the development as archived at revision
`58bec24aac8a2424ce558edca81652a2ccb07fd0`.

## Completion boundary

Met: every remaining directory has a documented destination or archival
disposition, and the development directory is gone from the tree.
