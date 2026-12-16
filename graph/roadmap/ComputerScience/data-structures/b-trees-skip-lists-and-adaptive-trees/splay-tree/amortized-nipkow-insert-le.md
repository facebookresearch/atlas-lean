# Amortized cost of the book's insert is at most `4 log₂ n + 2`

Inserting into an
`n`-node tree costs, in the amortized sense, at most `4 log₂ n + 2` in this file's
rotation-based cost model (rotations, or 1 if none; `potential` sums `log₂` of
subtree sizes): the splay contributes at most `3 log₂ n + 1`, and the new root adds
at most `log₂ n + 1` of potential (the new subtree of the old root contributes at
most `log₂ n`, and the new tree is at most one node larger). No search-tree
ordering is needed. This is the repo's analogue of the FDSA/AFP `A_insert` bound,
not FDSA's statement: AFP's `amor_insert` proves `4 * log 2 (size1 t) + 2` in AFP's
own time-function and potential model.
