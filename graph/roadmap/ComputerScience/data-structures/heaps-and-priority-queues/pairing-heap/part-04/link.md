# Link

Link two nonempty nodes, for `[LinearOrder α]`, by

`link (.mk x1 hs1) (.mk x2 hs2) =`
`if x1 < x2 then .mk x1 (.mk x2 hs2 :: hs1)`
`else .mk x2 (.mk x1 hs1 :: hs2)`.

Thus the second branch is taken whenever `¬ x1 < x2`, including
`x1 = x2`: the second stored root remains the root and the first node is
prepended to its child list. There is no invariant premise.
