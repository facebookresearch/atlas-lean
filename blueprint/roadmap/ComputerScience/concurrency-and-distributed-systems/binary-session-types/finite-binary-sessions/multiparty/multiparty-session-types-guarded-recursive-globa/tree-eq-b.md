# Tree Eq B

Decision procedure for `TreeEq` on closed guarded recursive types
(`treeEqB_iff`); it checks neither closedness, guardedness nor label validity. It explores
the pairs of graph nodes reachable from the two roots, starting with no pair marked checked.
The exploration bound is derived from the two graph sizes: each pair is checked once.
Matching actions push one continuation pair; matching choices push one pair per branch
entry of the first resolved choice head; matched completions push none.
