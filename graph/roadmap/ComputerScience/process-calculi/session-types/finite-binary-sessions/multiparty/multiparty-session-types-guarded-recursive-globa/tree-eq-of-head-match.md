# Tree Eq of head Match

Two recursive types whose head normal forms match, with tree-equal continuations, are
tree-equal. Unlike `RecType.treeEq_iff_head`, this direction needs no closedness or
guardedness.
