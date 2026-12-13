# Fold of a rooted ordered tree

For `f : α → List β → β`, `foldTree f` sends the tree with
root label `a` and child subtrees `c₁, …, cₖ` to `f a [foldTree f c₁, …, foldTree f cₖ]`.
