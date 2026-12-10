# Rtree Leaf Law

Given the state `b` at the root of a rooted subtree, the law of its leaf states: a leaf
takes `b`; at a node with children `l` and `r` on edges of weights `a` and `b'`, each child's
state is drawn by `edgeStep` from `b`, and the leaves of `l` and of `r` take their states from
those subtrees' laws, drawn independently.
