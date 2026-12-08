# Enumerative Branching Proof

A finite rooted enumerative branching proof. Nodes are paths of integer child labels;
`[]` is the root and `v ++ [b]` is the unique possible child of `v` labelled by `b`.
The defining rules are: the root carries `K`; at each nonempty node the branching
direction is nonzero and the rational bounds enclose every value of the branching linear
form; at every node, the child labels are exactly the integers between its rational
bounds, inclusive; each actual child carries the corresponding integer hyperplane slice of
its parent; a leaf is empty or has an integer-free branching interval. At an empty leaf the
interval contains no integer, and its direction is unused.
