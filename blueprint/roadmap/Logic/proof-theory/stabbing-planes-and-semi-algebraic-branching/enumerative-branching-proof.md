# Enumerative Branching Proof

A finite rooted enumerative branching proof. Nodes are paths of integer child labels;
`[]` is the root and `v ++ [b]` is the unique possible child of `v` labelled by `b`.
The defining rules are: the root carries `K`; at each nonempty node the branching
direction is nonzero and the rational bounds enclose every value of the branching linear
form; at each nonempty node there is exactly one child for each integer in the bounds,
and every actual child label lies in its parent's bounds; each actual child carries the
corresponding integer hyperplane slice of its parent; a leaf is empty or has an
integer-free branching interval. Directions and bounds at childless empty nodes are
unused.
