# Merge

Merge for a linearly ordered `α`, defined by
`merge .nil hp = hp`, `merge hp .nil = hp`, and
`merge (.node x hsx r1) (.node y hsy r2) =
link (.node x hsx (.node y hsy .nil))`. In the node-node case, both
right subtrees `r1` and `r2` are discarded.
(H. Brinkop and T. Nipkow, "Pairing Heap", AFP 2016,
`Pairing_Heap_Tree.thy`, `merge`.)
