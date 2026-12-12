# Get Min

The `Option`-valued root label of a binary tree, defined by
`getMin .nil = none` and `getMin (.node x l r) = some x` for every
`l` and `r`. (H. Brinkop and T. Nipkow, "Pairing Heap", AFP 2016,
`Pairing_Heap_Tree.thy`, `get_min`; the `none` case is the
totalization here.)
