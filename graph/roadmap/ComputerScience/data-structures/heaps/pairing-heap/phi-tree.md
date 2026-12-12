# Phi Tree

The real-valued potential on Mathlib `BinaryTree α`, defined by
`phiTree .nil = 0` and
`phiTree (.node x l r) =
Real.logb 2 ((numNodes (.node x l r) : ℝ)) + phiTree l + phiTree r`.
The node arguments are in Mathlib's order `x`, `l`, `r`, and the
logarithm argument is the cast of `numNodes` of the whole node.
(T. Nipkow (ed.), *Functional Data Structures and Algorithms*,
§23.3.)
