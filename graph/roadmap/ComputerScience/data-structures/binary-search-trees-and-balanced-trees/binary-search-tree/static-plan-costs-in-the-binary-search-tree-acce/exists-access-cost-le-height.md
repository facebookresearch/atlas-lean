# Exists access cost le height

A request can be served without changing the tree, at normalized cost at most its
Mathlib `BinaryTree.height`. This height counts nodes, including the root; the construction
follows child edges and pays for one fewer edge than the number of visited nodes.
