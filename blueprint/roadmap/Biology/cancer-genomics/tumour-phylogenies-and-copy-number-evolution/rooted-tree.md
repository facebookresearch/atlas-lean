# Rooted tree given by parent pointers

A root, a parent map with the convention that the
root is its own parent, and a rank in `ℕ` that strictly decreases from every non-root node to its
parent, so that following parents from any node reaches the root and no cycle occurs. The edges are
the pairs `(parent v, v)` with `v ≠ root`.
