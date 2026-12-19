# Phi

The skew-heap potential, as an integer: `Phi .leaf = 0` and
`Phi (.node l a r) = Phi l + Phi r + (rh l r : ℤ)`, the number of
nodes whose left subtree has fewer labelled nodes than their right
subtree. (T. Nipkow, "Amortized Complexity", AFP 2014,
`Skew_Heap_Analysis.thy`.)
