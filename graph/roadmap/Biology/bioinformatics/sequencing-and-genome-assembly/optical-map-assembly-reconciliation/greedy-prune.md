# Greedy Prune

Given a finite family `E` on vertices with decidable equality and any scan list `L`,
start with `∅`. In list order insert `v` exactly when it belongs to some edge in `E`
disjoint from the vertices kept so far. Return the final set of kept vertices.
