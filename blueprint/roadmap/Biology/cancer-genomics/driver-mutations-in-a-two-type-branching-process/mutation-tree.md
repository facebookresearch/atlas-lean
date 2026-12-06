# Mutation tree

A rooted tree on the nodes `0, …, n` (`Fin (n + 1)`) with root `0`, given
by its parent map: `parent i` is the parent of node `i ≠ 0`, the root is its own parent (a
convention), and every node reaches the root by taking parents repeatedly, so that the parent map
has no cycle other than the root's loop.

## Sources

- V. Tsyvina, A. Zelikovsky, S. Snir and P. Skums, PLoS Computational Biology 16(11) (2020) e1008454, PMC7728263, Section 2.1 ("Time-aware phylogenetic model"): a mutation tree with vertex `0` the root and mutations `0, …, n`; encoding by a parent map is original to this formalization.
