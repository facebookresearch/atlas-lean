# Well-formed turning-cost instance

An instance $(n, E, C, a, b)$ is well formed when its
edges are valid, no two entries of $C$ have the same vertex and the same unordered pair of edges
(the triples $(v, \min(i, j), \max(i, j))$ of the entries $(v, i, j, p, q)$ of $C$ are pairwise
distinct), every entry $(v, i, j, p, q)$ of $C$ has $q > 0$, and $b > 0$.

## Sources

- J. A. Ellis-Monaghan, A. McDowell, I. Moffatt and G. Pangborn, *DNA origami and the complexity of Eulerian circuits with turning costs*, arXiv:1309.4662 (2013), Problem 2 (Section 2).
