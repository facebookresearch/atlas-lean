# Greedy Min Vec

A chosen family of **greedy successive minima vectors** of a real positive definite
`g × g` matrix `Y`: `hY.greedyMinVec k` minimizes `Q(x) = ᵗx Y x` over the integral vectors
outside the span of `hY.greedyMinVec i` for `i < k` (`Matrix.PosDef.isGreedyMinima_greedyMinVec`).

## Sources

- O. Regev, *Lattices in computer science*, lecture notes, Tel Aviv University, Fall 2004, Lecture 1, §3, Definition 7, p. 5, and Claim 7, p. 6 (a greedy variant).
