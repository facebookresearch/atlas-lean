# Compatibility for labels of one positive length

Suppose that every label of `σ` has
length `L > 0` and that the query is the concatenation of blocks `b₀, …, b_{h-1}`, each of length
`L`. Then `(G, σ)` has a path compatible with the query exactly when `G` has a path `p` with `h`
vertices that reads equal blocks at equal vertices: `p[i] = p[j]` implies `bᵢ = bⱼ`.

## Sources

- R. Dondi, G. Mauri and I. Zoppis, "Complexity issues of string to graph approximate matching", arXiv:2001.01961 (2020), Section 3, proofs of Lemmas 1 and 2 (edits cannot change lengths, and a vertex visited twice reads the same edited label).
