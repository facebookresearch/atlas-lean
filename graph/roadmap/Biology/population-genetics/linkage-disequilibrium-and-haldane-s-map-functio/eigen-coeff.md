# Coefficients of the diagonalising transformation

**Coefficients of the diagonalising transformation** (von Wangenheim, Baake and Baake 2010,
Theorem 6). For crossover probabilities `ρ` and sets `G ⊆ H` of links, `c(G, G) = 1` and, for
`H ⊋ G`, `c(G, H) = (∑_{H ⊋ K ⊇ G} c(G, K) z(K, H)) / (λ_G - λ_H)`, by recursion on `|H|`;
`c(G, H) = 0` unless `G ⊆ H`. The quotient uses Lean's convention `x / 0 = 0`; when every
`ρ_k > 0` and `∑_k ρ_k ≤ 1`, the denominators `λ_G - λ_H` are nonzero
(`eigenvalue_lt_eigenvalue`).
