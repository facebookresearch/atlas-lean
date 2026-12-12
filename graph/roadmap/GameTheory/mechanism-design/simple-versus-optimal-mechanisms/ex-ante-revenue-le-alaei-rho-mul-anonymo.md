# Ex Ante Revenue le alaei Rho mul anonymous Pricing Revenue

For a finite family of independent probability laws on `[0, ∞)` with concave raw revenue
curves on `(0, 1]`, the ex ante relaxation is at most `ρ` times the common-price benchmark.
Neither supremum must be attained and the comparison does not divide by the benchmark.

## Sources

- S. Alaei, J. Hartline, R. Niazadeh, E. Pountourakis and Y. Yuan, “Optimal auctions vs. anonymous pricing,” arXiv:1507.02615v1, Theorem 1.1 (p. 2). Section 2, equations (2) and (3), writes the per-instance benchmarks as maxima. Here both are suprema; no maximizing price or allocation of sale probabilities is assumed. The constant is the symbolic `1 + V(Q⁻¹(1))` with threshold above one. In this library `Real.exp 1 < alaeiRho`.
