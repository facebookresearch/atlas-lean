# Is LUB ex Ante Revenue div anonymous Pricing Revenue

The least upper bound of the ratios `EAR / AP` over all finite families of independent,
nonnegative regular probability laws with positive `AP` is `ρ`. The numerator is the ex ante
relaxation, not the optimal auction’s revenue. The result does not assert that a finite
family achieves the ratio.

## Sources

- S. Alaei, J. Hartline, R. Niazadeh, E. Pountourakis and Y. Yuan, “Optimal auctions vs. anonymous pricing,” arXiv:1507.02615v1, Theorem 1.1 (p. 2). Section 2, equations (2) and (3), writes the per-instance benchmarks as maxima. Here both are suprema; no maximizing price or allocation of sale probabilities is assumed. The constant is the symbolic `1 + V(Q⁻¹(1))` with threshold above one. In this library `Real.exp 1 < alaeiRho`.
