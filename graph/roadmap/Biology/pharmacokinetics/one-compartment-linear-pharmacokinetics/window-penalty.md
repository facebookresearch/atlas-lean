# Window penalty functional

For a concentration profile `s`,
`∫_{(0, T)} f₁(s(t)) dt + ∫_{(t₀, T)} f₂(s(t)) dt` with the ceiling penalty `f₁` and the floor
penalty `f₂`; the second integral is over the empty set when `t₀ ≥ T`. Each integral is a Bochner
integral, which takes Lean's value `0` when its integrand is not integrable.

## Sources

- A. Kovtanyuk, C. Kuttler, K. Koshel and A. Chebotarev, *Inverse extremal problem for an anti-tumor therapy model*, arXiv:2407.08345 (2024), Section 4, Problem (P_ε), https://doi.org/10.48550/arXiv.2407.08345.
