# Almost-sure limits of the site frequency spectrum at a fixed time and at a fixed size

Let `a > 0` be the rate of the exponential lifetimes, `ν > 0` the mutation rate and `u` an
offspring law with mean `m = offspringMean u > 1` and finite third moment (`∑_k k³ u_k`
summable), and let `λ = growthRate a u = a (m - 1)`. Then for `noiseLaw u`-almost every `ω`
that survives (`Survives a ω`):

1. `e^{-λ t} Z(t)` converges to `Y = martingaleLimit a u ω` as `t → ∞`;
2. for every `j ≥ 1`, `e^{-λ t} S_j(t) → ν Y c_j` as `t → ∞`, where
   `c_j = ∫_0^∞ e^{-λ s} p_j(s) ds` (`sfsConstant λ (sizeProb a u) j`);
3. for every `j ≥ 1`, `S_j(τ_N) / N → ν c_j` as `N → ∞`;
4. `e^{-λ t} M(t) → ν Y c_M` with `c_M = ∫_0^∞ e^{-λ s} (1 - p_0(s)) ds`
   (`burdenConstant λ (sizeProb a u)`);
5. `M(τ_N) / N → ν c_M`.

## Sources

- E. B. Gunnarsson, K. Leder and X. Zhang, Stoch. Process. Appl. 182 (2025) 104565, arXiv:2307.03346, Section 2.3 (the limit `Y`), Theorem 1, Eqs. (5) and (7), and Proposition 2, Eqs. (9) and (10).
