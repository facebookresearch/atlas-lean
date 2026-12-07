# Hopf bifurcations of the endemic equilibrium for `W < 0`

**Hopf bifurcations of the endemic equilibrium for `W < 0`** (Della Marca, d'Onofrio, Sensi
and Sottile, Theorem 2, second part). Let `P` be admissible parameters with `𝓡₀ > 1`, `γ < γ_c`
and `W = hopfIndex P < 0`, and write `P_k` for `P` with switching rate `k` (which leaves `E*`
unchanged). There are rates `0 < k₁ < k₂` such that:

1. `E*` is linearly stable for `P_k` if `0 < k < k₁` or `k > k₂`, and linearly unstable if
   `k₁ < k < k₂`;
2. at `k = k₁` and at `k = k₂`, `a₂ > 0`, the eigenvalues of the linearization at `E*` are
   exactly `-a₁`, `iω` and `-iω` with `ω = √a₂`, and `iω` is a simple root of the
   characteristic polynomial;
3. at `k = k₁` and at `k = k₂` there are a curve `λ` of eigenvalues of the linearizations of
   `P_k` at `E*` for `k` near `kᵢ`, with `λ(kᵢ) = iω`, and `λ'` such that `λ` has derivative `λ'`
   at `kᵢ` and `Re λ' ≠ 0`;
4. if the Hopf theorem `HopfBifurcationTheorem 3` holds, then at `k = k₁` and at `k = k₂`, for
   every `ε > 0` there are a rate `k'` with `|k' - kᵢ| < ε` and a nonconstant `T`-periodic
   solution `c` of the model with parameters `P_{k'}`, with `|T - 2π / ω| < ε`, that stays within
   `ε` of `E*`.

## Sources

- Della Marca, d'Onofrio, Sensi and Sottile (2023), arXiv:2303.14248v1, Section 3, Theorem 2 and its proof (the roots `k₁ < k₂` of `f`, the non-zero speed `f'(kᵢ) = ±√Δ` and the Hopf bifurcations at `kᵢ`); Marsden and McCracken (1976) (the Hopf theorem stated as `HopfBifurcationTheorem`).
