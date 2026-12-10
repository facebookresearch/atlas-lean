# Adjoint state

For rates `P`, squared noise intensities `σsq`, a set `Ω ⊆ ℝ²`, a final
time `T`, a control `U`, a terminal penalty `K` and a running penalty `G`, a map
`q : ℝ → ℝ² → ℝ` with fields `Dq`, `D2q` is a weak solution of the adjoint equation
`-∂ₜq - F(x, U) · ∇q - ½ ∑ⱼ σⱼ²(x, U) ∂ⱼ²q + G = 0` in `Q = (0, T) × Ω` with
`q(T) = -K` and `(σⱼ² ∂ⱼq)ⱼ · n̂ = 0` on `∂Ω` if

* `K ∈ L²(Ω)`, `q ∈ C([0, T]; L²(Ω))` (`MemCSobolev 0`), `q ∈ L²(Q)`, and `Dq j`, `D2q j` lie in
  `L²(Q)` for every `j`;
* for almost every `t ∈ (0, T)` and every `j`, `Dq j t` is the weak partial derivative `∂ⱼ(q t)`
  and `D2q j t` the weak second partial derivative `∂ⱼ²(q t)` on `Ω` (`IsWeakDerivOn` with the
  multi-indices `Pi.single j 1` and `Pi.single j 2`);
* for every test function `ψ` on `ℝ²` (`IsTestFunctionOn univ`) and every `t ∈ [0, T]`,
  `∫_Ω q(t) ψ = -∫_Ω K ψ - ∫ₜᵀ ∫_Ω (G ψ - ψ F · Dq + ½ ∑ⱼ Dⱼq ((∂ⱼσⱼ²) ψ + σⱼ² ∂ⱼψ)) dx dτ`,
  with `F` and `σⱼ²` evaluated at `U(τ)` and `∂ⱼσⱼ²` the classical partial derivative
  `partialDeriv j` of `x ↦ σⱼ²(x, U(τ))`.

The test functions `ψ` need not vanish on `∂Ω`. Integrals are Lebesgue integrals, `0` for an
integrand that is not integrable.

## Sources

- C. Parkinson and S. Roy, "A Fokker-Planck framework for control of epidemics", arXiv:2601.20181, Section 3, the adjoint equation (17) with its zero-flux boundary condition and Proposition 3.1.
