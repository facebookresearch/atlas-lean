# Convergence of each solution of the SIRS epidemic population game with dynamic payoffs

Let the data of the game be admissible, with `σ, γ, ω, υ > 0` and `σ < β 0`, and let the revision
protocol `T` take values in `[0, T̄]` on the simplex, be Nash stationary, be `δ`-passive with
storage function `S` and dissipation function `P`, and satisfy (10d). Every solution
(`IsSolution`) with `I(0) > 0` has a cluster point in `𝔼*` as `t → ∞`, all of its cluster points
lie in `𝔼*`, `(I, R, x)(t) → (I*, R*, x*)`, `dist(q(t), 𝔔*) → 0` and `𝓑(t) → β*`, and for every
`ε > 0`, eventually `x(t) ⬝ᵥ r(t) ≤ c* + ζ₁* β* + ε`, where `r = q β + r*` and `ζ₁* = Data.qUpper`
(`0` outside Case II). This is the convergence part of item 3 of
`Domains.Biology.Epidemiology.EpidemicPopulationGameEDM.convergence_to_optimal_endemic_equilibrium`.

## Sources

- N. C. Martins, J. Certório and R. J. La, *Epidemic population games and evolutionary dynamics*, Automatica 153 (2023), 111016; arXiv:2201.10529, Theorem 1 ((GASb) and (GASc) of Definition 6, and the consequences stated after it), with the proof in Appendix A. The source takes `ρ*` valid (Section 3.2.1), a Lipschitz protocol, `P` Lipschitz on all of `𝕏 × ℝⁿ` (Assumption 2), initial states in the state space (15) and the accumulation points of `{𝒴(t) | t ≥ 0}`. Not stated in the cited source: dropping the validity condition on `ρ*`, the Lipschitz condition on the protocol and the conditions `I(0) ≤ 1` and on `R(0)`; asking for `P` Lipschitz only on bounded sets of payoffs; the reading of (10a) with a derivative of `S` within `𝕏 × ℝⁿ`; requiring `x(t)` to stay in the simplex; and reading accumulation points as cluster points as `t → ∞`.
