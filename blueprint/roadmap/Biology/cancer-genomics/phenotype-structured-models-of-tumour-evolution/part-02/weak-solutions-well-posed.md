# Well-posedness of weak solutions of the nonlocal Cahn–Hilliard–nutrient tumour model

(Frigeri, Lam and Rocca, Theorems 2.1 and 2.2). Let `p` be the data of the model (`Params`), with
domain `Ω` a bounded connected `C²` domain of `ℝ³` (`IsBoundedC2Domain`), constants `A > 0`,
`B > 0`, chemotaxis parameter `χ ≥ 0`, and a time horizon `T > 0`. The source states a bounded
domain; the `C²` boundary given by `IsBoundedC2Domain` is the regularity convention of this
statement. Write `Q = (0, T) × Ω`, `μ` for
the chemical potential and `S` for the source term of a weak solution (`Params.IsWeakSolution`),
`E` for the free energy (`Params.freeEnergy`) and `D` for the dissipation density
`m(φ) |∇μ|² + n(φ) |∇(σ + χ (1 - φ))|² + P(φ) (σ + χ (1 - φ) - μ)²` (`Params.dissipation`).

1. *Existence and energy inequality.* Let `q` be such that `p` satisfies (A1)–(A7) with growth
   exponent `q` (`Params.ExistenceHypotheses`), and let `φ₀, σ₀ ∈ L²(Ω)` with `Ψ(φ₀)` integrable
   on `Ω` (`Params.IsAdmissibleInitialData`). Then there is a weak solution `(φ, σ)` on `[0, T]`
   with initial data `(φ₀, σ₀)` and gradients `Dφ, Dσ, Dμ` such that `D` is integrable on `Q` and,
   for every `t ∈ (0, T]`, `Ψ(φ(t))` is integrable on `Ω` and
   `E(φ(t), σ(t)) + ∫_{(0,t) × Ω} D ≤ E(φ₀, σ₀)`. If moreover `q ≤ 4/3`, then the time derivatives
   `φ_t` and `σ_t`, which by the weak formulation are the functionals
   `ζ ↦ -∫_Ω (m(φ) ∇μ · ∇ζ - S ζ)` and `ζ ↦ -∫_Ω (n(φ) ∇(σ + χ (1 - φ)) · ∇ζ + S ζ)`, lie in
   `L²(0, T; (H¹(Ω))′)` (`IsL2DualFunctional`), `φ` and `σ` are continuous on `[0, T]` with values
   in `L²(Ω)` (`IsContinuousL2On`), and for every `t ∈ (0, T]` the energy inequality is an
   equality.
2. *Continuous dependence.* Let `r` be such that `p` satisfies (A3), (B1)–(B3) with exponent `r`
   (`Params.ContinuousDependenceHypotheses`: `J` as in (A3), `m = n = 1`, `P` Lipschitz and
   bounded, `Ψ` as in (A4) with `|Ψ'(s₁) - Ψ'(s₂)| ≤ c₆ (1 + |s₁|^r + |s₂|^r) |s₁ - s₂|`,
   `r ∈ [0, 4/3]`). For every bound `R` there is `C > 0` such that the following holds for any two
   admissible pairs of initial data `(φ₀ᵢ, σ₀ᵢ)` and any weak solutions `(φᵢ, σᵢ)` with these data
   whose norms `‖φᵢ‖²_{L^∞(0,T;L²)}`, `‖φᵢ‖²_{L²(0,T;H¹)}`, `‖σᵢ‖²_{L²(0,T;H¹)}` and
   `‖μᵢ‖²_{L²(0,T;H¹)}` are at most `R` (`Params.NormsLE`): for every `t ∈ (0, T]`,
   `‖φ₁(t) - φ₂(t)‖²_{(H¹)′} + ‖σ₁(t) - σ₂(t)‖²_{(H¹)′} + ∫_{(0,t) × Ω} ((φ₁ - φ₂)² + (σ₁ - σ₂)²)`
   is at most `C (‖φ₀₁ - φ₀₂‖²_{(H¹)′} + ‖σ₀₁ - σ₀₂‖²_{(H¹)′})`, and if moreover `r ≤ 2/3` then
   also `∫₀ᵗ ‖μ₁(s) - μ₂(s)‖²_{(H¹)′} ds` is at most the same bound (`h1DualNorm`).
3. *Uniqueness.* Under the hypotheses of part 2, for any exponent `r`, two weak solutions with the
   same admissible initial data `(φ₀, σ₀)` agree almost everywhere on `Ω` at every time
   `t ∈ [0, T]`.

## Sources

- S. Frigeri, K. F. Lam and E. Rocca, arXiv:1703.03553v1, Section 2.1, Theorem 2.1 (energy inequality (2.3), energy (2.4)) under Assumption 2.1 (A1)–(A8) and Theorem 2.2 (estimates (2.5) and (2.6)) under (A3), Assumption 2.2 (B1)–(B3) and (A8).
