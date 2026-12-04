# Long-time behaviour of the phenotype-structured model under a constant cytotoxic dose

Let `β > 0`, `γ > 0`, `η > 0`, `d > 0` and `C ≥ 0`. Let `n₀ : ℝ → ℝ` be integrable and
essentially bounded (`MemLp n₀ 1` and `MemLp n₀ ⊤`), with `n₀ ≥ 0` almost everywhere, and let
`Ω ⊆ ℝ` be a compact set of positive Lebesgue measure on which `n₀ > 0` almost everywhere. Let
`n` be a solution of the model with initial datum `n₀` in the sense of `IsSolution β γ η d C n₀`,
and write `ρ(t)`, `μ(t)` and `σ²(t)` for the total number, mean phenotype and phenotypic variance
of `x ↦ n(x, t)`. With `γ_C = γ - η C / (η + C)` and `η_C = η + C`:

* if `γ_C ≤ (β η_C)^{1/2}`, then `ρ(t) → 0` as `t → ∞`;
* if `γ_C > (β η_C)^{1/2}`, then, as `t → ∞`, `ρ(t) → ρ̄_C = (γ_C - (β η_C)^{1/2}) / d`,
  `μ(t) → x̄_C = C / (η + C)` and `σ²(t) → (β / η_C)^{1/2}`.

## Sources

- T. Lorenzi, R. H. Chisholm, J. Clairambault, "Tracking the evolution of cancer cell populations through the mathematical lens of phenotype-structured equations", *Biology Direct* 11 (2016), 43, Results and discussion, Theorem 1, Eqs. (9)–(12) (the case `C = 0`), and Theorem 2, Eqs. (13)–(18) (the case `C > 0`); Appendix 1, Lemma 2, Eq. (23); model and data, Methods, Eqs. (1)–(7). https://doi.org/10.1186/s13062-016-0143-4
