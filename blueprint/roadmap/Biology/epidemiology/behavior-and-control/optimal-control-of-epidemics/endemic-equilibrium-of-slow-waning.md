# Endemic equilibria of staged waning immunity under slow waning

Let the parameters be
admissible (`Admissible n P`), with `n ≥ 1`, nondecreasing transmission rates (`β i ≤ β j` whenever
`i ≤ j ≤ n`) and `β 0 < β n`, and write `ω_n = boost P n` and `P_d = { P with δ := d }` for the
model with waning rate `d`. Then there are `δ₀ > 0` and `K` such that for every `d` with
`0 ≤ d ≤ δ₀`:

1. if `(ω_n + μ) * (μ + r) > β 0 * ω_n + β n * μ`, no feasible state `y` (`IsFeasible n y`) with
   prevalence `y (.inl ()) > 0` is an equilibrium of `field n P_d`;
2. if `(ω_n + μ) * (μ + r) < β 0 * ω_n + β n * μ`, there is exactly one feasible equilibrium `E` of
   `field n P_d` with prevalence `E (.inl ()) > 0`; it satisfies `|E (.inl ()) - x| ≤ K * √d` for
   the root `x ∈ [0, 1]` of `prevalenceEquation n P ω_n`; and it is locally exponentially stable:
   there are `η, C, α > 0` such that every state `x₀` with `‖x₀ - E‖ < η` (sup norm) is the initial
   state of a forward solution (`IsSolution n P_d`), and every forward solution `x` with `x 0 = x₀`
   satisfies `‖x t - E‖ ≤ C e^{-α t} ‖x₀ - E‖` for all `t ≥ 0`.

Under scheme A (`p n = 0`, so `ω_n = 0`) the two conditions read `μ + r > β n` and `μ + r < β n`.

## Sources

- S. Elgart, *A perturbative approach to the analysis of many-compartment models characterized by the presence of waning immunity*, arXiv:2109.05605v2 (2021), Theorem 3.4 (existence and uniqueness for small `δ`, for system (2.1) and so for schemes (2.3) and (2.4)), Lemma 3.6 (location within `C √δ` of the roots of Eq. (3.32)), Lemma 3.8 (uniqueness) and Theorem 3.9 (asymptotic stability of the endemic equilibrium).
