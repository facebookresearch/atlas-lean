# Equilibria and stability of the coupled SIRS–replicator adherence model

Let
`β, γ, μ > 0`, `δ ≥ 0`, `0 < p < 1`, `ξ > 0`, `c > 0` and `R₀ = β / (γ + μ)`, and let `Ω` be the
feasible region `S, I ≥ 0`, `S + I ≤ 1`, `0 ≤ x ≤ 1`. An equilibrium is a state `(S, I, x)` whose
constant path solves the model (`IsSolution`). Distances are sup distances of triples. A state `E`
is Lyapunov stable for the solutions starting in a set `D` if for every `ε > 0` there is `η > 0`
such that every solution with `(S 0, I 0, x 0)` in `D` within `η` of `E` stays within `ε` of `E`
for all `t ≥ 0`; it attracts them if for some `η > 0` every such solution that starts within `η`
of `E` tends to `E`; it is locally asymptotically stable if both hold for all solutions, and
unstable if it is not Lyapunov stable for the solutions starting in `Ω`. Without vaccination
(`q = ν = 0`):

* at every state, `x (1 - x) (π_A - π_N) = x (π_A - π̄)`, where `π̄` is the mean payoff of the
  symmetric game with payoff matrix `[[-β I ξ, -p β I ξ], [-p β I ξ - c, -p² β I ξ - c]]` (rows: a
  non-adherer and an adherer, columns: their partner) at the strategy frequencies `(1 - x, x)`,
  and, for each fixed `I`, a function `x` solves `ẋ = x (1 - x) (π_A - π_N)` at every `t ≥ 0` iff
  `(1 - x, x)` solves the replicator equation of this game;
* the equilibria with `I = 0` are exactly `(1, 0, 0)` and `(1, 0, 1)`; the first is locally
  asymptotically stable if `R₀ < 1` and unstable if `R₀ > 1`, and the second is unstable;
* for `I ≠ 0`, `(S, I, 0)` is an equilibrium iff `S = 1 / R₀` and
  `I = (μ + δ) / (μ + δ + γ) (1 - 1 / R₀)`, and `(S, I, 1)` is one iff `S = 1 / (p R₀)` and
  `I = (μ + δ) / (μ + δ + γ) (1 - 1 / (p R₀))`; an equilibrium `(S, I, 0)` in `Ω` with `I > 0`
  exists iff `R₀ > 1`, and one `(S, I, 1)` iff `p R₀ > 1`;
* for `I ≠ 0` and `0 < x < 1`, `(S, I, x)` is an equilibrium iff it is `(Sₘ, Iₘ, xₘ)`, where
  `Iₘ = (μ + δ) / ((1 - p) (γ + μ) (μ + δ) ξ / c + γ + μ + δ)`, `Sₘ = (1 - p) (γ + μ) ξ / c · Iₘ`
  and `xₘ = (1 / (1 - p)) (1 - (γ + μ) / (β Sₘ))`; there is an equilibrium in `Ω` with `I > 0` and
  `0 < x < 1` iff `0 < xₘ < 1`; the formulas for `Sₘ`, `Iₘ` and `xₘ` take equal values at any two
  real pairs `(c, ξ)` with equal `c / ξ` (with `a / 0 = 0`); and if `0 < xₘ < 1`, then
  `(Sₘ, Iₘ, xₘ)` is locally asymptotically stable,
  `E₀ = (1 / R₀, (μ + δ) / (μ + δ + γ) (1 - 1 / R₀), 0)` is unstable, and, if `p R₀ > 1`, so is
  `E₁ = (1 / (p R₀), (μ + δ) / (μ + δ + γ) (1 - 1 / (p R₀)), 1)`;
* if `R₀ > 1`, then `E₀` is Lyapunov stable for the solutions starting in `Ω` iff
  `c / ξ ≥ (R₀ - 1) (1 - p) (γ + μ) (μ + δ) / (γ + μ + δ)`; in that case it also attracts them;
  and this inequality holds iff `xₘ ≤ 0`.

With vaccination, for `0 ≤ q ≤ 1` and `ν ≥ 0`, let `S⁰ = (μ (1 - q) + δ) / (μ + ν + δ)`. The
equilibria with `I = 0` are exactly `(S⁰, 0, 0)` and `(S⁰, 0, 1)`; the first is locally
asymptotically stable if `R₀ S⁰ < 1` and unstable if `R₀ S⁰ > 1`, and the second is unstable. For
`I ≠ 0`, `(S, I, 0)` is an equilibrium iff `S = 1 / R₀` and
`I = (μ (1 - q) + δ - (μ + ν + δ) / R₀) / (γ + μ + δ)`, `(S, I, 1)` is one iff the same holds with
`p R₀` in place of `R₀`, and, for `0 < x < 1`, `(S, I, x)` is one iff
`I = (μ (1 - q) + δ) / ((1 - p) (γ + μ) (μ + ν + δ) ξ / c + γ + μ + δ)`,
`S = (1 - p) (γ + μ) ξ / c · I` and `x = (1 / (1 - p)) (1 - (γ + μ) / (β S))`.

## Sources

- C. M. Saad-Roy and A. Traulsen, "Dynamics in a behavioral–epidemiological model for individual adherence to a nonpharmaceutical intervention", Proc. Natl. Acad. Sci. USA 120 (2023) e2311584120, with its SI Appendix. Model Framework (eqs. 1, 2 and 3a–3c) gives the model, the payoff matrix and the replicator equation as the rule of social learning. SI Appendix Theorem 1 lists the equilibria `(1, 0, 0)`, `(1, 0, 1)`, `E₀` (part 3a, for `R₀ > 1`), `E₁` (part 3b, for `p R₀ > 1`) and `(Sₘ, Iₘ, xₘ)` (part 3c, eqs. 1–3 of the SI Appendix), and its proof notes that `E₀` and `E₁` lie in the feasible region only for `R₀ > 1`, respectively `p R₀ > 1`. SI Appendix Theorem 2 gives the local asymptotic stability of `(1, 0, 0)` for `R₀ < 1`, its instability for `R₀ > 1` and the instability of `(1, 0, 1)` (parts 1–2), the local asymptotic stability of `E₀` for `c / ξ` above the threshold and its instability below it (part 3a), and the local asymptotic stability of `(Sₘ, Iₘ, xₘ)` (parts 3b–3c). Materials and Methods A (eqs. 4–6) adds that `Sₘ`, `Iₘ` and `xₘ` depend on `c` and `ξ` only through `c / ξ`, that `(Sₘ, Iₘ, xₘ)` exists only when `0 < xₘ < 1` and is then locally stable while `E₀` and `E₁` (if it exists) are unstable, and that `E₁` does not exist for `p R₀ < 1`; the caption of Fig. 4 gives the value of `c / ξ` at which `xₘ = 0`. With vaccination, Materials and Methods B (eqs. 7–13) gives the model, `S⁰`, the reproduction number `R₀ S⁰` and the endemic equilibria, and SI Appendix Theorems 3 and 4 give the equilibria (eqs. 17–19 of the SI Appendix) and their stability. Two parts go beyond the source: the stability and attraction of `E₀` when `c / ξ` equals the threshold (SI Appendix Theorem 2(3a) has strict inequalities only), and the existence of `(Sₘ, Iₘ, xₘ)` when `p R₀ = 1` (SI Appendix Theorem 1(3c) treats `p R₀ > 1` and `p R₀ < 1`).
