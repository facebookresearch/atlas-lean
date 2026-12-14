# Lo–Zhang selection of growth-optimal behavior in the binary choice model

Let `T` be an
ergodic map of a probability space `(X, μX)`, the state process, and `ν` a probability measure on a
space `A`, the law of each generation's noise. Generation `t` has the state `T^[t] x` and the noise
`ω t`, for `(x, ω)` drawn from `μX ⊗ ν^ℕ`, so the states are stationary and ergodic, and the
offspring numbers `xa (T^[t] x, ω t)` of action `a` and `xb (T^[t] x, ω t)` of action `b`, shared
by the whole generation, are i.i.d. over generations given the states. Let `S : X → 𝒮`,
`xa, xb : X × A → ℝ` be measurable, with `xa` and `xb` positive `μX ⊗ ν`-almost everywhere and with
integrable logarithms; individuals of generation `t` observe the information `S (T^[t] x)`. A
behavior is a measurable `f : 𝒮 → ℝ` with values in `[0, 1]`; its growth rate `α(f)` is
`growthRate` under `μX ⊗ ν`, `f` is growth-optimal when `α(g) ≤ α(f)` for every behavior `g`, and
`n^f_N` is its `lineageSize` after `N` generations from `n₀` individuals. Write `κ s` for the
conditional law `condDistrib` of `(xa, xb)` given the information `s`, under `μX ⊗ ν`, and `M s` for
the set of maximizers over `[0, 1]` of the conditional expected log fitness
`logFitnessIntegral (κ s)`. Then:

* **Growth rate.** For every behavior `f` and `n₀ > 0`, almost surely `n^f_N > 0` for every `N` and
  `(1 / N) log n^f_N → α(f)`.
* **Selection.** For finitely many behaviors `F i`, with initial sizes `n₀ i > 0`, if
  `α(F i) < α(F i₀)` for every `i ≠ i₀`, then almost surely the share
  `n^{F i₀}_N / ∑ i, n^{F i}_N` of `F i₀` tends to `1`.
* **Conditional maximization.** A behavior `f` such that `f s` maximizes the conditional expected
  log fitness over `[0, 1]` for every `s` is growth-optimal, and a growth-optimal behavior `f` has
  `f s ∈ M s` for `μX.map S`-almost every `s`.
* **Explicit choices.** For `μX.map S`-almost every `s`, with the conditional expectations
  `E[x_b / x_a | s]` and `E[x_a / x_b | s]` taken in `[0, ∞]` (lower integrals against `κ s`):
  `M s = {1}` if `E[x_b / x_a | s] < 1`; if `E[x_a / x_b | s] ≥ 1` and `E[x_b / x_a | s] ≥ 1`, `M s`
  is the set of the roots `c ∈ [0, 1]` of `E[(x_a - x_b) / (c x_a + (1 - c) x_b) | s] = 0`; and
  `M s = {0}` if `E[x_a / x_b | s] < 1`.
* **No information.** If `S` is constant, equal to `s₀`, a behavior `f` is growth-optimal exactly
  when `f s₀` lies in the set `growthOptimalChoices` of the law of `(xa, xb)` under `μX ⊗ ν`, the
  set of the growth-optimal constant behaviors (`constant_maximizers_eq_growthOptimalChoices`).
* **Probability matching.** Let `E` be a measurable set of states, `p = μX.real E` and `c > 0`, and
  let the offspring numbers in generation `t` be `x_a = c` and `x_b = 0` if `T^[t] x ∈ E`, and
  `x_a = 0` and `x_b = c` otherwise. For a constant behavior `f ∈ [0, 1]` with `0 < f` if `0 < p`
  and `f < 1` if `p < 1`, and `n₀ > 0`, almost surely `n^f_N > 0` for every `N` and
  `(1 / N) log n^f_N → p log (f c) + (1 - p) log ((1 - f) c)`; if `f = 0` and `0 < p`, or `f = 1`
  and `p < 1`, the lineage is almost surely `0` from some generation on, the precise form of its
  growth rate `-∞`; and among the former behaviors, `f = p` alone has the largest limit, so `p` is
  the growth-optimal constant behavior over all of `[0, 1]`.

The hypotheses, compared with the source's Assumptions 1–4 (STAR Methods, "Binary choice model"
and "Stationary environments"):

* the states `s_t = T^[t] x` are stationary and ergodic, as in Assumption 4, with values in any
  measurable space and no moment condition, where Assumption 1 asks for finite second moments of
  the state;
* the offspring numbers of generation `t` are `xa (s_t, ω t)` and `xb (s_t, ω t)`, for a noise
  `ω t` that is i.i.d. over generations and independent of the states, so that given the states
  they are i.i.d. over generations and shared by the whole generation, as in Assumption 2;
* the information observed in generation `t` is `S (s_t)`, for any measurable `S` with values in
  any measurable space, and a behavior is any measurable `f` with values in `[0, 1]`, as in
  Assumption 3;
* the offspring numbers are positive almost surely, and `log x_a` and `log x_b` are integrable.
  Assumption 1 asks instead for finite second moments of `(x_a, x_b)` and of
  `log (f x_a + (1 - f) x_b)` for every `f ∈ [0, 1]`, marginally and given each state. Its cases
  `f = 1` and `f = 0` give finite second moments of `log x_a` and `log x_b`, hence these
  hypotheses, a finite moment of `log x_a` presupposing `x_a > 0` almost surely; no moment of
  `x_a` or `x_b`, marginal or conditional, is assumed here. Integrable `log x_a` and `log x_b`
  make `log (f x_a + (1 - f) x_b)` integrable for every `f ∈ [0, 1]`.

The conventions: the conditional expectations `E[x_b / x_a | s]` and `E[x_a / x_b | s]` are taken
in `[0, ∞]`, so they may be infinite; the middle case of the explicit choices is the set of all
the roots in `[0, 1]`; and in the probability-matching example, which these hypotheses exclude
since `x_a` or `x_b` is `0` there, the behavior `0` when `p > 0` and the behavior `1` when `p < 1`
are described by the extinction of their lineages rather than by a value of `log 0`, and the limit
`p log (f c) + (1 - p) log ((1 - f) c)` of the other constant behaviors reads with `0 log 0 = 0`.

## Sources

- A. W. Lo and R. Zhang, "The evolutionary origin of Bayesian heuristics and finite memory", iScience 24(8) (2021), 102853: the growth rate and the selection of the behavior with the largest growth rate, equation (1) and the paragraph after it, and STAR Methods, Assumptions 1–4 and equations (10)–(13); the conditional maximization and the explicit choices, equations (2) and (3) and STAR Methods, the text before Proposition 2, Proposition 2 and equations (17)–(20); the reduction with no information, STAR Methods, Proposition 1 and equations (14)–(16), which the source introduces as "the following result (Brennan and Lo, 2011)": T. J. Brennan and A. W. Lo, "The origin of behavior", Quarterly Journal of Finance 1(1) (2011), 55–108; probability matching, the river–plateau example after Proposition 1. Not stated in the cited source: the restriction to almost every `s` of the necessary condition (the source states the conditional maximization for every value of the information), and the extinction of the choices `0` and `1` in the river–plateau example, here the precise form of their growth rate `-∞`. The equivalence of growth optimality with conditional maximization for almost every `s`, the existence of a growth-optimal behavior, the properties of the explicit choices and the case of generations that are not identically distributed are `isGrowthOptimal_iff_ae_isMaxOn`, `exists_growth_optimal_behavior`, `ae_growthOptimalChoices_properties`, `time_averaged_maximizers` and `independent_generations_log_growth`.
