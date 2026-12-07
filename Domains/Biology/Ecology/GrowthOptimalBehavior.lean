/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Dynamics.Ergodic.Ergodic
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Kernel.CondDistrib
public import Mathlib.Probability.ProductMeasure
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import MathlibExt.Dynamics.Ergodic.BernoulliShiftProduct
import MathlibExt.Dynamics.Ergodic.Birkhoff
import MathlibExt.Probability.BoundedSecondMomentSLLN
import Domains.Biology.Ecology.KellyBetHedging

/-!
# Growth-optimal state-dependent behavior in a binary choice model

In each generation of a population, every individual observes information `s` about the
environment, takes action `a` with probability `f s` and action `b` otherwise, leaves `x_a` or
`x_b` offspring, and dies; offspring inherit the behavior `f`. The offspring numbers are shared by
all individuals of a generation (systematic risk), so the lineage of a behavior grows by the
factor `f s * x_a + (1 - f s) * x_b` in each generation (`lineageSize`), and its growth rate is the
expected log fitness `α(f) = E[log (f(S) x_a + (1 - f(S)) x_b)]` (`growthRate`).

Let the state of the environment be stationary and ergodic, and let the offspring numbers be
i.i.d. over generations given the states, positive, and with integrable logarithms. Then for every
measurable behavior `f` with values in `[0, 1]`, almost surely `(1 / N) log n_N → α(f)`, so among
finitely many behaviors, one whose growth rate is larger than that of every other has a share of
the population tending to `1`. A behavior maximizes `α`
exactly when, for almost every observed information, it maximizes the expected log fitness under
the conditional law of the offspring numbers (`logFitnessIntegral`), and these maximizers are
explicit (`growthOptimalChoices`): `1` if `E[x_b / x_a | S] < 1`, `0` if `E[x_a / x_b | S] < 1`,
and otherwise the roots in `[0, 1]` of `E[(x_a - x_b) / (f x_a + (1 - f) x_b) | S] = 0`. With no
information this is the constant bet-hedging optimum, and in the river–plateau example it is
probability matching.

For generations that need not be identically distributed, with positive offspring numbers whose
logarithms are integrable, the constant behaviors maximizing the time-averaged expected log
fitness over `N` generations are explicit in the same way, for the time-averaged law of the
offspring numbers. If moreover the generations are independent and the logarithms of the
offspring numbers are square-integrable with second moments bounded by one constant, the log
growth of a constant behavior follows its time-averaged expected log fitness, and a constant
behavior whose time-averaged expected log fitness is, from some generation on, larger by at least
`δ > 0` than that of another takes over: almost surely the ratio of the other lineage to its
lineage tends to `0`.

## Main definitions

* `lineageSize`: the size of a lineage after `T` generations.
* `growthRate`: the growth rate `α(f)` of a behavior.
* `logFitnessIntegral`: the integral of the log fitness of a choice against a measure on the pairs
  of offspring numbers.
* `growthOptimalChoices`: the set of choices given by the three-case formula, for such a
  measure.

## Main results

* `lo_zhang_growth_optimal_behavior`: the growth rate, the selection of the behavior with the
  largest growth rate, the conditional maximization and its explicit three cases, the reduction
  with no information, and probability matching in the river–plateau example.
* `constant_maximizers_eq_growthOptimalChoices`: the growth-optimal constant behaviors (the
  source's Proposition 1, a result of Brennan and Lo (2011)).
* `isGrowthOptimal_iff_ae_isMaxOn`, `exists_growth_optimal_behavior` and
  `ae_growthOptimalChoices_properties`, derived here: growth optimality is conditional
  maximization for almost every information, a measurable growth-optimal behavior exists, and the
  explicit choices are nonempty, unique at almost every information under which the offspring
  numbers differ with positive conditional probability, and their two ratio conditions exclude
  each other.
  The first clause of `ae_growthOptimalChoices_properties`, that the explicit choices are the
  conditional maximizers, is the source's Proposition 2.
* `time_averaged_maximizers` and `independent_generations_log_growth`, derived here: constant
  behaviors over generations that are not identically distributed.

## Implementation notes

* The environment is a state process given by an ergodic map `T` of a probability space
  `(X, μX)`, with independent noise of law `ν` in each generation: generation `t` has the state
  `T^[t] x` and the offspring numbers `xa (T^[t] x, ω t)` and `xb (T^[t] x, ω t)`, for `(x, ω)`
  drawn from `μX ⊗ ν^ℕ`. The map `Prod.map T shift` is ergodic for `μX ⊗ ν^ℕ`
  (`MathlibExt.Dynamics.Ergodic.BernoulliShift.ergodic_prodMap_shift`), and the growth rate follows
  from Birkhoff's pointwise ergodic theorem,
  `MathlibExt.Dynamics.Ergodic.BirkhoffWanted.birkhoff_pointwise_ergodic`.
* Conditional expectations given the information are integrals against Mathlib's regular
  conditional distribution `ProbabilityTheory.condDistrib`.
* The explicit choices come from the concavity of `c ↦ log (c x_a + (1 - c) x_b)`: tangent lines
  decide the maximizers, Fatou's lemma handles the endpoints, and a measurable growth-optimal
  behavior is the supremum of the rationals `c ∈ (0, 1)` at which the conditional expectation of
  `(x_a - x_b) / (c x_a + (1 - c) x_b)` is positive, or `0` if there is none.
* The river–plateau example is the two-environment Kelly bet-hedging model with the diagonal
  fitness matrix `c • 1`, whose Kelly fraction is the probability of the first state
  (`Domains.Biology.Ecology.KellyBetHedging.growthRate_two_le_kellyFraction`).
* For independent generations whose log offspring numbers have second moments bounded by one
  constant, the log growth of a constant behavior comes from the strong law for pairwise
  independent variables with bounded second moments,
  `ProbabilityTheory.ae_tendsto_sum_div_sub_sum_integral_div`, applied to the log fitness.

## References

* A. W. Lo and R. Zhang, "The evolutionary origin of Bayesian heuristics and finite memory",
  iScience 24(8) (2021), 102853.
* T. J. Brennan and A. W. Lo, "The origin of behavior", Quarterly Journal of Finance 1(1) (2011),
  55–108, doi:10.1142/S201013921100002X.
-/

@[expose] public section

namespace Domains.Biology.Ecology.GrowthOptimalBehavior

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

/-! ### The model -/

section Model

variable {Ω 𝒮 : Type*} [MeasurableSpace Ω]

/-- **Lineage size in the binary choice model.** For real numbers `n₀`, `c t`, `xa t` and `xb t`
(`t = 0, 1, …`), the lineage size after `T` generations is
`n₀ * ∏_{t < T} (c t * xa t + (1 - c t) * xb t)`.

When `n₀` is the initial number of individuals, `c t ∈ [0, 1]` is the probability that an
individual of generation `t` takes action `a`, and `xa t` and `xb t` are the offspring numbers of
the actions `a` and `b` in that generation, shared by all its individuals, this is the
large-population form of the lineage size: the fraction of the individuals of generation `t` that
take action `a` is taken to be `c t`. The source obtains the product from the law of large numbers
over the individuals of each generation; here it is the definition.

Source: A. W. Lo and R. Zhang, "The evolutionary origin of Bayesian heuristics and finite memory",
iScience 24(8) (2021), 102853, STAR Methods, equations (7) and (10). -/
noncomputable def lineageSize (n₀ : ℝ) (c xa xb : ℕ → ℝ) (T : ℕ) : ℝ :=
  n₀ * ∏ t ∈ Finset.range T, (c t * xa t + (1 - c t) * xb t)

/-- **Growth rate of a behavior in the binary choice model.** For a measure `μ` on `Ω` and functions
`S : Ω → 𝒮`, `xa xb : Ω → ℝ` and `f : 𝒮 → ℝ`, the growth rate is
`∫ log (f (S ω) * xa ω + (1 - f (S ω)) * xb ω) dμ(ω)`. Mathlib's conventions apply:
`Real.log 0 = 0`, `Real.log x = Real.log |x|`, and the integral of a non-integrable function is
`0`.

When `μ` is a probability measure, `S` is the observed information, `xa` and `xb` are the offspring
numbers of the actions `a` and `b`, `f`, with values in `[0, 1]`, gives the probability of action
`a` for each information, and the log fitness is integrable (for example, when the offspring
numbers are positive with integrable logarithms), this is the expected log fitness
`α(f) = E[log (f(S) x_a + (1 - f(S)) x_b)]`.

Source: A. W. Lo and R. Zhang, "The evolutionary origin of Bayesian heuristics and finite memory",
iScience 24(8) (2021), 102853, equations (1) and (13). -/
noncomputable def growthRate (μ : Measure Ω) (S : Ω → 𝒮) (xa xb : Ω → ℝ) (f : 𝒮 → ℝ) : ℝ :=
  ∫ ω, Real.log (f (S ω) * xa ω + (1 - f (S ω)) * xb ω) ∂μ

/-- **Integral of the log fitness in the binary choice model.** For a measure `κ` on `ℝ × ℝ` and a
number `c`, it is `∫ log (c * y.1 + (1 - c) * y.2) dκ(y)`. Mathlib's conventions apply:
`Real.log 0 = 0`, `Real.log x = Real.log |x|`, and the integral of a non-integrable function is
`0`.

When `κ` is a probability measure, the law of the offspring numbers `(x_a, x_b)` of the actions `a`
and `b`, `c ∈ [0, 1]` is the probability of action `a`, and the log fitness is integrable (for
example, when the offspring numbers are positive with integrable logarithms), this is the expected
log fitness `E[log (c x_a + (1 - c) x_b)]`.

Source: A. W. Lo and R. Zhang, "The evolutionary origin of Bayesian heuristics and finite memory",
iScience 24(8) (2021), 102853, STAR Methods, equations (14) and (18). -/
noncomputable def logFitnessIntegral (κ : Measure (ℝ × ℝ)) (c : ℝ) : ℝ :=
  ∫ y, Real.log (c * y.1 + (1 - c) * y.2) ∂κ

/-- **Three-case choice set of the binary choice model.** For a measure `κ` on `ℝ × ℝ`, the set is
* `{1}` if `∫⁻ ofReal (y.2 / y.1) dκ(y) < 1`;
* otherwise `{0}` if `∫⁻ ofReal (y.1 / y.2) dκ(y) < 1`;
* otherwise the set of `c ∈ [0, 1]` at which `y ↦ (y.1 - y.2) / (c * y.1 + (1 - c) * y.2)` is
  `κ`-integrable with integral `0`.

The two lower integrals take values in `[0, ∞]`, `ENNReal.ofReal` sends negative numbers to `0`,
and Mathlib's convention `x / 0 = 0` applies. When `κ` is the law of the offspring numbers
`(x_a, x_b)` of the actions `a` and `b`, positive almost surely, the two lower integrals are
`E[x_b / x_a]` and `E[x_a / x_b]`, and the three cases are those of the source's formula for the
growth-optimal choice.

Source: A. W. Lo and R. Zhang, "The evolutionary origin of Bayesian heuristics and finite memory",
iScience 24(8) (2021), 102853, equations (2) and (3), and STAR Methods, equations (15), (16), (19)
and (20). -/
noncomputable def growthOptimalChoices (κ : Measure (ℝ × ℝ)) : Set ℝ :=
  if ∫⁻ y, ENNReal.ofReal (y.2 / y.1) ∂κ < 1 then {1}
  else if ∫⁻ y, ENNReal.ofReal (y.1 / y.2) ∂κ < 1 then {0}
  else {c ∈ Icc (0 : ℝ) 1 |
    Integrable (fun y : ℝ × ℝ => (y.1 - y.2) / (c * y.1 + (1 - c) * y.2)) κ ∧
      ∫ y, (y.1 - y.2) / (c * y.1 + (1 - c) * y.2) ∂κ = 0}

end Model

/-! ### Pointwise inequalities -/

section Pointwise

-- `c * a + (1 - c) * b > 0` for `a, b > 0` and `c ∈ [0, 1]`.
private lemma mix_pos {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    0 < c * a + (1 - c) * b :=
  lt_of_lt_of_le (lt_min ha hb) (by
    simpa only [smul_eq_mul] using
      Convex.min_le_combo a b hc0 (sub_nonneg.2 hc1) (add_sub_cancel c 1))

-- `|log (c * a + (1 - c) * b)| ≤ |log a| + |log b|` for `a, b > 0` and `c ∈ [0, 1]`.
private lemma abs_log_mix_le {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    |Real.log (c * a + (1 - c) * b)| ≤ |Real.log a| + |Real.log b| := by
  have hpos := mix_pos ha hb hc0 hc1
  have hlo : Real.log (min a b) ≤ Real.log (c * a + (1 - c) * b) :=
    Real.log_le_log (lt_min ha hb) (by
      simpa only [smul_eq_mul] using
        Convex.min_le_combo a b hc0 (sub_nonneg.2 hc1) (add_sub_cancel c 1))
  have hhi : Real.log (c * a + (1 - c) * b) ≤ Real.log (max a b) :=
    Real.log_le_log hpos (by
      simpa only [smul_eq_mul] using
        Convex.combo_le_max a b hc0 (sub_nonneg.2 hc1) (add_sub_cancel c 1))
  have h1 := neg_abs_le (Real.log a)
  have h2 := neg_abs_le (Real.log b)
  have h3 := le_abs_self (Real.log a)
  have h4 := le_abs_self (Real.log b)
  have h5 := abs_nonneg (Real.log a)
  have h6 := abs_nonneg (Real.log b)
  rw [abs_le]
  constructor
  · rcases min_choice a b with h | h <;> rw [h] at hlo <;> linarith
  · rcases max_choice a b with h | h <;> rw [h] at hhi <;> linarith

-- The tangent-line inequality of `c ↦ log (c * a + (1 - c) * b)` at `c`, for `a, b > 0` and
-- `c, c' ∈ [0, 1]`.
private lemma log_mix_le_tangent {a b c c' : ℝ} (ha : 0 < a) (hb : 0 < b) (hc0 : 0 ≤ c)
    (hc1 : c ≤ 1) (hc0' : 0 ≤ c') (hc1' : c' ≤ 1) :
    Real.log (c' * a + (1 - c') * b) ≤
      Real.log (c * a + (1 - c) * b) + (c' - c) * ((a - b) / (c * a + (1 - c) * b)) := by
  have hL : 0 < c * a + (1 - c) * b := mix_pos ha hb hc0 hc1
  have hL' : 0 < c' * a + (1 - c') * b := mix_pos ha hb hc0' hc1'
  have h := Real.log_le_sub_one_of_pos (div_pos hL' hL)
  rw [Real.log_div hL'.ne' hL.ne'] at h
  have key : (c' * a + (1 - c') * b) / (c * a + (1 - c) * b) - 1 =
      (c' - c) * ((a - b) / (c * a + (1 - c) * b)) := by
    rw [div_sub_one hL.ne', mul_div_assoc']
    congr 1
    ring
  linarith

-- The tangent-line inequality is strict when `c' ≠ c` and `a ≠ b` (same hypotheses otherwise).
private lemma log_mix_lt_tangent {a b c c' : ℝ} (ha : 0 < a) (hb : 0 < b) (hc0 : 0 ≤ c)
    (hc1 : c ≤ 1) (hc0' : 0 ≤ c') (hc1' : c' ≤ 1) (hcc : c' ≠ c) (hab : a ≠ b) :
    Real.log (c' * a + (1 - c') * b) <
      Real.log (c * a + (1 - c) * b) + (c' - c) * ((a - b) / (c * a + (1 - c) * b)) := by
  have hL : 0 < c * a + (1 - c) * b := mix_pos ha hb hc0 hc1
  have hL' : 0 < c' * a + (1 - c') * b := mix_pos ha hb hc0' hc1'
  have hne : (c' * a + (1 - c') * b) / (c * a + (1 - c) * b) ≠ 1 := by
    rw [Ne, div_eq_one_iff_eq hL.ne']
    intro h
    have : (c' - c) * (a - b) = 0 := by linarith
    exact mul_ne_zero (sub_ne_zero.2 hcc) (sub_ne_zero.2 hab) this
  have h := Real.log_lt_sub_one_of_pos (div_pos hL' hL) hne
  rw [Real.log_div hL'.ne' hL.ne'] at h
  have key : (c' * a + (1 - c') * b) / (c * a + (1 - c) * b) - 1 =
      (c' - c) * ((a - b) / (c * a + (1 - c) * b)) := by
    rw [div_sub_one hL.ne', mul_div_assoc']
    congr 1
    ring
  linarith

-- `|(a - b) / (c * a + (1 - c) * b)| ≤ 1 / c + 1 / (1 - c)` for `a, b > 0` and `c ∈ (0, 1)`.
private lemma abs_mix_ratio_le {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc0 : 0 < c) (hc1 : c < 1) :
    |(a - b) / (c * a + (1 - c) * b)| ≤ 1 / c + 1 / (1 - c) := by
  have hL : 0 < c * a + (1 - c) * b := mix_pos ha hb hc0.le hc1.le
  have h1c : 0 < 1 - c := sub_pos.2 hc1
  rw [abs_div, abs_of_pos hL, div_le_iff₀ hL]
  have hid : (1 / c + 1 / (1 - c)) * (c * a + (1 - c) * b) =
      a + b + (1 - c) / c * b + c / (1 - c) * a := by
    field_simp
    ring
  rw [hid]
  have : 0 ≤ (1 - c) / c * b := by positivity
  have : 0 ≤ c / (1 - c) * a := by positivity
  rw [abs_le]
  constructor <;> linarith

-- `c ↦ (a - b) / (c * a + (1 - c) * b)` is antitone on `[0, 1]`, for `a, b > 0`.
private lemma mix_ratio_antitone {a b c c' : ℝ} (ha : 0 < a) (hb : 0 < b) (hc0 : 0 ≤ c)
    (hcc : c ≤ c') (hc1 : c' ≤ 1) :
    (a - b) / (c' * a + (1 - c') * b) ≤ (a - b) / (c * a + (1 - c) * b) := by
  have hL := mix_pos ha hb hc0 (hcc.trans hc1)
  have hL' := mix_pos ha hb (hc0.trans hcc) hc1
  rw [div_le_div_iff₀ hL' hL]
  nlinarith [mul_nonneg (sq_nonneg (a - b)) (sub_nonneg.2 hcc)]

end Pointwise

/-! ### Log-optimal choice for one law of the offspring numbers -/

section LogOptimal

variable {κ : Measure (ℝ × ℝ)}

-- The log fitness of each `c ∈ [0, 1]` is integrable, for coordinates that are positive almost
-- everywhere and have integrable logarithms.
private lemma integrable_log_mix (hpos : ∀ᵐ y ∂κ, 0 < y.1 ∧ 0 < y.2)
    (h1 : Integrable (fun y : ℝ × ℝ => Real.log y.1) κ)
    (h2 : Integrable (fun y : ℝ × ℝ => Real.log y.2) κ) {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) :
    Integrable (fun y : ℝ × ℝ => Real.log (c * y.1 + (1 - c) * y.2)) κ := by
  refine (h1.abs.add h2.abs).mono' (by fun_prop : Measurable fun y : ℝ × ℝ =>
    Real.log (c * y.1 + (1 - c) * y.2)).aestronglyMeasurable ?_
  filter_upwards [hpos] with y hy
  rw [Real.norm_eq_abs]
  exact abs_log_mix_le hy.1 hy.2 hc.1 hc.2

-- The marginal ratio `(y.1 - y.2) / (c * y.1 + (1 - c) * y.2)` of each `c ∈ (0, 1)` is
-- integrable, for a finite measure with coordinates positive almost everywhere.
private lemma integrable_mix_ratio [IsFiniteMeasure κ] (hpos : ∀ᵐ y ∂κ, 0 < y.1 ∧ 0 < y.2)
    {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1) :
    Integrable (fun y : ℝ × ℝ => (y.1 - y.2) / (c * y.1 + (1 - c) * y.2)) κ := by
  refine Integrable.of_bound (by fun_prop : Measurable fun y : ℝ × ℝ =>
    (y.1 - y.2) / (c * y.1 + (1 - c) * y.2)).aestronglyMeasurable (1 / c + 1 / (1 - c)) ?_
  filter_upwards [hpos] with y hy
  rw [Real.norm_eq_abs]
  exact abs_mix_ratio_le hy.1 hy.2 hc.1 hc.2

-- The integrated tangent-line inequality: for `c, c' ∈ [0, 1]` with an integrable marginal ratio
-- at `c` (hypotheses of `integrable_log_mix`).
private lemma logFitnessIntegral_le_tangent (hpos : ∀ᵐ y ∂κ, 0 < y.1 ∧ 0 < y.2)
    (h1 : Integrable (fun y : ℝ × ℝ => Real.log y.1) κ)
    (h2 : Integrable (fun y : ℝ × ℝ => Real.log y.2) κ) {c c' : ℝ} (hc : c ∈ Icc (0 : ℝ) 1)
    (hc' : c' ∈ Icc (0 : ℝ) 1)
    (hd : Integrable (fun y : ℝ × ℝ => (y.1 - y.2) / (c * y.1 + (1 - c) * y.2)) κ) :
    logFitnessIntegral κ c' ≤ logFitnessIntegral κ c +
      (c' - c) * ∫ y, (y.1 - y.2) / (c * y.1 + (1 - c) * y.2) ∂κ := by
  unfold logFitnessIntegral
  rw [← integral_const_mul, ← integral_add (integrable_log_mix hpos h1 h2 hc) (hd.const_mul _)]
  refine integral_mono_ae (integrable_log_mix hpos h1 h2 hc')
    ((integrable_log_mix hpos h1 h2 hc).add (hd.const_mul _)) ?_
  filter_upwards [hpos] with y hy
  exact log_mix_le_tangent hy.1 hy.2 hc.1 hc.2 hc'.1 hc'.2

-- The integrated tangent-line inequality is strict for `c' ≠ c` when the coordinates differ on
-- a set of positive measure (hypotheses of `logFitnessIntegral_le_tangent`).
private lemma logFitnessIntegral_lt_tangent (hpos : ∀ᵐ y ∂κ, 0 < y.1 ∧ 0 < y.2)
    (h1 : Integrable (fun y : ℝ × ℝ => Real.log y.1) κ)
    (h2 : Integrable (fun y : ℝ × ℝ => Real.log y.2) κ) {c c' : ℝ} (hc : c ∈ Icc (0 : ℝ) 1)
    (hc' : c' ∈ Icc (0 : ℝ) 1)
    (hd : Integrable (fun y : ℝ × ℝ => (y.1 - y.2) / (c * y.1 + (1 - c) * y.2)) κ)
    (hcc : c' ≠ c) (hne : κ {y | y.1 ≠ y.2} ≠ 0) :
    logFitnessIntegral κ c' < logFitnessIntegral κ c +
      (c' - c) * ∫ y, (y.1 - y.2) / (c * y.1 + (1 - c) * y.2) ∂κ := by
  unfold logFitnessIntegral
  have hint1 := integrable_log_mix hpos h1 h2 hc'
  have hint2 : Integrable (fun y : ℝ × ℝ => Real.log (c * y.1 + (1 - c) * y.2) +
      (c' - c) * ((y.1 - y.2) / (c * y.1 + (1 - c) * y.2))) κ :=
    (integrable_log_mix hpos h1 h2 hc).add (hd.const_mul (c' - c))
  rw [← integral_const_mul, ← integral_add (integrable_log_mix hpos h1 h2 hc) (hd.const_mul _),
    ← sub_pos, ← integral_sub hint2 hint1]
  have hle : 0 ≤ᵐ[κ] fun y : ℝ × ℝ => (Real.log (c * y.1 + (1 - c) * y.2) +
      (c' - c) * ((y.1 - y.2) / (c * y.1 + (1 - c) * y.2))) -
      Real.log (c' * y.1 + (1 - c') * y.2) := by
    filter_upwards [hpos] with y hy
    exact sub_nonneg.2 (log_mix_le_tangent hy.1 hy.2 hc.1 hc.2 hc'.1 hc'.2)
  rw [integral_pos_iff_support_of_nonneg_ae hle (hint2.sub hint1)]
  refine lt_of_lt_of_le (pos_iff_ne_zero.2 hne) (measure_mono_ae ?_)
  filter_upwards [hpos] with y hy hy12
  exact (sub_pos.2 (log_mix_lt_tangent hy.1 hy.2 hc.1 hc.2 hc'.1 hc'.2 hcc hy12)).ne'

-- A ratio `v / u` of functions positive almost everywhere, with finite lower integral, is
-- integrable, and its integral is the lower integral.
private lemma integrable_ratio_of_lintegral_ne_top {u v : ℝ × ℝ → ℝ} (hu : Measurable u)
    (hv : Measurable v) (huv : ∀ᵐ y ∂κ, 0 < u y ∧ 0 < v y)
    (hfin : ∫⁻ y, ENNReal.ofReal (v y / u y) ∂κ ≠ ⊤) :
    Integrable (fun y => v y / u y) κ ∧
      ∫ y, v y / u y ∂κ = (∫⁻ y, ENNReal.ofReal (v y / u y) ∂κ).toReal := by
  have hnn : 0 ≤ᵐ[κ] fun y => v y / u y := by
    filter_upwards [huv] with y hy
    exact (div_pos hy.2 hy.1).le
  refine ⟨?_, integral_eq_lintegral_of_nonneg_ae hnn (hv.div hu).aestronglyMeasurable⟩
  refine (integrable_toReal_of_lintegral_ne_top (hv.div hu).ennreal_ofReal.aemeasurable
    hfin).congr ?_
  filter_upwards [hnn] with y hy
  exact ENNReal.toReal_ofReal hy

-- When `∫⁻ ofReal (y.2 / y.1) < 1`, the choice `1` beats every other choice in `[0, 1]`
-- (probability measure with coordinates positive a.e. and integrable logarithms).
private lemma logFitnessIntegral_lt_one [IsProbabilityMeasure κ]
    (hpos : ∀ᵐ y ∂κ, 0 < y.1 ∧ 0 < y.2) (h1 : Integrable (fun y : ℝ × ℝ => Real.log y.1) κ)
    (h2 : Integrable (fun y : ℝ × ℝ => Real.log y.2) κ)
    (hA : ∫⁻ y, ENNReal.ofReal (y.2 / y.1) ∂κ < 1) {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1)
    (hc1 : c ≠ 1) : logFitnessIntegral κ c < logFitnessIntegral κ 1 := by
  obtain ⟨hint, heq⟩ := integrable_ratio_of_lintegral_ne_top (u := fun y => y.1)
    (v := fun y => y.2) measurable_fst measurable_snd hpos
    (ne_top_of_lt (hA.trans ENNReal.one_lt_top))
  have hlt : ∫ y, y.2 / y.1 ∂κ < 1 := by
    rw [heq]
    simpa using (ENNReal.toReal_lt_toReal (ne_top_of_lt (hA.trans ENNReal.one_lt_top))
      ENNReal.one_ne_top).2 hA
  have hd : (fun y : ℝ × ℝ => (y.1 - y.2) / (1 * y.1 + (1 - 1) * y.2)) =ᵐ[κ]
      fun y => 1 - y.2 / y.1 := by
    filter_upwards [hpos] with y hy
    rw [show (1 : ℝ) * y.1 + (1 - 1) * y.2 = y.1 by ring, sub_div, div_self hy.1.ne']
  have hdint : Integrable (fun y : ℝ × ℝ => (y.1 - y.2) / (1 * y.1 + (1 - 1) * y.2)) κ :=
    ((integrable_const 1).sub hint).congr hd.symm
  have hdpos : 0 < ∫ y, (y.1 - y.2) / (1 * y.1 + (1 - 1) * y.2) ∂κ := by
    rw [integral_congr_ae hd, integral_sub (integrable_const 1) hint]
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
    linarith
  have htan := logFitnessIntegral_le_tangent hpos h1 h2 (c := 1) (c' := c)
    ⟨zero_le_one, le_rfl⟩ hc hdint
  have hc1' : c - 1 < 0 := sub_neg.2 (lt_of_le_of_ne hc.2 hc1)
  nlinarith

-- When `∫⁻ ofReal (y.1 / y.2) < 1`, the choice `0` beats every other choice in `[0, 1]`
-- (hypotheses of `logFitnessIntegral_lt_one`).
private lemma logFitnessIntegral_lt_zero [IsProbabilityMeasure κ]
    (hpos : ∀ᵐ y ∂κ, 0 < y.1 ∧ 0 < y.2) (h1 : Integrable (fun y : ℝ × ℝ => Real.log y.1) κ)
    (h2 : Integrable (fun y : ℝ × ℝ => Real.log y.2) κ)
    (hC : ∫⁻ y, ENNReal.ofReal (y.1 / y.2) ∂κ < 1) {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1)
    (hc0 : c ≠ 0) : logFitnessIntegral κ c < logFitnessIntegral κ 0 := by
  obtain ⟨hint, heq⟩ := integrable_ratio_of_lintegral_ne_top (u := fun y => y.2)
    (v := fun y => y.1) measurable_snd measurable_fst (hpos.mono fun y hy => ⟨hy.2, hy.1⟩)
    (ne_top_of_lt (hC.trans ENNReal.one_lt_top))
  have hlt : ∫ y, y.1 / y.2 ∂κ < 1 := by
    rw [heq]
    simpa using (ENNReal.toReal_lt_toReal (ne_top_of_lt (hC.trans ENNReal.one_lt_top))
      ENNReal.one_ne_top).2 hC
  have hd : (fun y : ℝ × ℝ => (y.1 - y.2) / (0 * y.1 + (1 - 0) * y.2)) =ᵐ[κ]
      fun y => y.1 / y.2 - 1 := by
    filter_upwards [hpos] with y hy
    rw [show (0 : ℝ) * y.1 + (1 - 0) * y.2 = y.2 by ring, sub_div, div_self hy.2.ne']
  have hdint : Integrable (fun y : ℝ × ℝ => (y.1 - y.2) / (0 * y.1 + (1 - 0) * y.2)) κ :=
    (hint.sub (integrable_const 1)).congr hd.symm
  have hdneg : ∫ y, (y.1 - y.2) / (0 * y.1 + (1 - 0) * y.2) ∂κ < 0 := by
    rw [integral_congr_ae hd, integral_sub hint (integrable_const 1)]
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
    linarith
  have htan := logFitnessIntegral_le_tangent hpos h1 h2 (c := 0) (c' := c)
    ⟨le_rfl, zero_le_one⟩ hc hdint
  have hc0' : 0 < c - 0 := by rw [sub_zero]; exact lt_of_le_of_ne hc.1 (Ne.symm hc0)
  nlinarith

-- The log-fitness integral is continuous on `[0, 1]` (hypotheses of `integrable_log_mix`).
private lemma continuousOn_logFitnessIntegral (hpos : ∀ᵐ y ∂κ, 0 < y.1 ∧ 0 < y.2)
    (h1 : Integrable (fun y : ℝ × ℝ => Real.log y.1) κ)
    (h2 : Integrable (fun y : ℝ × ℝ => Real.log y.2) κ) :
    ContinuousOn (logFitnessIntegral κ) (Icc 0 1) := by
  unfold logFitnessIntegral
  refine continuousOn_of_dominated (bound := fun y : ℝ × ℝ => |Real.log y.1| + |Real.log y.2|)
    (fun c _ => (by fun_prop : Measurable fun y : ℝ × ℝ =>
      Real.log (c * y.1 + (1 - c) * y.2)).aestronglyMeasurable) (fun c hc => ?_)
    (h1.abs.add h2.abs) ?_
  · filter_upwards [hpos] with y hy
    rw [Real.norm_eq_abs]
    exact abs_log_mix_le hy.1 hy.2 hc.1 hc.2
  · filter_upwards [hpos] with y hy
    exact ContinuousOn.log (by fun_prop) fun c hc => (mix_pos hy.1 hy.2 hc.1 hc.2).ne'

-- The integral of the marginal ratio is continuous at each `c ∈ (0, 1)`, for a finite measure
-- with coordinates positive almost everywhere.
private lemma continuousAt_integral_mix_ratio [IsFiniteMeasure κ]
    (hpos : ∀ᵐ y ∂κ, 0 < y.1 ∧ 0 < y.2) {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1) :
    ContinuousAt (fun c' => ∫ y, (y.1 - y.2) / (c' * y.1 + (1 - c') * y.2) ∂κ) c := by
  have hnhds : Ioo (c / 2) ((1 + c) / 2) ∈ 𝓝 c :=
    Ioo_mem_nhds (by linarith [hc.1]) (by linarith [hc.2])
  refine continuousAt_of_dominated (bound := fun _ => 2 / c + 2 / (1 - c))
    (Eventually.of_forall fun c' => (by fun_prop : Measurable fun y : ℝ × ℝ =>
      (y.1 - y.2) / (c' * y.1 + (1 - c') * y.2)).aestronglyMeasurable) ?_
    (integrable_const _) ?_
  · filter_upwards [hnhds] with c' hc'
    filter_upwards [hpos] with y hy
    have h0 : 0 < c' := by linarith [hc'.1, hc.1]
    have h1 : c' < 1 := by linarith [hc'.2, hc.2]
    rw [Real.norm_eq_abs]
    refine (abs_mix_ratio_le hy.1 hy.2 h0 h1).trans ?_
    have h3 : 1 / c' ≤ 2 / c := by
      rw [div_le_div_iff₀ h0 hc.1]
      linarith [hc'.1]
    have h4 : 1 / (1 - c') ≤ 2 / (1 - c) := by
      rw [div_le_div_iff₀ (by linarith) (by linarith [hc.2])]
      linarith [hc'.2]
    linarith
  · filter_upwards [hpos] with y hy
    exact continuousAt_const.div (by fun_prop) (mix_pos hy.1 hy.2 hc.1.le hc.2.le).ne'

-- At a maximizer `c ∈ (0, 1)` of the log-fitness integral over `[0, 1]`, the integral of the
-- marginal ratio vanishes (finite measure, hypotheses of `integrable_log_mix`).
private lemma integral_mix_ratio_eq_zero_of_isMaxOn [IsFiniteMeasure κ]
    (hpos : ∀ᵐ y ∂κ, 0 < y.1 ∧ 0 < y.2) (h1 : Integrable (fun y : ℝ × ℝ => Real.log y.1) κ)
    (h2 : Integrable (fun y : ℝ × ℝ => Real.log y.2) κ) {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1)
    (hmax : IsMaxOn (logFitnessIntegral κ) (Icc 0 1) c) :
    ∫ y, (y.1 - y.2) / (c * y.1 + (1 - c) * y.2) ∂κ = 0 := by
  have hcont := continuousAt_integral_mix_ratio hpos hc
  have hright : ∀ c' ∈ Ioo c 1, ∫ y, (y.1 - y.2) / (c' * y.1 + (1 - c') * y.2) ∂κ ≤ 0 := by
    intro c' hc'
    have hc'01 : c' ∈ Ioo (0 : ℝ) 1 := ⟨hc.1.trans hc'.1, hc'.2⟩
    have htan := logFitnessIntegral_le_tangent hpos h1 h2 (c := c') (c' := c)
      (Ioo_subset_Icc_self hc'01) (Ioo_subset_Icc_self hc) (integrable_mix_ratio hpos hc'01)
    have hm := isMaxOn_iff.1 hmax c' (Ioo_subset_Icc_self hc'01)
    have hlt : c - c' < 0 := sub_neg.2 hc'.1
    nlinarith
  have hleft : ∀ c' ∈ Ioo 0 c, 0 ≤ ∫ y, (y.1 - y.2) / (c' * y.1 + (1 - c') * y.2) ∂κ := by
    intro c' hc'
    have hc'01 : c' ∈ Ioo (0 : ℝ) 1 := ⟨hc'.1, hc'.2.trans hc.2⟩
    have htan := logFitnessIntegral_le_tangent hpos h1 h2 (c := c') (c' := c)
      (Ioo_subset_Icc_self hc'01) (Ioo_subset_Icc_self hc) (integrable_mix_ratio hpos hc'01)
    have hm := isMaxOn_iff.1 hmax c' (Ioo_subset_Icc_self hc'01)
    have hlt : 0 < c - c' := sub_pos.2 hc'.2
    nlinarith
  apply le_antisymm
  · have hev : ∀ᶠ c' in 𝓝[>] c,
        ∫ y, (y.1 - y.2) / (c' * y.1 + (1 - c') * y.2) ∂κ ≤ 0 :=
      Filter.mem_of_superset (Ioo_mem_nhdsGT hc.2) hright
    exact le_of_tendsto (hcont.tendsto.mono_left nhdsWithin_le_nhds) hev
  · have hev : ∀ᶠ c' in 𝓝[<] c,
        0 ≤ ∫ y, (y.1 - y.2) / (c' * y.1 + (1 - c') * y.2) ∂κ :=
      Filter.mem_of_superset (Ioo_mem_nhdsLT hc.1) hleft
    exact ge_of_tendsto (hcont.tendsto.mono_left nhdsWithin_le_nhds) hev

-- Fatou's lemma at an endpoint: if `∫ v / ((1 - h) * u + h * v) ≤ 1` for every `h ∈ (0, 1)`,
-- for measurable `u, v` positive almost everywhere under a finite measure, then
-- `∫⁻ ofReal (v / u) ≤ 1`.
private lemma lintegral_ratio_le_one [IsFiniteMeasure κ] {u v : ℝ × ℝ → ℝ} (hu : Measurable u)
    (hv : Measurable v) (huv : ∀ᵐ y ∂κ, 0 < u y ∧ 0 < v y)
    (h : ∀ h ∈ Ioo (0 : ℝ) 1, ∫ y, v y / ((1 - h) * u y + h * v y) ∂κ ≤ 1) :
    ∫⁻ y, ENNReal.ofReal (v y / u y) ∂κ ≤ 1 := by
  set hn : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 2) with hn_def
  have hn_mem : ∀ n, hn n ∈ Ioo (0 : ℝ) 1 := by
    intro n
    have : (0 : ℝ) ≤ n := n.cast_nonneg
    refine ⟨by positivity, ?_⟩
    rw [hn_def, div_lt_one (by positivity)]
    linarith
  have hn_lim : Tendsto hn atTop (𝓝 0) := by
    refine (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr
      fun n => ?_
    simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one, hn_def]
    ring
  set f : ℕ → ℝ × ℝ → ℝ≥0∞ := fun n y => ENNReal.ofReal (v y / ((1 - hn n) * u y + hn n * v y))
    with hf_def
  have hf_meas : ∀ n, Measurable (f n) := fun n =>
    (hv.div ((measurable_const.mul hu).add (measurable_const.mul hv))).ennreal_ofReal
  have hf_int : ∀ n, ∫⁻ y, f n y ∂κ ≤ 1 := by
    intro n
    have hh := hn_mem n
    have hL : ∀ y, 0 < u y ∧ 0 < v y → 0 < (1 - hn n) * u y + hn n * v y := fun y hy =>
      add_pos (mul_pos (sub_pos.2 hh.2) hy.1) (mul_pos hh.1 hy.2)
    have hnn : 0 ≤ᵐ[κ] fun y => v y / ((1 - hn n) * u y + hn n * v y) := by
      filter_upwards [huv] with y hy
      exact div_nonneg hy.2.le (hL y hy).le
    have hbound : Integrable (fun y => v y / ((1 - hn n) * u y + hn n * v y)) κ := by
      refine Integrable.of_bound
        (hv.div ((measurable_const.mul hu).add (measurable_const.mul hv))).aestronglyMeasurable
        (1 / hn n) ?_
      filter_upwards [huv] with y hy
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hy.2.le (hL y hy).le),
        div_le_div_iff₀ (hL y hy) hh.1]
      nlinarith [mul_pos (sub_pos.2 hh.2) hy.1]
    rw [hf_def, ← ofReal_integral_eq_lintegral_ofReal hbound hnn]
    exact ENNReal.ofReal_le_one.2 (h _ hh)
  have hlim : ∀ᵐ y ∂κ, Tendsto (fun n => f n y) atTop (𝓝 (ENNReal.ofReal (v y / u y))) := by
    filter_upwards [huv] with y hy
    refine (ENNReal.continuous_ofReal.tendsto _).comp ?_
    have hL : Tendsto (fun n => (1 - hn n) * u y + hn n * v y) atTop
        (𝓝 ((1 - 0) * u y + 0 * v y)) :=
      ((tendsto_const_nhds.sub hn_lim).mul tendsto_const_nhds).add
        (hn_lim.mul tendsto_const_nhds)
    rw [sub_zero, one_mul, zero_mul, add_zero] at hL
    exact tendsto_const_nhds.div hL hy.1.ne'
  calc ∫⁻ y, ENNReal.ofReal (v y / u y) ∂κ = ∫⁻ y, liminf (fun n => f n y) atTop ∂κ := by
        refine lintegral_congr_ae ?_
        filter_upwards [hlim] with y hy
        exact hy.liminf_eq.symm
    _ ≤ liminf (fun n => ∫⁻ y, f n y ∂κ) atTop := lintegral_liminf_le hf_meas
    _ ≤ 1 := liminf_le_of_frequently_le' (Frequently.of_forall hf_int)

-- In the case of the roots, a maximizer at `1` satisfies the first-order condition there
-- (probability measure, hypotheses of `integrable_log_mix`).
private lemma foc_one_of_isMaxOn [IsProbabilityMeasure κ] (hpos : ∀ᵐ y ∂κ, 0 < y.1 ∧ 0 < y.2)
    (h1 : Integrable (fun y : ℝ × ℝ => Real.log y.1) κ)
    (h2 : Integrable (fun y : ℝ × ℝ => Real.log y.2) κ)
    (hB : 1 ≤ ∫⁻ y, ENNReal.ofReal (y.2 / y.1) ∂κ)
    (hmax : IsMaxOn (logFitnessIntegral κ) (Icc 0 1) 1) :
    Integrable (fun y : ℝ × ℝ => (y.1 - y.2) / (1 * y.1 + (1 - 1) * y.2)) κ ∧
      ∫ y, (y.1 - y.2) / (1 * y.1 + (1 - 1) * y.2) ∂κ = 0 := by
  have hstep : ∀ h ∈ Ioo (0 : ℝ) 1, ∫ y, y.2 / ((1 - h) * y.1 + h * y.2) ∂κ ≤ 1 := by
    intro h hh
    have hc : 1 - h ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hh.2], by linarith [hh.1]⟩
    have htan := logFitnessIntegral_le_tangent hpos h1 h2 (c := 1 - h) (c' := 1)
      (Ioo_subset_Icc_self hc) ⟨zero_le_one, le_rfl⟩ (integrable_mix_ratio hpos hc)
    have hm := isMaxOn_iff.1 hmax (1 - h) (Ioo_subset_Icc_self hc)
    have hcoef : 0 < 1 - (1 - h) := by linarith [hh.1]
    have hD : 0 ≤ ∫ y, (y.1 - y.2) / ((1 - h) * y.1 + (1 - (1 - h)) * y.2) ∂κ := by
      by_contra hneg
      have := mul_neg_of_pos_of_neg hcoef (not_le.1 hneg)
      linarith
    have hL : ∀ y : ℝ × ℝ, 0 < y.1 ∧ 0 < y.2 → 0 < (1 - h) * y.1 + h * y.2 := fun y hy =>
      add_pos (mul_pos (sub_pos.2 hh.2) hy.1) (mul_pos hh.1 hy.2)
    have hint : Integrable (fun y : ℝ × ℝ => y.2 / ((1 - h) * y.1 + h * y.2)) κ := by
      refine Integrable.of_bound (by fun_prop : Measurable fun y : ℝ × ℝ =>
        y.2 / ((1 - h) * y.1 + h * y.2)).aestronglyMeasurable (1 / h) ?_
      filter_upwards [hpos] with y hy
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hy.2.le (hL y hy).le),
        div_le_div_iff₀ (hL y hy) hh.1]
      nlinarith [mul_pos (sub_pos.2 hh.2) hy.1]
    have hpt : (fun y : ℝ × ℝ => (y.1 - y.2) / ((1 - h) * y.1 + (1 - (1 - h)) * y.2)) =ᵐ[κ]
        fun y => (1 - y.2 / ((1 - h) * y.1 + h * y.2)) / (1 - h) := by
      filter_upwards [hpos] with y hy
      have hLne : (1 - h) * y.1 + h * y.2 ≠ 0 := (hL y hy).ne'
      have h1h : (1 : ℝ) - h ≠ 0 := (sub_pos.2 hh.2).ne'
      rw [show (1 : ℝ) - (1 - h) = h by ring, eq_div_iff h1h, one_sub_div hLne,
        div_mul_eq_mul_div]
      congr 1
      ring
    rw [integral_congr_ae hpt, integral_div, integral_sub (integrable_const 1) hint] at hD
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at hD
    have h1h : 0 < 1 - h := sub_pos.2 hh.2
    rcases div_nonneg_iff.1 hD with ⟨h3, _⟩ | ⟨_, h4⟩
    · linarith
    · linarith
  have hle := lintegral_ratio_le_one (u := fun y : ℝ × ℝ => y.1) (v := fun y => y.2)
    measurable_fst measurable_snd hpos hstep
  have heq : ∫⁻ y, ENNReal.ofReal (y.2 / y.1) ∂κ = 1 := le_antisymm hle hB
  obtain ⟨hint, hval⟩ := integrable_ratio_of_lintegral_ne_top (u := fun y : ℝ × ℝ => y.1)
    (v := fun y => y.2) measurable_fst measurable_snd hpos (by rw [heq]; exact ENNReal.one_ne_top)
  rw [heq, ENNReal.toReal_one] at hval
  have hd : (fun y : ℝ × ℝ => (y.1 - y.2) / (1 * y.1 + (1 - 1) * y.2)) =ᵐ[κ]
      fun y => 1 - y.2 / y.1 := by
    filter_upwards [hpos] with y hy
    rw [show (1 : ℝ) * y.1 + (1 - 1) * y.2 = y.1 by ring, sub_div, div_self hy.1.ne']
  refine ⟨((integrable_const 1).sub hint).congr hd.symm, ?_⟩
  rw [integral_congr_ae hd, integral_sub (integrable_const 1) hint, hval]
  simp

-- In the case of the roots, a maximizer at `0` satisfies the first-order condition there
-- (hypotheses of `foc_one_of_isMaxOn`).
private lemma foc_zero_of_isMaxOn [IsProbabilityMeasure κ] (hpos : ∀ᵐ y ∂κ, 0 < y.1 ∧ 0 < y.2)
    (h1 : Integrable (fun y : ℝ × ℝ => Real.log y.1) κ)
    (h2 : Integrable (fun y : ℝ × ℝ => Real.log y.2) κ)
    (hB : 1 ≤ ∫⁻ y, ENNReal.ofReal (y.1 / y.2) ∂κ)
    (hmax : IsMaxOn (logFitnessIntegral κ) (Icc 0 1) 0) :
    Integrable (fun y : ℝ × ℝ => (y.1 - y.2) / (0 * y.1 + (1 - 0) * y.2)) κ ∧
      ∫ y, (y.1 - y.2) / (0 * y.1 + (1 - 0) * y.2) ∂κ = 0 := by
  have hpos' : ∀ᵐ y ∂κ, 0 < y.2 ∧ 0 < y.1 := hpos.mono fun y hy => ⟨hy.2, hy.1⟩
  have hstep : ∀ h ∈ Ioo (0 : ℝ) 1, ∫ y, y.1 / ((1 - h) * y.2 + h * y.1) ∂κ ≤ 1 := by
    intro h hh
    have htan := logFitnessIntegral_le_tangent hpos h1 h2 (c := h) (c' := 0)
      (Ioo_subset_Icc_self hh) ⟨le_rfl, zero_le_one⟩ (integrable_mix_ratio hpos hh)
    have hm := isMaxOn_iff.1 hmax h (Ioo_subset_Icc_self hh)
    have hD : ∫ y, (y.1 - y.2) / (h * y.1 + (1 - h) * y.2) ∂κ ≤ 0 := by
      nlinarith [hh.1]
    have hL : ∀ y : ℝ × ℝ, 0 < y.2 ∧ 0 < y.1 → 0 < (1 - h) * y.2 + h * y.1 := fun y hy =>
      add_pos (mul_pos (sub_pos.2 hh.2) hy.1) (mul_pos hh.1 hy.2)
    have hint : Integrable (fun y : ℝ × ℝ => y.1 / ((1 - h) * y.2 + h * y.1)) κ := by
      refine Integrable.of_bound (by fun_prop : Measurable fun y : ℝ × ℝ =>
        y.1 / ((1 - h) * y.2 + h * y.1)).aestronglyMeasurable (1 / h) ?_
      filter_upwards [hpos'] with y hy
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hy.2.le (hL y hy).le),
        div_le_div_iff₀ (hL y hy) hh.1]
      nlinarith [mul_pos (sub_pos.2 hh.2) hy.1]
    have hpt : (fun y : ℝ × ℝ => (y.1 - y.2) / (h * y.1 + (1 - h) * y.2)) =ᵐ[κ]
        fun y => (y.1 / ((1 - h) * y.2 + h * y.1) - 1) / (1 - h) := by
      filter_upwards [hpos'] with y hy
      have hLne : (1 - h) * y.2 + h * y.1 ≠ 0 := (hL y hy).ne'
      have h1h : (1 : ℝ) - h ≠ 0 := (sub_pos.2 hh.2).ne'
      rw [show h * y.1 + (1 - h) * y.2 = (1 - h) * y.2 + h * y.1 by ring, eq_div_iff h1h,
        div_sub_one hLne, div_mul_eq_mul_div]
      congr 1
      ring
    rw [integral_congr_ae hpt, integral_div, integral_sub hint (integrable_const 1)] at hD
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at hD
    have h1h : 0 < 1 - h := sub_pos.2 hh.2
    rcases div_nonpos_iff.1 hD with ⟨_, h4⟩ | ⟨h3, _⟩
    · linarith
    · linarith
  have hle := lintegral_ratio_le_one (u := fun y : ℝ × ℝ => y.2) (v := fun y => y.1)
    measurable_snd measurable_fst hpos' hstep
  have heq : ∫⁻ y, ENNReal.ofReal (y.1 / y.2) ∂κ = 1 := le_antisymm hle hB
  obtain ⟨hint, hval⟩ := integrable_ratio_of_lintegral_ne_top (u := fun y : ℝ × ℝ => y.2)
    (v := fun y => y.1) measurable_snd measurable_fst hpos' (by rw [heq]; exact ENNReal.one_ne_top)
  rw [heq, ENNReal.toReal_one] at hval
  have hd : (fun y : ℝ × ℝ => (y.1 - y.2) / (0 * y.1 + (1 - 0) * y.2)) =ᵐ[κ]
      fun y => y.1 / y.2 - 1 := by
    filter_upwards [hpos] with y hy
    rw [show (0 : ℝ) * y.1 + (1 - 0) * y.2 = y.2 by ring, sub_div, div_self hy.2.ne']
  refine ⟨(hint.sub (integrable_const 1)).congr hd.symm, ?_⟩
  rw [integral_congr_ae hd, integral_sub hint (integrable_const 1), hval]
  simp

-- For a probability measure with coordinates positive almost everywhere and integrable
-- logarithms, the maximizers of the log-fitness integral over `[0, 1]` are the choices of
-- `growthOptimalChoices`; these are nonempty, a single choice when the coordinates differ on a
-- set of positive measure, and the conditions of the cases `{1}` and `{0}` never hold together.
private theorem maximizers_eq_growthOptimalChoices [IsProbabilityMeasure κ]
    (hpos : ∀ᵐ y ∂κ, 0 < y.1 ∧ 0 < y.2) (h1 : Integrable (fun y : ℝ × ℝ => Real.log y.1) κ)
    (h2 : Integrable (fun y : ℝ × ℝ => Real.log y.2) κ) :
    {c ∈ Icc (0 : ℝ) 1 | IsMaxOn (logFitnessIntegral κ) (Icc 0 1) c} = growthOptimalChoices κ ∧
      (growthOptimalChoices κ).Nonempty ∧
      (κ {y | y.1 ≠ y.2} ≠ 0 → (growthOptimalChoices κ).Subsingleton) ∧
      ¬ (∫⁻ y, ENNReal.ofReal (y.2 / y.1) ∂κ < 1 ∧ ∫⁻ y, ENNReal.ofReal (y.1 / y.2) ∂κ < 1) := by
  have hexcl : ¬ (∫⁻ y, ENNReal.ofReal (y.2 / y.1) ∂κ < 1 ∧
      ∫⁻ y, ENNReal.ofReal (y.1 / y.2) ∂κ < 1) := by
    rintro ⟨hA, hC⟩
    have h01 := logFitnessIntegral_lt_one hpos h1 h2 hA ⟨le_rfl, zero_le_one⟩ zero_ne_one
    have h10 := logFitnessIntegral_lt_zero hpos h1 h2 hC ⟨zero_le_one, le_rfl⟩ one_ne_zero
    linarith
  unfold growthOptimalChoices
  by_cases hA : ∫⁻ y, ENNReal.ofReal (y.2 / y.1) ∂κ < 1
  · rw [ite_eq_left hA]
    refine ⟨?_, singleton_nonempty 1, fun _ => subsingleton_singleton, hexcl⟩
    ext c
    simp only [mem_ofPred_eq, mem_singleton_iff]
    constructor
    · rintro ⟨hc, hmax⟩
      by_contra hc1
      have h3 := logFitnessIntegral_lt_one hpos h1 h2 hA hc hc1
      have h4 := isMaxOn_iff.1 hmax 1 ⟨zero_le_one, le_rfl⟩
      linarith
    · rintro rfl
      refine ⟨⟨zero_le_one, le_rfl⟩, isMaxOn_iff.2 fun c hc => ?_⟩
      rcases eq_or_ne c 1 with rfl | hc1
      · exact le_rfl
      · exact (logFitnessIntegral_lt_one hpos h1 h2 hA hc hc1).le
  rw [ite_eq_right hA]
  by_cases hC : ∫⁻ y, ENNReal.ofReal (y.1 / y.2) ∂κ < 1
  · rw [ite_eq_left hC]
    refine ⟨?_, singleton_nonempty 0, fun _ => subsingleton_singleton, hexcl⟩
    ext c
    simp only [mem_ofPred_eq, mem_singleton_iff]
    constructor
    · rintro ⟨hc, hmax⟩
      by_contra hc0
      have h3 := logFitnessIntegral_lt_zero hpos h1 h2 hC hc hc0
      have h4 := isMaxOn_iff.1 hmax 0 ⟨le_rfl, zero_le_one⟩
      linarith
    · rintro rfl
      refine ⟨⟨le_rfl, zero_le_one⟩, isMaxOn_iff.2 fun c hc => ?_⟩
      rcases eq_or_ne c 0 with rfl | hc0
      · exact le_rfl
      · exact (logFitnessIntegral_lt_zero hpos h1 h2 hC hc hc0).le
  rw [ite_eq_right hC]
  have hB2 : 1 ≤ ∫⁻ y, ENNReal.ofReal (y.2 / y.1) ∂κ := not_lt.1 hA
  have hB1 : 1 ≤ ∫⁻ y, ENNReal.ofReal (y.1 / y.2) ∂κ := not_lt.1 hC
  have hiff : ∀ c ∈ Icc (0 : ℝ) 1, IsMaxOn (logFitnessIntegral κ) (Icc 0 1) c ↔
      (Integrable (fun y : ℝ × ℝ => (y.1 - y.2) / (c * y.1 + (1 - c) * y.2)) κ ∧
        ∫ y, (y.1 - y.2) / (c * y.1 + (1 - c) * y.2) ∂κ = 0) := by
    intro c hc
    constructor
    · intro hmax
      rcases eq_or_lt_of_le hc.1 with h0 | h0
      · subst h0
        exact foc_zero_of_isMaxOn hpos h1 h2 hB1 hmax
      rcases eq_or_lt_of_le hc.2 with h1' | h1'
      · subst h1'
        exact foc_one_of_isMaxOn hpos h1 h2 hB2 hmax
      exact ⟨integrable_mix_ratio hpos ⟨h0, h1'⟩,
        integral_mix_ratio_eq_zero_of_isMaxOn hpos h1 h2 ⟨h0, h1'⟩ hmax⟩
    · rintro ⟨hd, h0⟩
      refine isMaxOn_iff.2 fun c' hc' => ?_
      have h3 := logFitnessIntegral_le_tangent hpos h1 h2 hc hc' hd
      rw [h0, mul_zero, add_zero] at h3
      exact h3
  refine ⟨?_, ?_, ?_, hexcl⟩
  · ext c
    simp only [mem_ofPred_eq]
    exact ⟨fun ⟨hc, h⟩ => ⟨hc, (hiff c hc).1 h⟩, fun ⟨hc, h⟩ => ⟨hc, (hiff c hc).2 h⟩⟩
  · obtain ⟨c, hc, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 zero_le_one)
      (continuousOn_logFitnessIntegral hpos h1 h2)
    exact ⟨c, hc, (hiff c hc).1 hmax⟩
  · intro hne c hc c' hc'
    by_contra hcc
    have h3 := logFitnessIntegral_lt_tangent hpos h1 h2 hc.1 hc'.1 hc.2.1 (Ne.symm hcc) hne
    have h4 := logFitnessIntegral_lt_tangent hpos h1 h2 hc'.1 hc.1 hc'.2.1 hcc hne
    rw [hc.2.2, mul_zero, add_zero] at h3
    rw [hc'.2.2, mul_zero, add_zero] at h4
    linarith

-- The supremum of the rationals `q ∈ (0, 1)` at which the integral of the marginal ratio is
-- positive (`0` if there is none) maximizes the log-fitness integral over `[0, 1]` (probability
-- measure, hypotheses of `integrable_log_mix`).
private lemma isMaxOn_iSup_rat [IsProbabilityMeasure κ] (hpos : ∀ᵐ y ∂κ, 0 < y.1 ∧ 0 < y.2)
    (h1 : Integrable (fun y : ℝ × ℝ => Real.log y.1) κ)
    (h2 : Integrable (fun y : ℝ × ℝ => Real.log y.2) κ) :
    IsMaxOn (logFitnessIntegral κ) (Icc 0 1)
      (⨆ q : ℚ, if 0 < (q : ℝ) ∧ (q : ℝ) < 1 ∧
        0 < ∫ y, (y.1 - y.2) / (q * y.1 + (1 - q) * y.2) ∂κ then (q : ℝ) else 0) := by
  set D : ℝ → ℝ := fun c => ∫ y, (y.1 - y.2) / (c * y.1 + (1 - c) * y.2) ∂κ with hD
  set t : ℚ → ℝ := fun q => if 0 < (q : ℝ) ∧ (q : ℝ) < 1 ∧ 0 < D q then (q : ℝ) else 0
    with ht
  change IsMaxOn (logFitnessIntegral κ) (Icc 0 1) (⨆ q, t q)
  set c₀ := ⨆ q, t q with hc₀
  have ht01 : ∀ q, 0 ≤ t q ∧ t q ≤ 1 := by
    intro q
    simp only [ht]
    split_ifs with h
    · exact ⟨h.1.le, h.2.1.le⟩
    · exact ⟨le_rfl, zero_le_one⟩
  have hbdd : BddAbove (range t) := ⟨1, by rintro _ ⟨q, rfl⟩; exact (ht01 q).2⟩
  have hc0 : 0 ≤ c₀ := le_ciSup_of_le hbdd 0 (ht01 0).1
  have hc1 : c₀ ≤ 1 := ciSup_le fun q => (ht01 q).2
  have hanti : ∀ c c', 0 < c → c ≤ c' → c' < 1 → D c' ≤ D c := fun c c' h0 hcc h1' =>
    integral_mono_ae (integrable_mix_ratio hpos ⟨h0.trans_le hcc, h1'⟩)
      (integrable_mix_ratio hpos ⟨h0, hcc.trans_lt h1'⟩)
      (by filter_upwards [hpos] with y hy; exact mix_ratio_antitone hy.1 hy.2 h0.le hcc h1'.le)
  have hii : ∀ q : ℚ, c₀ < q → (q : ℝ) < 1 → D q ≤ 0 := by
    intro q hq hq1
    by_contra hneg
    have htq : t q = q := ite_eq_left ⟨hc0.trans_lt hq, hq1, not_le.1 hneg⟩
    have := le_ciSup hbdd q
    linarith
  have hiii : ∀ q : ℚ, 0 < (q : ℝ) → (q : ℝ) < c₀ → 0 < D q := by
    intro q hq0 hq
    obtain ⟨q', hq'⟩ := exists_lt_of_lt_ciSup hq
    by_cases hcond : 0 < (q' : ℝ) ∧ (q' : ℝ) < 1 ∧ 0 < D q'
    · have htq : t q' = q' := ite_eq_left hcond
      rw [htq] at hq'
      exact lt_of_lt_of_le hcond.2.2 (hanti q q' hq0 hq'.le hcond.2.1)
    · have htq : t q' = 0 := ite_eq_right hcond
      rw [htq] at hq'
      linarith
  have hE := continuousOn_logFitnessIntegral hpos h1 h2
  refine isMaxOn_iff.2 fun c hc => ?_
  rcases eq_or_lt_of_le hc0 with h0 | h0
  · -- `c₀ = 0`: the choice `0` is a maximizer.
    rw [← h0]
    rcases eq_or_lt_of_le hc.1 with hc' | hc'
    · rw [← hc']
    by_contra hlt
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.1
      ((hE 0 ⟨le_rfl, zero_le_one⟩).eventually (gt_mem_nhds (not_le.1 hlt)))
    obtain ⟨q, hq0, hq⟩ := exists_rat_btwn (lt_min hδ hc')
    have hq1 : (q : ℝ) < 1 := (hq.trans_le (min_le_right _ _)).trans_le hc.2
    have hqD := hii q (h0 ▸ hq0) hq1
    have htan := logFitnessIntegral_le_tangent hpos h1 h2 (c := q) (c' := c) ⟨hq0.le, hq1.le⟩ hc
      (integrable_mix_ratio hpos ⟨hq0, hq1⟩)
    have hqc : 0 < c - q := sub_pos.2 (hq.trans_le (min_le_right _ _))
    have hmem : (q : ℝ) ∈ Metric.ball 0 δ ∩ Icc 0 1 := by
      refine ⟨?_, hq0.le, hq1.le⟩
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hq0]
      exact hq.trans_le (min_le_left _ _)
    have hlt' := hball hmem
    simp only [mem_ofPred_eq] at hlt'
    nlinarith
  rcases eq_or_lt_of_le hc1 with h1' | h1'
  · -- `c₀ = 1`: the choice `1` is a maximizer.
    rw [h1']
    rcases eq_or_lt_of_le hc.2 with hc' | hc'
    · rw [hc']
    by_contra hlt
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.1
      ((hE 1 ⟨zero_le_one, le_rfl⟩).eventually (gt_mem_nhds (not_le.1 hlt)))
    obtain ⟨q, hq0, hq⟩ := exists_rat_btwn (max_lt hc' (sub_lt_self 1 hδ))
    have hqc : c < q := (le_max_left _ _).trans_lt hq0
    have hq0' : 0 < (q : ℝ) := hc.1.trans_lt hqc
    have hqD := hiii q hq0' (h1' ▸ hq)
    have htan := logFitnessIntegral_le_tangent hpos h1 h2 (c := q) (c' := c) ⟨hq0'.le, hq.le⟩ hc
      (integrable_mix_ratio hpos ⟨hq0', hq⟩)
    have hmem : (q : ℝ) ∈ Metric.ball 1 δ ∩ Icc 0 1 := by
      refine ⟨?_, hq0'.le, hq.le⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [le_max_right c (1 - δ)]
    have hlt' := hball hmem
    simp only [mem_ofPred_eq] at hlt'
    have : (c - q) * D q < 0 := mul_neg_of_neg_of_pos (sub_neg.2 hqc) hqD
    linarith
  -- `0 < c₀ < 1`: the first-order condition holds at `c₀`.
  have hcont := continuousAt_integral_mix_ratio hpos ⟨h0, h1'⟩
  have hDc : D c₀ = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hneg | hpos'
    · obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 (hcont.eventually (gt_mem_nhds hneg))
      obtain ⟨q, hq0, hq⟩ := exists_rat_btwn (max_lt (sub_lt_self c₀ hδ) h0)
      have hq0' : 0 < (q : ℝ) := (le_max_right _ _).trans_lt hq0
      have h3 := hiii q hq0' hq
      have h4 : D q < 0 := by
        refine hball ?_
        rw [Real.dist_eq, abs_lt]
        constructor <;> linarith [le_max_left (c₀ - δ) 0]
      linarith
    · obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 (hcont.eventually (lt_mem_nhds hpos'))
      obtain ⟨q, hq0, hq⟩ := exists_rat_btwn (lt_min (lt_add_of_pos_right c₀ hδ) h1')
      have h3 := hii q hq0 (hq.trans_le (min_le_right _ _))
      have h4 : 0 < D q := by
        refine hball ?_
        rw [Real.dist_eq, abs_lt]
        constructor <;> linarith [min_le_left (c₀ + δ) 1]
      linarith
  have htan := logFitnessIntegral_le_tangent hpos h1 h2 (c := c₀) (c' := c) ⟨hc0, hc1⟩ hc
    (integrable_mix_ratio hpos ⟨h0, h1'⟩)
  have : ∫ y, (y.1 - y.2) / (c₀ * y.1 + (1 - c₀) * y.2) ∂κ = 0 := hDc
  rw [this, mul_zero, add_zero] at htan
  exact htan

end LogOptimal

/-! ### Behaviors and the conditional law of the offspring numbers -/

section Behavior

variable {Ω 𝒮 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒮] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {S : Ω → 𝒮} {xa xb : Ω → ℝ}

-- For almost every observed information, the conditional law of the offspring numbers has
-- positive coordinates with integrable logarithms (for measurable information and offspring
-- numbers, positive almost surely, with integrable logarithms).
private lemma ae_condDistrib_good (hS : Measurable S) (hxa : Measurable xa) (hxb : Measurable xb)
    (hpos : ∀ᵐ ω ∂μ, 0 < xa ω ∧ 0 < xb ω) (h1 : Integrable (fun ω => Real.log (xa ω)) μ)
    (h2 : Integrable (fun ω => Real.log (xb ω)) μ) :
    ∀ᵐ s ∂(μ.map S),
      (∀ᵐ y ∂(condDistrib (fun ω => (xa ω, xb ω)) S μ s), 0 < y.1 ∧ 0 < y.2) ∧
      Integrable (fun y : ℝ × ℝ => Real.log y.1) (condDistrib (fun ω => (xa ω, xb ω)) S μ s) ∧
      Integrable (fun y : ℝ × ℝ => Real.log y.2) (condDistrib (fun ω => (xa ω, xb ω)) S μ s) := by
  have hY : Measurable fun ω => (xa ω, xb ω) := hxa.prodMk hxb
  have hjoint := compProd_map_condDistrib (μ := μ) hS.aemeasurable hY.aemeasurable
  have hSY : Measurable fun ω => (S ω, (xa ω, xb ω)) := hS.prodMk hY
  have hpos' : ∀ᵐ p ∂(μ.map S ⊗ₘ condDistrib (fun ω => (xa ω, xb ω)) S μ),
      0 < p.2.1 ∧ 0 < p.2.2 := by
    have hset : MeasurableSet {p : 𝒮 × (ℝ × ℝ) | 0 < p.2.1 ∧ 0 < p.2.2} :=
      (measurableSet_lt measurable_const (measurable_fst.comp measurable_snd)).inter
        (measurableSet_lt measurable_const (measurable_snd.comp measurable_snd))
    rw [hjoint]
    exact (ae_map_iff hSY.aemeasurable hset).2 hpos
  have hint : ∀ g : ℝ × ℝ → ℝ, Measurable g → Integrable (fun ω => g (xa ω, xb ω)) μ →
      ∀ᵐ s ∂(μ.map S), Integrable g (condDistrib (fun ω => (xa ω, xb ω)) S μ s) := by
    intro g hg hgi
    have hi : Integrable (fun p : 𝒮 × (ℝ × ℝ) => g p.2)
        (μ.map S ⊗ₘ condDistrib (fun ω => (xa ω, xb ω)) S μ) := by
      rw [hjoint]
      exact (integrable_map_measure (hg.comp measurable_snd).aestronglyMeasurable
        hSY.aemeasurable).2 hgi
    exact ((Measure.integrable_compProd_iff hi.aestronglyMeasurable).1 hi).1
  filter_upwards [Measure.ae_ae_of_ae_compProd hpos',
    hint (fun y => Real.log y.1) (by fun_prop) h1,
    hint (fun y => Real.log y.2) (by fun_prop) h2] with s hs1 hs2 hs3
  exact ⟨hs1, hs2, hs3⟩

-- The growth rate of a behavior is the integral over the information of its conditional
-- expected log fitness, which is integrable (hypotheses of `ae_condDistrib_good`; `f` measurable
-- with values in `[0, 1]`).
private lemma growthRate_eq_integral (hS : Measurable S) (hxa : Measurable xa)
    (hxb : Measurable xb) (hpos : ∀ᵐ ω ∂μ, 0 < xa ω ∧ 0 < xb ω)
    (h1 : Integrable (fun ω => Real.log (xa ω)) μ) (h2 : Integrable (fun ω => Real.log (xb ω)) μ)
    {f : 𝒮 → ℝ} (hf : Measurable f) (hf01 : ∀ s, f s ∈ Icc (0 : ℝ) 1) :
    Integrable (fun s => logFitnessIntegral (condDistrib (fun ω => (xa ω, xb ω)) S μ s) (f s))
        (μ.map S) ∧
      growthRate μ S xa xb f =
        ∫ s, logFitnessIntegral (condDistrib (fun ω => (xa ω, xb ω)) S μ s) (f s) ∂(μ.map S) := by
  have hY : Measurable fun ω => (xa ω, xb ω) := hxa.prodMk hxb
  have hjoint := compProd_map_condDistrib (μ := μ) hS.aemeasurable hY.aemeasurable
  have hSY : Measurable fun ω => (S ω, (xa ω, xb ω)) := hS.prodMk hY
  set F : 𝒮 × (ℝ × ℝ) → ℝ := fun p => Real.log (f p.1 * p.2.1 + (1 - f p.1) * p.2.2) with hF
  have hFm : Measurable F := by fun_prop
  have hint : Integrable F (μ.map S ⊗ₘ condDistrib (fun ω => (xa ω, xb ω)) S μ) := by
    rw [hjoint, integrable_map_measure hFm.aestronglyMeasurable hSY.aemeasurable]
    refine (h1.abs.add h2.abs).mono' (hFm.comp hSY).aestronglyMeasurable ?_
    filter_upwards [hpos] with ω hω
    rw [Real.norm_eq_abs]
    exact abs_log_mix_le hω.1 hω.2 (hf01 _).1 (hf01 _).2
  refine ⟨?_, ?_⟩
  · have hsm : StronglyMeasurable fun s =>
        ∫ y, F (s, y) ∂(condDistrib (fun ω => (xa ω, xb ω)) S μ s) :=
      hFm.stronglyMeasurable.integral_kernel_prod_right'
    exact ((Measure.integrable_compProd_iff hint.aestronglyMeasurable).1 hint).2.mono'
      hsm.aestronglyMeasurable (Eventually.of_forall fun s => norm_integral_le_integral_norm _)
  · have hmap : growthRate μ S xa xb f = ∫ p, F p ∂(μ.map fun ω => (S ω, (xa ω, xb ω))) :=
      (integral_map hSY.aemeasurable hFm.aestronglyMeasurable).symm
    rw [hmap, ← hjoint, Measure.integral_compProd hint]
    rfl

-- The conditional expected log fitness `s ↦ E[log (g s xa + (1 - g s) xb) | S = s]` of a
-- measurable `g` is measurable.
private lemma measurable_logFitnessIntegral_condDistrib {g : 𝒮 → ℝ} (hg : Measurable g) :
    Measurable fun s =>
      logFitnessIntegral (condDistrib (fun ω => (xa ω, xb ω)) S μ s) (g s) :=
  (StronglyMeasurable.integral_kernel_prod_right'
    (κ := condDistrib (fun ω => (xa ω, xb ω)) S μ)
    (f := fun p : 𝒮 × (ℝ × ℝ) => Real.log (g p.1 * p.2.1 + (1 - g p.1) * p.2.2))
    (by fun_prop : Measurable _).stronglyMeasurable).measurable

-- A behavior maximizing the conditional expected log fitness for almost every information is
-- growth-optimal (hypotheses of `growthRate_eq_integral`, for `f` and `g`).
private lemma growthRate_le_of_ae_isMaxOn (hS : Measurable S) (hxa : Measurable xa)
    (hxb : Measurable xb) (hpos : ∀ᵐ ω ∂μ, 0 < xa ω ∧ 0 < xb ω)
    (h1 : Integrable (fun ω => Real.log (xa ω)) μ) (h2 : Integrable (fun ω => Real.log (xb ω)) μ)
    {f g : 𝒮 → ℝ} (hf : Measurable f) (hf01 : ∀ s, f s ∈ Icc (0 : ℝ) 1) (hg : Measurable g)
    (hg01 : ∀ s, g s ∈ Icc (0 : ℝ) 1)
    (hmax : ∀ᵐ s ∂(μ.map S), IsMaxOn
      (logFitnessIntegral (condDistrib (fun ω => (xa ω, xb ω)) S μ s)) (Icc 0 1) (f s)) :
    growthRate μ S xa xb g ≤ growthRate μ S xa xb f := by
  obtain ⟨hif, hf'⟩ := growthRate_eq_integral hS hxa hxb hpos h1 h2 hf hf01
  obtain ⟨hig, hg'⟩ := growthRate_eq_integral hS hxa hxb hpos h1 h2 hg hg01
  rw [hf', hg']
  refine integral_mono_ae hig hif ?_
  filter_upwards [hmax] with s hs
  exact isMaxOn_iff.1 hs (g s) (hg01 s)

-- Some rational in `[0, 1]` lies within `δ > 0` of each point of `[0, 1]`.
private lemma exists_rat_mem_Icc_dist_lt {c δ : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) (hδ : 0 < δ) :
    ∃ q : ℚ, (q : ℝ) ∈ Icc (0 : ℝ) 1 ∧ dist (q : ℝ) c < δ := by
  rcases lt_or_eq_of_le hc.2 with hc1 | hc1
  · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (lt_min (lt_add_of_pos_right c hδ) hc1)
    refine ⟨q, ⟨hc.1.trans hq1.le, (hq2.trans_le (min_le_right _ _)).le⟩, ?_⟩
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [min_le_left (c + δ) 1]
  · have h0 : (0 : ℝ) < c := hc1 ▸ zero_lt_one
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (max_lt (sub_lt_self c hδ) h0)
    refine ⟨q, ⟨((le_max_right _ _).trans_lt hq1).le, hq2.le.trans hc.2⟩, ?_⟩
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [le_max_left (c - δ) 0]

-- A growth-optimal behavior maximizes the conditional expected log fitness for almost every
-- information (hypotheses of `growthRate_eq_integral`).
private lemma ae_isMaxOn_of_forall_growthRate_le (hS : Measurable S) (hxa : Measurable xa)
    (hxb : Measurable xb) (hpos : ∀ᵐ ω ∂μ, 0 < xa ω ∧ 0 < xb ω)
    (h1 : Integrable (fun ω => Real.log (xa ω)) μ) (h2 : Integrable (fun ω => Real.log (xb ω)) μ)
    {f : 𝒮 → ℝ} (hf : Measurable f) (hf01 : ∀ s, f s ∈ Icc (0 : ℝ) 1)
    (hopt : ∀ g : 𝒮 → ℝ, Measurable g → (∀ s, g s ∈ Icc (0 : ℝ) 1) →
      growthRate μ S xa xb g ≤ growthRate μ S xa xb f) :
    ∀ᵐ s ∂(μ.map S), IsMaxOn
      (logFitnessIntegral (condDistrib (fun ω => (xa ω, xb ω)) S μ s)) (Icc 0 1) (f s) := by
  set κ := condDistrib (fun ω => (xa ω, xb ω)) S μ with hκ
  have hq : ∀ q : ℚ, ∀ᵐ s ∂(μ.map S), (q : ℝ) ∈ Icc (0 : ℝ) 1 →
      logFitnessIntegral (κ s) q ≤ logFitnessIntegral (κ s) (f s) := by
    intro q
    by_cases hq01 : (q : ℝ) ∈ Icc (0 : ℝ) 1
    swap
    · exact Eventually.of_forall fun s h => absurd h hq01
    set g : 𝒮 → ℝ := fun s => if logFitnessIntegral (κ s) (f s) < logFitnessIntegral (κ s) q
      then (q : ℝ) else f s with hg_def
    have hg : Measurable g := Measurable.ite
      (measurableSet_lt (measurable_logFitnessIntegral_condDistrib hf)
        (measurable_logFitnessIntegral_condDistrib (g := fun _ => (q : ℝ)) measurable_const))
      measurable_const hf
    have hg01 : ∀ s, g s ∈ Icc (0 : ℝ) 1 := by
      intro s
      simp only [hg_def]
      split_ifs
      exacts [hq01, hf01 s]
    obtain ⟨hif, hf'⟩ := growthRate_eq_integral hS hxa hxb hpos h1 h2 hf hf01
    obtain ⟨hig, hg'⟩ := growthRate_eq_integral hS hxa hxb hpos h1 h2 hg hg01
    have hle := hopt g hg hg01
    rw [hf', hg'] at hle
    have hnn : 0 ≤ᵐ[μ.map S] fun s =>
        logFitnessIntegral (κ s) (g s) - logFitnessIntegral (κ s) (f s) := by
      refine Eventually.of_forall fun s => ?_
      simp only [hg_def]
      split_ifs with h
      · exact sub_nonneg.2 h.le
      · simp
    have hzero : ∫ s, (logFitnessIntegral (κ s) (g s) - logFitnessIntegral (κ s) (f s))
        ∂(μ.map S) = 0 := by
      rw [integral_sub hig hif]
      have := integral_nonneg_of_ae hnn
      rw [integral_sub hig hif] at this
      linarith
    have hae := (integral_eq_zero_iff_of_nonneg_ae hnn (hig.sub hif)).1 hzero
    filter_upwards [hae] with s hs _
    by_contra hlt
    have hlt' := not_le.1 hlt
    have hgs : g s = q := ite_eq_left hlt'
    simp only [Pi.zero_apply, hgs] at hs
    linarith
  rw [← ae_all_iff] at hq
  filter_upwards [ae_condDistrib_good hS hxa hxb hpos h1 h2, hq] with s hs hqs
  refine isMaxOn_iff.2 fun c hc => ?_
  by_contra hlt
  have hcont := continuousOn_logFitnessIntegral hs.1 hs.2.1 hs.2.2
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.1
    ((hcont c hc).eventually (lt_mem_nhds (not_le.1 hlt)))
  obtain ⟨q, hq01, hqc⟩ := exists_rat_mem_Icc_dist_lt hc hδ
  have h3 := hball ⟨Metric.mem_ball.2 hqc, hq01⟩
  have h4 := hqs q hq01
  simp only [mem_ofPred_eq] at h3
  linarith

-- Some measurable behavior maximizes the conditional expected log fitness for almost every
-- information (hypotheses of `ae_condDistrib_good`).
private lemma exists_measurable_ae_isMaxOn (hS : Measurable S) (hxa : Measurable xa)
    (hxb : Measurable xb) (hpos : ∀ᵐ ω ∂μ, 0 < xa ω ∧ 0 < xb ω)
    (h1 : Integrable (fun ω => Real.log (xa ω)) μ) (h2 : Integrable (fun ω => Real.log (xb ω)) μ) :
    ∃ f : 𝒮 → ℝ, Measurable f ∧ (∀ s, f s ∈ Icc (0 : ℝ) 1) ∧ ∀ᵐ s ∂(μ.map S), IsMaxOn
      (logFitnessIntegral (condDistrib (fun ω => (xa ω, xb ω)) S μ s)) (Icc 0 1) (f s) := by
  set κ := condDistrib (fun ω => (xa ω, xb ω)) S μ with hκ
  set t : ℚ → 𝒮 → ℝ := fun q s => if 0 < (q : ℝ) ∧ (q : ℝ) < 1 ∧
    0 < ∫ y, (y.1 - y.2) / (q * y.1 + (1 - q) * y.2) ∂(κ s) then (q : ℝ) else 0 with ht
  have ht01 : ∀ q s, 0 ≤ t q s ∧ t q s ≤ 1 := by
    intro q s
    simp only [ht]
    split_ifs with h
    · exact ⟨h.1.le, h.2.1.le⟩
    · exact ⟨le_rfl, zero_le_one⟩
  have hbdd : ∀ s, BddAbove (range fun q => t q s) := fun s =>
    ⟨1, by rintro _ ⟨q, rfl⟩; exact (ht01 q s).2⟩
  have htm : ∀ q, Measurable (t q) := by
    intro q
    have hD : Measurable fun s => ∫ y, (y.1 - y.2) / (q * y.1 + (1 - q) * y.2) ∂(κ s) :=
      (StronglyMeasurable.integral_kernel_prod_right' (κ := κ)
        (f := fun p : 𝒮 × (ℝ × ℝ) => (p.2.1 - p.2.2) / (q * p.2.1 + (1 - q) * p.2.2))
        (by fun_prop : Measurable _).stronglyMeasurable).measurable
    exact Measurable.ite (MeasurableSet.const _ |>.inter (MeasurableSet.const _ |>.inter
      (measurableSet_lt measurable_const hD))) measurable_const measurable_const
  refine ⟨fun s => ⨆ q, t q s, Measurable.iSup htm, fun s => ⟨le_ciSup_of_le (hbdd s) 0
    (ht01 0 s).1, ciSup_le fun q => (ht01 q s).2⟩, ?_⟩
  filter_upwards [ae_condDistrib_good hS hxa hxb hpos h1 h2] with s hs
  exact isMaxOn_iSup_rat hs.1 hs.2.1 hs.2.2

-- The growth rate of a constant behavior is the expected log fitness under the law of the
-- offspring numbers (measurable offspring numbers).
omit [MeasurableSpace 𝒮] [IsProbabilityMeasure μ] in
private lemma growthRate_const (hxa : Measurable xa) (hxb : Measurable xb) (c : ℝ) :
    growthRate μ S xa xb (fun _ => c) = logFitnessIntegral (μ.map fun ω => (xa ω, xb ω)) c := by
  unfold growthRate logFitnessIntegral
  rw [integral_map (hxa.prodMk hxb).aemeasurable (by fun_prop : Measurable fun y : ℝ × ℝ =>
    Real.log (c * y.1 + (1 - c) * y.2)).aestronglyMeasurable]

-- The law of the offspring numbers is a probability measure with positive coordinates of
-- integrable logarithms (measurable offspring numbers, positive almost surely, with integrable
-- logarithms).
private lemma map_offspring_good (hxa : Measurable xa) (hxb : Measurable xb)
    (hpos : ∀ᵐ ω ∂μ, 0 < xa ω ∧ 0 < xb ω) (h1 : Integrable (fun ω => Real.log (xa ω)) μ)
    (h2 : Integrable (fun ω => Real.log (xb ω)) μ) :
    IsProbabilityMeasure (μ.map fun ω => (xa ω, xb ω)) ∧
      (∀ᵐ y ∂(μ.map fun ω => (xa ω, xb ω)), 0 < y.1 ∧ 0 < y.2) ∧
      Integrable (fun y : ℝ × ℝ => Real.log y.1) (μ.map fun ω => (xa ω, xb ω)) ∧
      Integrable (fun y : ℝ × ℝ => Real.log y.2) (μ.map fun ω => (xa ω, xb ω)) := by
  have hY : Measurable fun ω => (xa ω, xb ω) := hxa.prodMk hxb
  refine ⟨inferInstance, ?_, ?_, ?_⟩
  · exact (ae_map_iff hY.aemeasurable ((measurableSet_lt measurable_const measurable_fst).inter
      (measurableSet_lt measurable_const measurable_snd))).2 hpos
  · rw [integrable_map_measure (by fun_prop : Measurable fun y : ℝ × ℝ =>
      Real.log y.1).aestronglyMeasurable hY.aemeasurable]
    exact h1
  · rw [integrable_map_measure (by fun_prop : Measurable fun y : ℝ × ℝ =>
      Real.log y.2).aestronglyMeasurable hY.aemeasurable]
    exact h2

end Behavior

/-! ### Growth along a stationary ergodic environment -/

section Growth

-- Along an ergodic map `θ` of a probability space, for a fitness `F` positive almost everywhere
-- with integrable logarithm and `n₀ > 0`: almost everywhere every factor `F (θ^[t] ω)` is
-- positive and `log (n₀ * ∏_{t < N} F (θ^[t] ω)) / N` tends to `∫ log F`.
private lemma ae_tendsto_log_lineage {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {θ : Ω → Ω} (hθ : Ergodic θ μ) {F : Ω → ℝ}
    (hpos : ∀ᵐ ω ∂μ, 0 < F ω) (hint : Integrable (fun ω => Real.log (F ω)) μ) {n₀ : ℝ}
    (hn₀ : 0 < n₀) :
    ∀ᵐ ω ∂μ, (∀ t, 0 < F (θ^[t] ω)) ∧
      Tendsto (fun N : ℕ => Real.log (n₀ * ∏ t ∈ Finset.range N, F (θ^[t] ω)) / N) atTop
        (𝓝 (∫ ω, Real.log (F ω) ∂μ)) := by
  have hall : ∀ᵐ ω ∂μ, ∀ t, 0 < F (θ^[t] ω) :=
    ae_all_iff.2 fun t => (hθ.toMeasurePreserving.iterate t).quasiMeasurePreserving.ae hpos
  filter_upwards [hall,
    MathlibExt.Dynamics.Ergodic.BirkhoffWanted.birkhoff_pointwise_ergodic hθ hint] with ω hω hB
  refine ⟨hω, ?_⟩
  have key : ∀ N : ℕ, Real.log (n₀ * ∏ t ∈ Finset.range N, F (θ^[t] ω)) / N =
      Real.log n₀ / N + birkhoffAverage ℝ θ (fun ω => Real.log (F ω)) N ω := by
    intro N
    rw [Real.log_mul hn₀.ne' (Finset.prod_ne_zero_iff.2 fun t _ => (hω t).ne'),
      Real.log_prod fun t _ => (hω t).ne', add_div]
    congr 1
    simp only [birkhoffAverage, birkhoffSum, smul_eq_mul]
    rw [div_eq_inv_mul]
  simp_rw [key]
  simpa using (tendsto_const_div_atTop_nhds_zero_nat (Real.log n₀)).add hB

-- Along an ergodic map `θ` of a probability space, a measurable fitness `F` vanishing on a set of
-- positive measure vanishes at some time almost everywhere, so `n₀ * ∏_{t < N} F (θ^[t] ω)` is
-- eventually `0`.
private lemma ae_eventually_lineage_eq_zero {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {θ : Ω → Ω} (hθ : Ergodic θ μ) {F : Ω → ℝ} (hF : Measurable F)
    (hzero : μ {ω | F ω = 0} ≠ 0) (n₀ : ℝ) :
    ∀ᵐ ω ∂μ, ∀ᶠ N in atTop, n₀ * ∏ t ∈ Finset.range N, F (θ^[t] ω) = 0 := by
  set Z := {ω | F ω = 0} with hZdef
  have hZ : MeasurableSet Z := hF (measurableSet_singleton 0)
  have hB := MathlibExt.Dynamics.Ergodic.BirkhoffWanted.birkhoff_pointwise_ergodic hθ
    ((integrable_const (1 : ℝ)).indicator hZ)
  have hpos : 0 < ∫ y, Z.indicator (fun _ => (1 : ℝ)) y ∂μ := by
    rw [show (Z.indicator fun _ => (1 : ℝ)) = Z.indicator 1 from rfl, integral_indicator_one hZ,
      measureReal_def]
    exact ENNReal.toReal_pos hzero (measure_ne_top _ _)
  filter_upwards [hB] with ω hω
  obtain ⟨t, ht⟩ : ∃ t, θ^[t] ω ∈ Z := by
    by_contra hnone
    push Not at hnone
    have h0 : ∀ N, birkhoffAverage ℝ θ (Z.indicator fun _ => (1 : ℝ)) N ω = 0 := by
      intro N
      simp only [birkhoffAverage, birkhoffSum]
      rw [Finset.sum_eq_zero fun k _ => Set.indicator_of_notMem (hnone k) _, smul_zero]
    simp only [h0] at hω
    exact hpos.ne (tendsto_nhds_unique tendsto_const_nhds hω)
  filter_upwards [eventually_gt_atTop t] with N hN
  rw [Finset.prod_eq_zero (Finset.mem_range.2 hN) ht, mul_zero]

-- For positive sequences `n i N` (a finite family) whose log growth rates `log (n i N) / N` tend
-- to `a i`, with `a i < a i₀` for every `i ≠ i₀`, the share `n i₀ N / ∑ i, n i N` tends to `1`.
private lemma tendsto_share_of_log_growth {ι : Type*} [Fintype ι] {n : ι → ℕ → ℝ} {a : ι → ℝ}
    {i₀ : ι} (hpos : ∀ i N, 0 < n i N)
    (hlim : ∀ i, Tendsto (fun N : ℕ => Real.log (n i N) / N) atTop (𝓝 (a i)))
    (hlt : ∀ i, i ≠ i₀ → a i < a i₀) :
    Tendsto (fun N => n i₀ N / ∑ i, n i N) atTop (𝓝 1) := by
  classical
  have hratio : ∀ i, Tendsto (fun N => n i N / n i₀ N) atTop (𝓝 (if i = i₀ then 1 else 0)) := by
    intro i
    by_cases hi : i = i₀
    · subst hi
      simp only [ite_true]
      exact tendsto_const_nhds.congr fun N => (div_self (hpos i N).ne').symm
    · rw [ite_eq_right hi]
      have hdiff : Tendsto (fun N : ℕ => (N : ℝ) * (Real.log (n i N) / N - Real.log (n i₀ N) / N))
          atTop atBot :=
        Tendsto.atTop_mul_neg (sub_neg.2 (hlt i hi)) tendsto_natCast_atTop_atTop
          ((hlim i).sub (hlim i₀))
      refine (Real.tendsto_exp_atBot.comp hdiff).congr' ?_
      filter_upwards [eventually_ge_atTop 1] with N hN
      have hN' : (N : ℝ) ≠ 0 := by
        have : (1 : ℝ) ≤ N := by exact_mod_cast hN
        linarith
      have h1 : (N : ℝ) * (Real.log (n i N) / N - Real.log (n i₀ N) / N) =
          Real.log (n i N / n i₀ N) := by
        rw [Real.log_div (hpos i N).ne' (hpos i₀ N).ne']
        field_simp
      simp only [Function.comp_apply]
      rw [h1, Real.exp_log (div_pos (hpos i N) (hpos i₀ N))]
  have hsum : Tendsto (fun N => ∑ i, n i N / n i₀ N) atTop (𝓝 1) := by
    have := tendsto_finsetSum (Finset.univ : Finset ι) fun i _ => hratio i
    simpa [Finset.sum_ite_eq'] using this
  have hinv := hsum.inv₀ one_ne_zero
  rw [inv_one] at hinv
  refine hinv.congr fun N => ?_
  rw [← Finset.sum_div, inv_div]

end Growth

/-! ### The parts of the theorem -/

section Parts

variable {X A 𝒮 : Type*} [MeasurableSpace X] [MeasurableSpace A] [MeasurableSpace 𝒮]
  {μX : Measure X} [IsProbabilityMeasure μX] {T : X → X} {ν : Measure A} [IsProbabilityMeasure ν]
  {S : X → 𝒮} {xa xb : X × A → ℝ}

open MathlibExt.Dynamics.Ergodic.BernoulliShift in
-- The growth rate of a lineage along a stationary ergodic state process with conditionally
-- i.i.d. offspring numbers (positive with integrable logarithms), together with the positivity
-- of all its factors, for a measurable behavior with values in `[0, 1]` and `n₀ > 0`.
private lemma ae_tendsto_log_lineageSize (hT : Ergodic T μX) (hS : Measurable S)
    (hxa : Measurable xa) (hxb : Measurable xb) (hpos : ∀ᵐ p ∂(μX.prod ν), 0 < xa p ∧ 0 < xb p)
    (hla : Integrable (fun p => Real.log (xa p)) (μX.prod ν))
    (hlb : Integrable (fun p => Real.log (xb p)) (μX.prod ν)) {f : 𝒮 → ℝ} (hf : Measurable f)
    (hf01 : ∀ s, f s ∈ Icc (0 : ℝ) 1) {n₀ : ℝ} (hn₀ : 0 < n₀) :
    ∀ᵐ q ∂(μX.prod (Measure.infinitePi fun _ : ℕ => ν)),
      (∀ t, 0 < f (S (T^[t] q.1)) * xa (T^[t] q.1, q.2 t) +
        (1 - f (S (T^[t] q.1))) * xb (T^[t] q.1, q.2 t)) ∧
      Tendsto (fun N : ℕ => Real.log (lineageSize n₀ (fun t => f (S (T^[t] q.1)))
          (fun t => xa (T^[t] q.1, q.2 t)) (fun t => xb (T^[t] q.1, q.2 t)) N) / N) atTop
        (𝓝 (growthRate (μX.prod ν) (fun p => S p.1) xa xb f)) := by
  set P := Measure.infinitePi fun _ : ℕ => ν with hP
  have hθ := ergodic_prodMap_shift hT ν
  set π : X × (ℕ → A) → X × A := fun q => (q.1, q.2 0) with hπdef
  have hπm : Measurable π := measurable_fst.prodMk ((measurable_pi_apply 0).comp measurable_snd)
  have hπ : MeasurePreserving π (μX.prod P) (μX.prod ν) := by
    refine ⟨hπm, ?_⟩
    have h := Measure.map_prod_map μX P measurable_id (measurable_pi_apply 0)
    rw [Measure.map_id, Measure.infinitePi_map_eval] at h
    exact h.symm
  set F₁ : X × A → ℝ := fun p => f (S p.1) * xa p + (1 - f (S p.1)) * xb p with hF₁
  have hF₁m : Measurable F₁ := by fun_prop
  have hF₁pos : ∀ᵐ p ∂(μX.prod ν), 0 < F₁ p := by
    filter_upwards [hpos] with p hp
    exact mix_pos hp.1 hp.2 (hf01 _).1 (hf01 _).2
  have hF₁int : Integrable (fun p => Real.log (F₁ p)) (μX.prod ν) := by
    refine (hla.abs.add hlb.abs).mono' (hF₁m.log).aestronglyMeasurable ?_
    filter_upwards [hpos] with p hp
    rw [Real.norm_eq_abs]
    exact abs_log_mix_le hp.1 hp.2 (hf01 _).1 (hf01 _).2
  have hmain := ae_tendsto_log_lineage hθ (F := F₁ ∘ π) (hπ.quasiMeasurePreserving.ae hF₁pos)
    (hπ.integrable_comp_of_integrable hF₁int) hn₀
  have hint_eq : ∫ q, Real.log ((F₁ ∘ π) q) ∂(μX.prod P) =
      growthRate (μX.prod ν) (fun p => S p.1) xa xb f := by
    have h := integral_map hπm.aemeasurable (hF₁m.log).aestronglyMeasurable (μ := μX.prod P)
    rw [hπ.map_eq] at h
    exact h.symm
  have hiter : ∀ (q : X × (ℕ → A)) (t : ℕ),
      (F₁ ∘ π) ((Prod.map T shift)^[t] q) = f (S (T^[t] q.1)) * xa (T^[t] q.1, q.2 t) +
        (1 - f (S (T^[t] q.1))) * xb (T^[t] q.1, q.2 t) := by
    intro q t
    rw [Prod.map_iterate]
    simp only [Function.comp_apply, hF₁, hπdef, Prod.map_fst, Prod.map_snd, shift_iterate_apply,
      zero_add]
  filter_upwards [hmain] with q hq
  refine ⟨fun t => hiter q t ▸ hq.1 t, ?_⟩
  rw [← hint_eq]
  refine hq.2.congr fun N => ?_
  simp only [lineageSize, hiter]

omit [IsProbabilityMeasure μX] in
-- The law of the information `S ∘ Prod.fst` under `μX ⊗ ν` is `μX.map S` (measurable `S`).
private lemma map_info (hS : Measurable S) :
    (μX.prod ν).map (fun p => S p.1) = μX.map S := by
  rw [show (fun p : X × A => S p.1) = S ∘ Prod.fst from rfl, ← Measure.map_map hS measurable_fst,
    Measure.map_fst_prod, measure_univ, one_smul]

-- The explicit maximizer of the river–plateau example is the Kelly fraction of the diagonal
-- fitness matrix with diagonal `c > 0`, which is the probability `p ∈ [0, 1]`.
private lemma kellyFraction_diag {c p : ℝ} (hc : 0 < c) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    KellyBetHedging.kellyFraction !![c, 0; 0, c] p = p := by
  have hl : KellyBetHedging.kellyLinear !![c, 0; 0, c] p = p := by
    simp only [KellyBetHedging.kellyLinear, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
    field_simp
    ring
  rw [KellyBetHedging.kellyFraction, hl, min_eq_right hp1, max_eq_right hp0]

-- In the river–plateau example with probability `p ∈ [0, 1]` of the state where `a` reproduces
-- and `c > 0` offspring, the explicit log growth rate of a surviving choice `f ≠ p` (`0 < f` if
-- `0 < p`, `f < 1` if `p < 1`) is smaller than that of `p`: the Kelly fraction of the diagonal
-- fitness matrix `c • 1` is `p` (`KellyBetHedging.growthRate_two_le_kellyFraction`).
private lemma probability_matching_lt {c p f : ℝ} (hc : 0 < c) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hf0 : 0 ≤ f) (hf1 : f ≤ 1) (hv0 : 0 < p → 0 < f) (hv1 : p < 1 → f < 1) (hfp : f ≠ p) :
    p * Real.log (f * c) + (1 - p) * Real.log ((1 - f) * c) <
      p * Real.log (p * c) + (1 - p) * Real.log ((1 - p) * c) := by
  set o : Matrix (Fin 2) (Fin 2) ℝ := !![c, 0; 0, c] with ho_def
  have ho : ∀ i j, 0 ≤ o i j := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [ho_def, hc.le]
  have h0 : o 0 1 < o 0 0 := by simp [ho_def, hc]
  have h1 : o 1 0 < o 1 1 := by simp [ho_def, hc]
  obtain ⟨hle, heq⟩ := KellyBetHedging.growthRate_two_le_kellyFraction ho h0 h1 hp0 hp1 hf0 hf1
  rw [kellyFraction_diag hc hp0 hp1] at hle heq
  have hlt := lt_of_le_of_ne hle fun h => hfp (heq h)
  have hmul : ∀ g, o.mulVec ![g, 1 - g] 0 = g * c ∧ o.mulVec ![g, 1 - g] 1 = (1 - g) * c := by
    intro g
    constructor <;> simp [ho_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_comm]
  have hGpos : ∀ g, (0 < p → 0 < g) → (p < 1 → g < 1) →
      0 < KellyBetHedging.growthRate o ![p, 1 - p] ![g, 1 - g] := by
    intro g hg0 hg1
    rw [KellyBetHedging.growthRate_two, (hmul g).1, (hmul g).2]
    apply mul_pos
    · rcases eq_or_lt_of_le hp0 with hp | hp
      · rw [← hp, Real.rpow_zero]
        exact one_pos
      · exact Real.rpow_pos_of_pos (mul_pos (hg0 hp) hc) _
    · rcases eq_or_lt_of_le hp1 with hp | hp
      · rw [hp, sub_self, Real.rpow_zero]
        exact one_pos
      · exact Real.rpow_pos_of_pos (mul_pos (sub_pos.2 (hg1 hp)) hc) _
  have hlog : ∀ g, 0 ≤ g → g ≤ 1 → (0 < p → 0 < g) → (p < 1 → g < 1) →
      Real.log (KellyBetHedging.growthRate o ![p, 1 - p] ![g, 1 - g]) =
        p * Real.log (g * c) + (1 - p) * Real.log ((1 - g) * c) := by
    intro g hg0 hg1 hv0' hv1'
    rw [KellyBetHedging.log_growthRate ho (fun j => by fin_cases j <;> simp [hg0, hg1])
      (hGpos g hv0' hv1')]
    simp [Fin.sum_univ_two, (hmul g).1, (hmul g).2]
  rw [← hlog f hf0 hf1 hv0 hv1, ← hlog p hp0 hp1 id id]
  exact Real.log_lt_log (hGpos f hv0 hv1) hlt

-- The river–plateau example along an ergodic state process (probability measure `μX`, measurable
-- event `E` where action `a` leaves `c > 0` offspring and `b` none, the reverse off `E`): the
-- growth of the surviving choices, the extinction of the others, and probability matching.
private lemma river_plateau (hT : Ergodic T μX) {E : Set X} (hE : MeasurableSet E) {c : ℝ}
    (hc : 0 < c) :
    (∀ f ∈ Icc (0 : ℝ) 1, (0 < μX.real E → 0 < f) → (μX.real E < 1 → f < 1) →
      ∀ n₀ : ℝ, 0 < n₀ → ∀ᵐ x ∂μX,
        (∀ N, 0 < lineageSize n₀ (fun _ => f) (fun t => E.indicator (fun _ => c) (T^[t] x))
            (fun t => Eᶜ.indicator (fun _ => c) (T^[t] x)) N) ∧
        Tendsto (fun N : ℕ => Real.log (lineageSize n₀ (fun _ => f)
            (fun t => E.indicator (fun _ => c) (T^[t] x))
            (fun t => Eᶜ.indicator (fun _ => c) (T^[t] x)) N) / N) atTop
          (𝓝 (μX.real E * Real.log (f * c) + (1 - μX.real E) * Real.log ((1 - f) * c)))) ∧
    (∀ f ∈ Icc (0 : ℝ) 1, (0 < μX.real E ∧ f = 0 ∨ μX.real E < 1 ∧ f = 1) → ∀ n₀ : ℝ,
      ∀ᵐ x ∂μX, ∀ᶠ N in atTop, lineageSize n₀ (fun _ => f)
        (fun t => E.indicator (fun _ => c) (T^[t] x))
        (fun t => Eᶜ.indicator (fun _ => c) (T^[t] x)) N = 0) ∧
    (∀ f ∈ Icc (0 : ℝ) 1, (0 < μX.real E → 0 < f) → (μX.real E < 1 → f < 1) →
      f ≠ μX.real E →
      μX.real E * Real.log (f * c) + (1 - μX.real E) * Real.log ((1 - f) * c) <
        μX.real E * Real.log (μX.real E * c) +
          (1 - μX.real E) * Real.log ((1 - μX.real E) * c)) := by
  set p := μX.real E with hp
  have hp0 : 0 ≤ p := measureReal_nonneg
  have hp1 : p ≤ 1 := measureReal_le_one
  have hcompl : μX.real Eᶜ = 1 - p := probReal_compl_eq_one_sub hE
  set F : ℝ → X → ℝ := fun f x => f * E.indicator (fun _ => c) x +
    (1 - f) * Eᶜ.indicator (fun _ => c) x with hF
  have hFm : ∀ f, Measurable (F f) := fun f =>
    (measurable_const.mul (measurable_const.indicator hE)).add
      (measurable_const.mul (measurable_const.indicator hE.compl))
  have hFE : ∀ f x, x ∈ E → F f x = f * c := by
    intro f x hx
    simp [hF, hx]
  have hFEc : ∀ f x, x ∉ E → F f x = (1 - f) * c := by
    intro f x hx
    simp [hF, hx]
  refine ⟨?_, ?_, fun f hf hv0 hv1 hfp => probability_matching_lt hc hp0 hp1 hf.1 hf.2 hv0 hv1 hfp⟩
  · intro f hf hv0 hv1 n₀ hn₀
    have hE1 : ∀ᵐ x ∂μX, x ∈ E → 0 < f := by
      by_cases hf0 : 0 < f
      · exact Eventually.of_forall fun _ _ => hf0
      · have hpz : p = 0 := le_antisymm (not_lt.1 (mt hv0 hf0)) hp0
        have hz : μX E = 0 := (measureReal_eq_zero_iff).1 hpz
        filter_upwards [measure_eq_zero_iff_ae_notMem.1 hz] with x hx hxE
        exact absurd hxE hx
    have hE2 : ∀ᵐ x ∂μX, x ∉ E → f < 1 := by
      by_cases hf1 : f < 1
      · exact Eventually.of_forall fun _ _ => hf1
      · have hp1' : p = 1 := le_antisymm hp1 (not_lt.1 (mt hv1 hf1))
        have hz : μX Eᶜ = 0 := (measureReal_eq_zero_iff).1 (by rw [hcompl, hp1', sub_self])
        filter_upwards [measure_eq_zero_iff_ae_notMem.1 hz] with x hx hxE
        exact absurd (mem_compl hxE) hx
    have hFpos : ∀ᵐ x ∂μX, 0 < F f x := by
      filter_upwards [hE1, hE2] with x h1 h2
      by_cases hx : x ∈ E
      · rw [hFE f x hx]
        exact mul_pos (h1 hx) hc
      · rw [hFEc f x hx]
        exact mul_pos (sub_pos.2 (h2 hx)) hc
    have hlogF : (fun x => Real.log (F f x)) = fun x =>
        E.indicator (fun _ => Real.log (f * c)) x +
          Eᶜ.indicator (fun _ => Real.log ((1 - f) * c)) x := by
      funext x
      by_cases hx : x ∈ E
      · simp [hFE f x hx, hx]
      · simp [hFEc f x hx, hx]
    have hi1 : Integrable (E.indicator fun _ => Real.log (f * c)) μX :=
      (integrable_const _).indicator hE
    have hi2 : Integrable (Eᶜ.indicator fun _ => Real.log ((1 - f) * c)) μX :=
      (integrable_const _).indicator hE.compl
    have hint : Integrable (fun x => Real.log (F f x)) μX := by
      rw [hlogF]
      exact hi1.add hi2
    have hval : ∫ x, Real.log (F f x) ∂μX =
        p * Real.log (f * c) + (1 - p) * Real.log ((1 - f) * c) := by
      rw [hlogF, integral_add hi1 hi2, integral_indicator_const _ hE,
        integral_indicator_const _ hE.compl, hcompl, smul_eq_mul, smul_eq_mul]
    filter_upwards [ae_tendsto_log_lineage hT hFpos hint hn₀] with x hx
    rw [← hval]
    exact ⟨fun N => mul_pos hn₀ (Finset.prod_pos fun t _ => hx.1 t), hx.2⟩
  · intro f hf hcase n₀
    have hzero : μX {x | F f x = 0} ≠ 0 := by
      rcases hcase with ⟨hp', rfl⟩ | ⟨hp', rfl⟩
      · have hμE : μX E ≠ 0 := fun h => by
          rw [hp, measureReal_def, h, ENNReal.toReal_zero] at hp'
          exact lt_irrefl 0 hp'
        refine fun h => hμE (measure_mono_null (fun x hx => ?_) h)
        simp only [mem_ofPred_eq, hFE 0 x hx, zero_mul]
      · have hμE : μX Eᶜ ≠ 0 := fun h => by
          have h' : μX.real Eᶜ = 0 := by rw [measureReal_def, h, ENNReal.toReal_zero]
          rw [hcompl] at h'
          linarith
        refine fun h => hμE (measure_mono_null (fun x hx => ?_) h)
        simp only [mem_ofPred_eq, hFEc 1 x hx, sub_self, zero_mul]
    filter_upwards [ae_eventually_lineage_eq_zero hT (hFm f) hzero n₀] with x hx
    exact hx

-- Generations with positive offspring numbers whose logarithms are integrable: the maximizers of
-- the time-averaged expected log fitness over `N ≥ 1` generations are the explicit choices for the
-- time-averaged law.
private lemma time_averaged_parts {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ya yb : ℕ → Ω → ℝ} (hya : ∀ t, Measurable (ya t))
    (hyb : ∀ t, Measurable (yb t)) (hpos : ∀ t, ∀ᵐ ω ∂P, 0 < ya t ω ∧ 0 < yb t ω)
    (hLa : ∀ t, Integrable (fun ω => Real.log (ya t ω)) P)
    (hLb : ∀ t, Integrable (fun ω => Real.log (yb t ω)) P) :
    ∀ N : ℕ, 0 < N →
      (∀ g : ℝ × ℝ → ℝ≥0∞, Measurable g →
        ∫⁻ y, g y ∂((N : ℝ≥0∞)⁻¹ • ∑ t ∈ Finset.range N, P.map fun ω => (ya t ω, yb t ω)) =
          (N : ℝ≥0∞)⁻¹ * ∑ t ∈ Finset.range N, ∫⁻ ω, g (ya t ω, yb t ω) ∂P) ∧
      {c ∈ Icc (0 : ℝ) 1 | IsMaxOn (fun c' => (∑ t ∈ Finset.range N,
          ∫ ω, Real.log (c' * ya t ω + (1 - c') * yb t ω) ∂P) / N) (Icc 0 1) c} =
        growthOptimalChoices
          ((N : ℝ≥0∞)⁻¹ • ∑ t ∈ Finset.range N, P.map fun ω => (ya t ω, yb t ω)) ∧
      (growthOptimalChoices
        ((N : ℝ≥0∞)⁻¹ • ∑ t ∈ Finset.range N, P.map fun ω => (ya t ω, yb t ω))).Nonempty := by
  have hY : ∀ t, Measurable fun ω => (ya t ω, yb t ω) := fun t => (hya t).prodMk (hyb t)
  intro N hN
  set νbar := (N : ℝ≥0∞)⁻¹ • ∑ t ∈ Finset.range N, P.map fun ω => (ya t ω, yb t ω) with hνbar
  have hNne : (N : ℝ≥0∞) ≠ 0 := by exact_mod_cast hN.ne'
  have hlint : ∀ g : ℝ × ℝ → ℝ≥0∞, Measurable g →
      ∫⁻ y, g y ∂νbar = (N : ℝ≥0∞)⁻¹ * ∑ t ∈ Finset.range N, ∫⁻ ω, g (ya t ω, yb t ω) ∂P := by
    intro g hg
    rw [hνbar, lintegral_smul_measure, lintegral_finsetSum_measure, smul_eq_mul]
    congr 1
    exact Finset.sum_congr rfl fun t _ => lintegral_map hg (hY t)
  have : IsProbabilityMeasure νbar := by
    constructor
    have h := hlint (fun _ => 1) measurable_const
    simp only [lintegral_const, measure_univ, one_mul, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, mul_one] at h
    rw [h, ENNReal.inv_mul_cancel hNne (ENNReal.natCast_ne_top N)]
  have hνpos : ∀ᵐ y ∂νbar, 0 < y.1 ∧ 0 < y.2 := by
    have hset : MeasurableSet {y : ℝ × ℝ | 0 < y.1 ∧ 0 < y.2} :=
      (measurableSet_lt measurable_const measurable_fst).inter
        (measurableSet_lt measurable_const measurable_snd)
    refine Measure.ae_smul_measure (ae_finsetSum_measure_iff.2 fun t _ => ?_) _
    exact (ae_map_iff (hY t).aemeasurable hset).2 (hpos t)
  have hνint : ∀ g : ℝ × ℝ → ℝ, Measurable g → (∀ t, Integrable (fun ω => g (ya t ω, yb t ω)) P) →
      Integrable g νbar := by
    intro g hg hgi
    refine Integrable.smul_measure (integrable_finsetSum_measure.2 fun t _ => ?_)
      (ENNReal.inv_ne_top.2 hNne)
    exact (integrable_map_measure hg.aestronglyMeasurable (hY t).aemeasurable).2 (hgi t)
  have hν1 : Integrable (fun y : ℝ × ℝ => Real.log y.1) νbar :=
    hνint _ (by fun_prop) fun t => hLa t
  have hν2 : Integrable (fun y : ℝ × ℝ => Real.log y.2) νbar :=
    hνint _ (by fun_prop) fun t => hLb t
  have hE : ∀ c' ∈ Icc (0 : ℝ) 1, (∑ t ∈ Finset.range N,
      ∫ ω, Real.log (c' * ya t ω + (1 - c') * yb t ω) ∂P) / N = logFitnessIntegral νbar c' := by
    intro c' hc'
    have hgi : ∀ t, Integrable (fun y : ℝ × ℝ => Real.log (c' * y.1 + (1 - c') * y.2))
        (P.map fun ω => (ya t ω, yb t ω)) := by
      intro t
      refine (integrable_map_measure (by fun_prop : Measurable fun y : ℝ × ℝ =>
        Real.log (c' * y.1 + (1 - c') * y.2)).aestronglyMeasurable (hY t).aemeasurable).2 ?_
      refine ((hLa t).abs.add
        (hLb t).abs).mono' (by fun_prop : Measurable fun ω =>
          Real.log (c' * ya t ω + (1 - c') * yb t ω)).aestronglyMeasurable ?_
      filter_upwards [hpos t] with ω hω
      rw [Real.norm_eq_abs]
      exact abs_log_mix_le hω.1 hω.2 hc'.1 hc'.2
    rw [logFitnessIntegral, hνbar, integral_smul_measure, integral_finsetSum_measure
      fun t _ => hgi t, smul_eq_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, div_eq_inv_mul]
    congr 1
    exact Finset.sum_congr rfl fun t _ => (integral_map (hY t).aemeasurable
      (by fun_prop : Measurable fun y : ℝ × ℝ =>
        Real.log (c' * y.1 + (1 - c') * y.2)).aestronglyMeasurable).symm
  obtain ⟨hset, hne, -, -⟩ := maximizers_eq_growthOptimalChoices hνpos hν1 hν2
  refine ⟨hlint, ?_, hne⟩
  rw [← hset]
  ext c
  simp only [mem_ofPred_eq]
  refine and_congr_right fun hc => ?_
  simp only [isMaxOn_iff]
  refine forall₂_congr fun c' hc' => ?_
  rw [hE c' hc', hE c hc]

-- Independent generations with positive offspring numbers whose logarithms have second moments
-- bounded by one constant: the log growth of a constant behavior follows its time-averaged expected
-- log fitness, and the constant behavior whose time-averaged expected log fitness is larger by at
-- least `δ > 0` from some generation on takes over.
private lemma nonstationary_parts {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ya yb : ℕ → Ω → ℝ} (hya : ∀ t, Measurable (ya t))
    (hyb : ∀ t, Measurable (yb t)) (hpos : ∀ t, ∀ᵐ ω ∂P, 0 < ya t ω ∧ 0 < yb t ω)
    (hLa : ∀ t, MemLp (fun ω => Real.log (ya t ω)) 2 P)
    (hLb : ∀ t, MemLp (fun ω => Real.log (yb t ω)) 2 P) :
    iIndepFun (fun t ω => (ya t ω, yb t ω)) P → ∀ C : ℝ,
      (∀ t, ∫ ω, Real.log (ya t ω) ^ 2 ∂P ≤ C ∧ ∫ ω, Real.log (yb t ω) ^ 2 ∂P ≤ C) →
      (∀ c ∈ Icc (0 : ℝ) 1, ∀ n₀ : ℝ, 0 < n₀ → ∀ᵐ ω ∂P,
        (∀ N, 0 < lineageSize n₀ (fun _ => c) (fun t => ya t ω) (fun t => yb t ω) N) ∧
        Tendsto (fun N : ℕ => Real.log (lineageSize n₀ (fun _ => c) (fun t => ya t ω)
            (fun t => yb t ω) N) / N -
          (∑ t ∈ Finset.range N, ∫ ω', Real.log (c * ya t ω' + (1 - c) * yb t ω') ∂P) / N)
          atTop (𝓝 0)) ∧
      (∀ c ∈ Icc (0 : ℝ) 1, ∀ c' ∈ Icc (0 : ℝ) 1, ∀ n₀ n₀' : ℝ, 0 < n₀ → 0 < n₀' →
        (∃ δ > 0, ∀ᶠ N in atTop,
          (∑ t ∈ Finset.range N, ∫ ω, Real.log (c' * ya t ω + (1 - c') * yb t ω) ∂P) / N +
              δ ≤
            (∑ t ∈ Finset.range N, ∫ ω, Real.log (c * ya t ω + (1 - c) * yb t ω) ∂P) / N) →
        ∀ᵐ ω ∂P, Tendsto (fun N : ℕ =>
          lineageSize n₀' (fun _ => c') (fun t => ya t ω) (fun t => yb t ω) N /
            lineageSize n₀ (fun _ => c) (fun t => ya t ω) (fun t => yb t ω) N) atTop
            (𝓝 0)) := by
  have hallpos : ∀ᵐ ω ∂P, ∀ t, 0 < ya t ω ∧ 0 < yb t ω := ae_all_iff.2 hpos
  intro hind C hC
  -- the log growth of a constant behavior follows its time-averaged expected log fitness
  have hgrowth : ∀ c ∈ Icc (0 : ℝ) 1, ∀ n₀ : ℝ, 0 < n₀ → ∀ᵐ ω ∂P,
      (∀ N, 0 < lineageSize n₀ (fun _ => c) (fun t => ya t ω) (fun t => yb t ω) N) ∧
      Tendsto (fun N : ℕ => Real.log (lineageSize n₀ (fun _ => c) (fun t => ya t ω)
          (fun t => yb t ω) N) / N -
        (∑ t ∈ Finset.range N, ∫ ω', Real.log (c * ya t ω' + (1 - c) * yb t ω') ∂P) / N)
        atTop (𝓝 0) := by
    intro c hc n₀ hn₀
    set Yc : ℕ → Ω → ℝ := fun t ω => Real.log (c * ya t ω + (1 - c) * yb t ω) with hYc
    have hYm : ∀ t, Measurable (Yc t) := fun t => by fun_prop
    have hbnd : ∀ t, ∀ᵐ ω ∂P, |Yc t ω| ≤ |Real.log (ya t ω)| + |Real.log (yb t ω)| :=
      fun t => (hpos t).mono fun ω hω => abs_log_mix_le hω.1 hω.2 hc.1 hc.2
    have hL2 : ∀ t, MemLp (Yc t) 2 P := fun t =>
      ((hLa t).norm.add (hLb t).norm).mono (hYm t).aestronglyMeasurable
        ((hbnd t).mono fun ω hω => by
          simp only [Real.norm_eq_abs, Pi.add_apply]
          exact hω.trans (le_abs_self _))
    have hgm : Measurable fun p : ℝ × ℝ => Real.log (c * p.1 + (1 - c) * p.2) := by fun_prop
    have hindY : Pairwise fun s t => IndepFun (Yc s) (Yc t) P := fun s t hst =>
      (hind.indepFun hst).comp hgm hgm
    have hsq : ∀ t, ∫ ω, Yc t ω ^ 2 ∂P ≤ 4 * C := by
      intro t
      have hle : ∫ ω, Yc t ω ^ 2 ∂P ≤
          ∫ ω, (2 * Real.log (ya t ω) ^ 2 + 2 * Real.log (yb t ω) ^ 2) ∂P := by
        refine integral_mono_ae (hL2 t).integrable_sq
          (((hLa t).integrable_sq.const_mul 2).add ((hLb t).integrable_sq.const_mul 2)) ?_
        filter_upwards [hbnd t] with ω hω
        have h1 : Yc t ω ^ 2 ≤ (|Real.log (ya t ω)| + |Real.log (yb t ω)|) ^ 2 := by
          rw [← sq_abs (Yc t ω)]
          exact pow_le_pow_left₀ (abs_nonneg _) hω 2
        nlinarith [sq_abs (Real.log (ya t ω)), sq_abs (Real.log (yb t ω)),
          sq_nonneg (|Real.log (ya t ω)| - |Real.log (yb t ω)|)]
      rw [integral_add ((hLa t).integrable_sq.const_mul 2) ((hLb t).integrable_sq.const_mul 2),
        integral_const_mul, integral_const_mul] at hle
      linarith [(hC t).1, (hC t).2]
    filter_upwards [ae_tendsto_sum_div_sub_sum_integral_div hL2 hindY hsq, hallpos]
      with ω hω hωpos
    have hfac : ∀ t, 0 < c * ya t ω + (1 - c) * yb t ω := fun t =>
      mix_pos (hωpos t).1 (hωpos t).2 hc.1 hc.2
    have hlin : ∀ N, 0 < lineageSize n₀ (fun _ => c) (fun t => ya t ω) (fun t => yb t ω) N :=
      fun N => mul_pos hn₀ (Finset.prod_pos fun t _ => hfac t)
    refine ⟨hlin, ?_⟩
    have key : ∀ N : ℕ, Real.log (lineageSize n₀ (fun _ => c) (fun t => ya t ω)
        (fun t => yb t ω) N) / N - (∑ t ∈ Finset.range N,
          ∫ ω', Real.log (c * ya t ω' + (1 - c) * yb t ω') ∂P) / N =
        Real.log n₀ / N + ((∑ t ∈ Finset.range N, Yc t ω) / N -
          (∑ t ∈ Finset.range N, ∫ ω', Yc t ω' ∂P) / N) := by
      intro N
      rw [lineageSize, Real.log_mul hn₀.ne' (Finset.prod_ne_zero_iff.2 fun t _ => (hfac t).ne'),
        Real.log_prod fun t _ => (hfac t).ne', add_div]
      ring
    simp_rw [key]
    simpa using (tendsto_const_div_atTop_nhds_zero_nat (Real.log n₀)).add hω
  refine ⟨hgrowth, ?_⟩
  intro c hc c' hc' n₀ n₀' hn₀ hn₀' ⟨δ, hδ, hgap⟩
  filter_upwards [hgrowth c hc n₀ hn₀, hgrowth c' hc' n₀' hn₀'] with ω h1 h2
  set n := fun N => lineageSize n₀ (fun _ => c) (fun t => ya t ω) (fun t => yb t ω) N
  set n' := fun N => lineageSize n₀' (fun _ => c') (fun t => ya t ω) (fun t => yb t ω) N
  have hlim : Tendsto (fun N : ℕ => (N : ℝ) * ((Real.log (n' N) / N -
      (∑ t ∈ Finset.range N, ∫ ω, Real.log (c' * ya t ω + (1 - c') * yb t ω) ∂P) / N) -
      (Real.log (n N) / N -
        (∑ t ∈ Finset.range N, ∫ ω, Real.log (c * ya t ω + (1 - c) * yb t ω) ∂P) / N) - δ))
      atTop atBot := by
    refine Tendsto.atTop_mul_neg (neg_lt_zero.2 hδ) tendsto_natCast_atTop_atTop ?_
    simpa using (h2.2.sub h1.2).sub_const δ
  have hexp := Real.tendsto_exp_atBot.comp hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp
    (Eventually.of_forall fun N => (div_pos (h2.1 N) (h1.1 N)).le) ?_
  filter_upwards [hgap, eventually_ge_atTop 1] with N hN hN1
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN1
  rw [Function.comp_apply, ← Real.exp_log (div_pos (h2.1 N) (h1.1 N))]
  refine Real.exp_le_exp.2 ?_
  rw [Real.log_div (h2.1 N).ne' (h1.1 N).ne']
  have h3 : Real.log (n' N) - Real.log (n N) = (N : ℝ) * (Real.log (n' N) / N -
      Real.log (n N) / N) := by
    field_simp
  rw [h3]
  refine mul_le_mul_of_nonneg_left ?_ hN'.le
  linarith

end Parts

-- The three cases of `growthOptimalChoices`, each under its own condition, for a measure on the
-- pairs of offspring numbers whose two ratio conditions never hold together.
private lemma growthOptimalChoices_cases {κ : Measure (ℝ × ℝ)}
    (hexcl : ¬ (∫⁻ y, ENNReal.ofReal (y.2 / y.1) ∂κ < 1 ∧
      ∫⁻ y, ENNReal.ofReal (y.1 / y.2) ∂κ < 1)) :
    (∫⁻ y, ENNReal.ofReal (y.2 / y.1) ∂κ < 1 → growthOptimalChoices κ = {1}) ∧
    (1 ≤ ∫⁻ y, ENNReal.ofReal (y.1 / y.2) ∂κ → 1 ≤ ∫⁻ y, ENNReal.ofReal (y.2 / y.1) ∂κ →
      growthOptimalChoices κ = {c ∈ Icc (0 : ℝ) 1 |
        Integrable (fun y : ℝ × ℝ => (y.1 - y.2) / (c * y.1 + (1 - c) * y.2)) κ ∧
          ∫ y, (y.1 - y.2) / (c * y.1 + (1 - c) * y.2) ∂κ = 0}) ∧
    (∫⁻ y, ENNReal.ofReal (y.1 / y.2) ∂κ < 1 → growthOptimalChoices κ = {0}) := by
  refine ⟨fun hA => by rw [growthOptimalChoices, ite_eq_left hA], fun hB hA => ?_, fun hB => ?_⟩
  · rw [growthOptimalChoices, ite_eq_right (not_lt.2 hA), ite_eq_right (not_lt.2 hB)]
  · rw [growthOptimalChoices, ite_eq_right fun hA => hexcl ⟨hA, hB⟩, ite_eq_left hB]

/-! ### The theorem -/

/-- **Lo–Zhang selection of growth-optimal behavior in the binary choice model.** Let `T` be an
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

Source: A. W. Lo and R. Zhang, "The evolutionary origin of Bayesian heuristics and finite memory",
iScience 24(8) (2021), 102853: the growth rate and the selection of the behavior with the largest
growth rate, equation (1) and the paragraph after it, and STAR Methods, Assumptions 1–4 and
equations (10)–(13); the conditional maximization and the explicit choices, equations (2) and (3)
and STAR Methods, the text before Proposition 2, Proposition 2 and equations (17)–(20); the
reduction with no information, STAR Methods, Proposition 1 and equations (14)–(16), which the
source introduces as "the following result (Brennan and Lo, 2011)": T. J. Brennan and A. W. Lo,
"The origin of behavior", Quarterly Journal of Finance 1(1) (2011), 55–108; probability
matching, the river–plateau example after Proposition 1. Not stated in the cited source: the
restriction to almost every `s` of the necessary condition (the source states the conditional
maximization for every value of the information), and the extinction of the choices `0` and `1` in
the river–plateau example, here the precise form of their growth rate `-∞`. The equivalence of
growth optimality with conditional maximization for almost every `s`, the existence of a
growth-optimal behavior, the properties of the explicit choices and the case of generations that are
not identically distributed are `isGrowthOptimal_iff_ae_isMaxOn`, `exists_growth_optimal_behavior`,
`ae_growthOptimalChoices_properties`, `time_averaged_maximizers` and
`independent_generations_log_growth`. -/
theorem lo_zhang_growth_optimal_behavior
    {X A 𝒮 : Type*} [MeasurableSpace X] [MeasurableSpace A] [MeasurableSpace 𝒮]
    {μX : Measure X} [IsProbabilityMeasure μX] {T : X → X} (hT : Ergodic T μX)
    (ν : Measure A) [IsProbabilityMeasure ν] {S : X → 𝒮} (hS : Measurable S)
    {xa xb : X × A → ℝ} (hxa : Measurable xa) (hxb : Measurable xb)
    (hpos : ∀ᵐ p ∂(μX.prod ν), 0 < xa p ∧ 0 < xb p)
    (hla : Integrable (fun p => Real.log (xa p)) (μX.prod ν))
    (hlb : Integrable (fun p => Real.log (xb p)) (μX.prod ν)) :
    (∀ f : 𝒮 → ℝ, Measurable f → (∀ s, f s ∈ Icc (0 : ℝ) 1) → ∀ n₀ : ℝ, 0 < n₀ →
      ∀ᵐ q ∂(μX.prod (Measure.infinitePi fun _ : ℕ => ν)),
        (∀ N, 0 < lineageSize n₀ (fun t => f (S (T^[t] q.1)))
            (fun t => xa (T^[t] q.1, q.2 t)) (fun t => xb (T^[t] q.1, q.2 t)) N) ∧
        Tendsto (fun N : ℕ => Real.log (lineageSize n₀ (fun t => f (S (T^[t] q.1)))
            (fun t => xa (T^[t] q.1, q.2 t)) (fun t => xb (T^[t] q.1, q.2 t)) N) / N) atTop
          (𝓝 (growthRate (μX.prod ν) (fun p => S p.1) xa xb f))) ∧
    (∀ (ι : Type*) [Fintype ι] (F : ι → 𝒮 → ℝ) (n₀ : ι → ℝ) (i₀ : ι),
      (∀ i, Measurable (F i)) → (∀ i s, F i s ∈ Icc (0 : ℝ) 1) → (∀ i, 0 < n₀ i) →
      (∀ i, i ≠ i₀ → growthRate (μX.prod ν) (fun p => S p.1) xa xb (F i) <
        growthRate (μX.prod ν) (fun p => S p.1) xa xb (F i₀)) →
      ∀ᵐ q ∂(μX.prod (Measure.infinitePi fun _ : ℕ => ν)),
        Tendsto (fun N : ℕ => lineageSize (n₀ i₀) (fun t => F i₀ (S (T^[t] q.1)))
            (fun t => xa (T^[t] q.1, q.2 t)) (fun t => xb (T^[t] q.1, q.2 t)) N /
          ∑ i, lineageSize (n₀ i) (fun t => F i (S (T^[t] q.1)))
            (fun t => xa (T^[t] q.1, q.2 t)) (fun t => xb (T^[t] q.1, q.2 t)) N) atTop
          (𝓝 1)) ∧
    (∀ f : 𝒮 → ℝ, Measurable f → (∀ s, f s ∈ Icc (0 : ℝ) 1) →
      (∀ s, IsMaxOn (logFitnessIntegral
          (condDistrib (fun p => (xa p, xb p)) (fun p => S p.1) (μX.prod ν) s)) (Icc 0 1) (f s)) →
      ∀ g : 𝒮 → ℝ, Measurable g → (∀ s, g s ∈ Icc (0 : ℝ) 1) →
        growthRate (μX.prod ν) (fun p => S p.1) xa xb g ≤
          growthRate (μX.prod ν) (fun p => S p.1) xa xb f) ∧
    (∀ f : 𝒮 → ℝ, Measurable f → (∀ s, f s ∈ Icc (0 : ℝ) 1) →
      (∀ g : 𝒮 → ℝ, Measurable g → (∀ s, g s ∈ Icc (0 : ℝ) 1) →
          growthRate (μX.prod ν) (fun p => S p.1) xa xb g ≤
            growthRate (μX.prod ν) (fun p => S p.1) xa xb f) →
        ∀ᵐ s ∂(μX.map S), IsMaxOn (logFitnessIntegral
          (condDistrib (fun p => (xa p, xb p)) (fun p => S p.1) (μX.prod ν) s)) (Icc 0 1)
          (f s)) ∧
    (∀ᵐ s ∂(μX.map S),
      (∫⁻ y, ENNReal.ofReal (y.2 / y.1)
          ∂(condDistrib (fun p => (xa p, xb p)) (fun p => S p.1) (μX.prod ν) s) < 1 →
        {c ∈ Icc (0 : ℝ) 1 | IsMaxOn (logFitnessIntegral (condDistrib (fun p => (xa p, xb p))
          (fun p => S p.1) (μX.prod ν) s)) (Icc 0 1) c} = {1}) ∧
      (1 ≤ ∫⁻ y, ENNReal.ofReal (y.1 / y.2)
          ∂(condDistrib (fun p => (xa p, xb p)) (fun p => S p.1) (μX.prod ν) s) →
        1 ≤ ∫⁻ y, ENNReal.ofReal (y.2 / y.1)
          ∂(condDistrib (fun p => (xa p, xb p)) (fun p => S p.1) (μX.prod ν) s) →
        {c ∈ Icc (0 : ℝ) 1 | IsMaxOn (logFitnessIntegral (condDistrib (fun p => (xa p, xb p))
          (fun p => S p.1) (μX.prod ν) s)) (Icc 0 1) c} =
          {c ∈ Icc (0 : ℝ) 1 |
            Integrable (fun y : ℝ × ℝ => (y.1 - y.2) / (c * y.1 + (1 - c) * y.2))
              (condDistrib (fun p => (xa p, xb p)) (fun p => S p.1) (μX.prod ν) s) ∧
            ∫ y, (y.1 - y.2) / (c * y.1 + (1 - c) * y.2)
              ∂(condDistrib (fun p => (xa p, xb p)) (fun p => S p.1) (μX.prod ν) s) = 0}) ∧
      (∫⁻ y, ENNReal.ofReal (y.1 / y.2)
          ∂(condDistrib (fun p => (xa p, xb p)) (fun p => S p.1) (μX.prod ν) s) < 1 →
        {c ∈ Icc (0 : ℝ) 1 | IsMaxOn (logFitnessIntegral (condDistrib (fun p => (xa p, xb p))
          (fun p => S p.1) (μX.prod ν) s)) (Icc 0 1) c} = {0})) ∧
    (∀ s₀ : 𝒮, (∀ x, S x = s₀) → ∀ f : 𝒮 → ℝ, Measurable f → (∀ s, f s ∈ Icc (0 : ℝ) 1) →
      ((∀ g : 𝒮 → ℝ, Measurable g → (∀ s, g s ∈ Icc (0 : ℝ) 1) →
          growthRate (μX.prod ν) (fun p => S p.1) xa xb g ≤
            growthRate (μX.prod ν) (fun p => S p.1) xa xb f) ↔
        f s₀ ∈ growthOptimalChoices ((μX.prod ν).map fun p => (xa p, xb p)))) ∧
    (∀ E : Set X, MeasurableSet E → ∀ c : ℝ, 0 < c →
      (∀ f ∈ Icc (0 : ℝ) 1, (0 < μX.real E → 0 < f) → (μX.real E < 1 → f < 1) →
        ∀ n₀ : ℝ, 0 < n₀ → ∀ᵐ x ∂μX,
          (∀ N, 0 < lineageSize n₀ (fun _ => f) (fun t => E.indicator (fun _ => c) (T^[t] x))
              (fun t => Eᶜ.indicator (fun _ => c) (T^[t] x)) N) ∧
          Tendsto (fun N : ℕ => Real.log (lineageSize n₀ (fun _ => f)
              (fun t => E.indicator (fun _ => c) (T^[t] x))
              (fun t => Eᶜ.indicator (fun _ => c) (T^[t] x)) N) / N) atTop
            (𝓝 (μX.real E * Real.log (f * c) + (1 - μX.real E) * Real.log ((1 - f) * c)))) ∧
      (∀ f ∈ Icc (0 : ℝ) 1, (0 < μX.real E ∧ f = 0 ∨ μX.real E < 1 ∧ f = 1) → ∀ n₀ : ℝ,
        ∀ᵐ x ∂μX, ∀ᶠ N in atTop, lineageSize n₀ (fun _ => f)
          (fun t => E.indicator (fun _ => c) (T^[t] x))
          (fun t => Eᶜ.indicator (fun _ => c) (T^[t] x)) N = 0) ∧
      (∀ f ∈ Icc (0 : ℝ) 1, (0 < μX.real E → 0 < f) → (μX.real E < 1 → f < 1) →
        f ≠ μX.real E →
        μX.real E * Real.log (f * c) + (1 - μX.real E) * Real.log ((1 - f) * c) <
          μX.real E * Real.log (μX.real E * c) +
            (1 - μX.real E) * Real.log ((1 - μX.real E) * c))) := by
  have hS1 : Measurable fun p : X × A => S p.1 := hS.comp measurable_fst
  have hmapS := map_info (μX := μX) (ν := ν) hS
  refine ⟨fun f hf hf01 n₀ hn₀ =>
      (ae_tendsto_log_lineageSize hT hS hxa hxb hpos hla hlb hf hf01 hn₀).mono fun q hq =>
        ⟨fun N => mul_pos hn₀ (Finset.prod_pos fun t _ => hq.1 t), hq.2⟩,
    ?_, ?_, ?_, ?_, ?_, fun E hE c hc => river_plateau hT hE hc⟩
  · -- the type with the largest growth rate takes over
    intro ι _ F n₀ i₀ hF hF01 hn₀ hlt
    have hall : ∀ᵐ q ∂(μX.prod (Measure.infinitePi fun _ : ℕ => ν)), ∀ i,
        (∀ t, 0 < F i (S (T^[t] q.1)) * xa (T^[t] q.1, q.2 t) +
          (1 - F i (S (T^[t] q.1))) * xb (T^[t] q.1, q.2 t)) ∧
        Tendsto (fun N : ℕ => Real.log (lineageSize (n₀ i) (fun t => F i (S (T^[t] q.1)))
            (fun t => xa (T^[t] q.1, q.2 t)) (fun t => xb (T^[t] q.1, q.2 t)) N) / N) atTop
          (𝓝 (growthRate (μX.prod ν) (fun p => S p.1) xa xb (F i))) :=
      ae_all_iff.2 fun i =>
        ae_tendsto_log_lineageSize hT hS hxa hxb hpos hla hlb (hF i) (hF01 i) (hn₀ i)
    filter_upwards [hall] with q hq
    exact tendsto_share_of_log_growth (fun i N => mul_pos (hn₀ i)
      (Finset.prod_pos fun t _ => (hq i).1 t)) (fun i => (hq i).2) hlt
  · -- a conditional maximizer for every information is growth-optimal
    intro f hf hf01 hmax g hg hg01
    exact growthRate_le_of_ae_isMaxOn hS1 hxa hxb hpos hla hlb hf hf01 hg hg01
      (Eventually.of_forall hmax)
  · -- a growth-optimal behavior is a conditional maximizer for almost every information
    intro f hf hf01 hopt
    rw [← hmapS]
    exact ae_isMaxOn_of_forall_growthRate_le hS1 hxa hxb hpos hla hlb hf hf01 hopt
  · -- the explicit choices
    rw [← hmapS]
    filter_upwards [ae_condDistrib_good hS1 hxa hxb hpos hla hlb] with s hs
    obtain ⟨hset, -, -, hexcl⟩ := maximizers_eq_growthOptimalChoices hs.1 hs.2.1 hs.2.2
    obtain ⟨h1, h2, h3⟩ := growthOptimalChoices_cases hexcl
    rw [hset]
    exact ⟨h1, h2, h3⟩
  · -- no information: the constant growth-optimal behavior
    obtain ⟨hprob, hpos₀, h1₀, h2₀⟩ := map_offspring_good hxa hxb hpos hla hlb
    have hset := (maximizers_eq_growthOptimalChoices hpos₀ h1₀ h2₀).1
    have hconst : ∀ c, growthRate (μX.prod ν) (fun p => S p.1) xa xb (fun _ => c) =
        logFitnessIntegral ((μX.prod ν).map fun p => (xa p, xb p)) c :=
      growthRate_const hxa hxb
    intro s₀ hs₀ f hf hf01
    have hred : ∀ g : 𝒮 → ℝ, growthRate (μX.prod ν) (fun p => S p.1) xa xb g =
        logFitnessIntegral ((μX.prod ν).map fun p => (xa p, xb p)) (g s₀) := by
      intro g
      rw [← hconst]
      simp only [growthRate, hs₀]
    rw [← hset]
    simp_rw [hred]
    constructor
    · intro hopt
      exact ⟨hf01 s₀, isMaxOn_iff.2 fun c hc => hopt (fun _ => c) measurable_const fun _ => hc⟩
    · rintro ⟨-, hmax⟩ g _ hg01
      exact isMaxOn_iff.1 hmax (g s₀) (hg01 s₀)

/-! ### Derived and source-attributed companions -/

section Companions

variable {Ω 𝒮 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒮] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {S : Ω → 𝒮} {xa xb : Ω → ℝ}

/-- **Growth optimality is conditional maximization for almost every information.** Let `μ` be a
probability measure on `Ω`, `S : Ω → 𝒮` the observed information, measurable, and
`xa, xb : Ω → ℝ` the offspring numbers of the actions `a` and `b`, measurable, positive almost
everywhere and with integrable logarithms. A measurable `f : 𝒮 → ℝ` with values in `[0, 1]`
satisfies `α(g) ≤ α(f)` for every such `g` (`growthRate` under `μ`) if and only if, for
`μ.map S`-almost every `s`, `f s` maximizes over `[0, 1]` the conditional expected log fitness
`logFitnessIntegral (κ s)`, where `κ s` is the conditional law `condDistrib` of `(xa, xb)` given
`S = s`.

Derived here, not the source's: A. W. Lo and R. Zhang, "The evolutionary origin of Bayesian
heuristics and finite memory", iScience 24(8) (2021), 102853, STAR Methods, the text before
Proposition 2 and Proposition 2, state the conditional maximization for every value of the
information; changing a behavior on a set of information values of probability `0` leaves its growth
rate unchanged, and the equivalence holds with almost every value. -/
theorem isGrowthOptimal_iff_ae_isMaxOn (hS : Measurable S) (hxa : Measurable xa)
    (hxb : Measurable xb) (hpos : ∀ᵐ ω ∂μ, 0 < xa ω ∧ 0 < xb ω)
    (h1 : Integrable (fun ω => Real.log (xa ω)) μ) (h2 : Integrable (fun ω => Real.log (xb ω)) μ)
    {f : 𝒮 → ℝ} (hf : Measurable f) (hf01 : ∀ s, f s ∈ Icc (0 : ℝ) 1) :
    (∀ g : 𝒮 → ℝ, Measurable g → (∀ s, g s ∈ Icc (0 : ℝ) 1) →
        growthRate μ S xa xb g ≤ growthRate μ S xa xb f) ↔
      ∀ᵐ s ∂(μ.map S), IsMaxOn
        (logFitnessIntegral (condDistrib (fun ω => (xa ω, xb ω)) S μ s)) (Icc 0 1) (f s) :=
  ⟨ae_isMaxOn_of_forall_growthRate_le hS hxa hxb hpos h1 h2 hf hf01,
    fun hmax _ hg hg01 => growthRate_le_of_ae_isMaxOn hS hxa hxb hpos h1 h2 hf hf01 hg hg01 hmax⟩

/-- **A growth-optimal behavior exists.** Let `μ` be a probability measure on `Ω`, `S : Ω → 𝒮` the
observed information, measurable, and `xa, xb : Ω → ℝ` the offspring numbers of the actions `a`
and `b`, measurable, positive almost everywhere and with integrable logarithms. Some measurable
`f : 𝒮 → ℝ` with values in `[0, 1]` satisfies `α(g) ≤ α(f)` for every such `g` (`growthRate`
under `μ`).

Derived here, not the source's: A. W. Lo and R. Zhang, "The evolutionary origin of Bayesian
heuristics and finite memory", iScience 24(8) (2021), 102853, STAR Methods, Proposition 2, describe
the growth-optimal behavior without proving that a measurable one exists; here it is the supremum
of the rationals `c ∈ (0, 1)` at which the conditional expectation of
`(x_a - x_b) / (c x_a + (1 - c) x_b)` is positive, or `0` if there is none. -/
theorem exists_growth_optimal_behavior (hS : Measurable S) (hxa : Measurable xa)
    (hxb : Measurable xb) (hpos : ∀ᵐ ω ∂μ, 0 < xa ω ∧ 0 < xb ω)
    (h1 : Integrable (fun ω => Real.log (xa ω)) μ) (h2 : Integrable (fun ω => Real.log (xb ω)) μ) :
    ∃ f : 𝒮 → ℝ, Measurable f ∧ (∀ s, f s ∈ Icc (0 : ℝ) 1) ∧
      ∀ g : 𝒮 → ℝ, Measurable g → (∀ s, g s ∈ Icc (0 : ℝ) 1) →
        growthRate μ S xa xb g ≤ growthRate μ S xa xb f := by
  obtain ⟨f, hf, hf01, hmax⟩ := exists_measurable_ae_isMaxOn hS hxa hxb hpos h1 h2
  exact ⟨f, hf, hf01, fun g hg hg01 =>
    growthRate_le_of_ae_isMaxOn hS hxa hxb hpos h1 h2 hf hf01 hg hg01 hmax⟩

/-- **Properties of the explicit growth-optimal choices.** Let `μ` be a probability measure on `Ω`,
`S : Ω → 𝒮` the observed information, measurable, and `xa, xb : Ω → ℝ` the offspring numbers of the
actions `a` and `b`, measurable, positive almost everywhere and with integrable logarithms, and let
`κ s` be the conditional law `condDistrib` of `(xa, xb)` given `S = s`. For `μ.map S`-almost
every `s`, the maximizers over `[0, 1]` of `logFitnessIntegral (κ s)` form the set
`growthOptimalChoices (κ s)`; this set is nonempty; it has at most one point when
`κ s {y | y.1 ≠ y.2} ≠ 0`; and the conditions of its cases `{1}` and `{0}`, `E[x_b / x_a | s] < 1`
and `E[x_a / x_b | s] < 1` (lower integrals against `κ s`), never hold together.

Source of the first clause: A. W. Lo and R. Zhang, "The evolutionary origin of Bayesian
heuristics and finite memory", iScience 24(8) (2021), 102853, equations (2) and (3) and STAR
Methods, Proposition 2 and equations (18)–(20), with a "solution to" equation (20) in the middle
case; here the middle case is the set of the roots. Derived here, not the source's: the other
three clauses. The source does not state that a solution of equation (20) exists, when it is
unique, or that the other two cases exclude each other. -/
theorem ae_growthOptimalChoices_properties (hS : Measurable S) (hxa : Measurable xa)
    (hxb : Measurable xb) (hpos : ∀ᵐ ω ∂μ, 0 < xa ω ∧ 0 < xb ω)
    (h1 : Integrable (fun ω => Real.log (xa ω)) μ) (h2 : Integrable (fun ω => Real.log (xb ω)) μ) :
    ∀ᵐ s ∂(μ.map S),
      {c ∈ Icc (0 : ℝ) 1 | IsMaxOn (logFitnessIntegral
          (condDistrib (fun ω => (xa ω, xb ω)) S μ s)) (Icc 0 1) c} =
        growthOptimalChoices (condDistrib (fun ω => (xa ω, xb ω)) S μ s) ∧
      (growthOptimalChoices (condDistrib (fun ω => (xa ω, xb ω)) S μ s)).Nonempty ∧
      (condDistrib (fun ω => (xa ω, xb ω)) S μ s {y | y.1 ≠ y.2} ≠ 0 →
        (growthOptimalChoices (condDistrib (fun ω => (xa ω, xb ω)) S μ s)).Subsingleton) ∧
      ¬ (∫⁻ y, ENNReal.ofReal (y.2 / y.1) ∂(condDistrib (fun ω => (xa ω, xb ω)) S μ s) < 1 ∧
          ∫⁻ y, ENNReal.ofReal (y.1 / y.2) ∂(condDistrib (fun ω => (xa ω, xb ω)) S μ s) < 1) := by
  filter_upwards [ae_condDistrib_good hS hxa hxb hpos h1 h2] with s hs
  exact maximizers_eq_growthOptimalChoices hs.1 hs.2.1 hs.2.2

omit [MeasurableSpace 𝒮] in
/-- **Growth-optimal constant behaviors.** Let `μ` be a probability measure on `Ω`, `S : Ω → 𝒮` the
observed information and `xa, xb : Ω → ℝ` the offspring numbers of the actions `a` and `b`,
measurable, positive almost everywhere and with integrable logarithms. The constants `c ∈ [0, 1]`
maximizing over `[0, 1]` the growth rate `α(c)` of the constant behavior `c` (`growthRate` under
`μ`) form the set `growthOptimalChoices` of the law of `(xa, xb)` under `μ`: `{1}` if
`E[x_b / x_a] < 1`, otherwise `{0}` if `E[x_a / x_b] < 1`, and otherwise the roots `c ∈ [0, 1]` of
`E[(x_a - x_b) / (c x_a + (1 - c) x_b)] = 0`.

Source: T. J. Brennan and A. W. Lo, "The origin of behavior", Quarterly Journal of Finance 1(1)
(2011), 55–108, as stated in A. W. Lo and R. Zhang, "The evolutionary origin of Bayesian
heuristics and finite memory", iScience 24(8) (2021), 102853, STAR Methods, Proposition 1 and
equations (14)–(16), which introduces it as "the following result (Brennan and Lo, 2011)", for
the stationary environments of its Assumptions 1–4 and with a "solution to" equation (16) in the
middle case. Here the expectation is taken under one law of the offspring numbers, whose
logarithms are integrable, and the middle case is the set of the roots. -/
theorem constant_maximizers_eq_growthOptimalChoices (hxa : Measurable xa) (hxb : Measurable xb)
    (hpos : ∀ᵐ ω ∂μ, 0 < xa ω ∧ 0 < xb ω) (h1 : Integrable (fun ω => Real.log (xa ω)) μ)
    (h2 : Integrable (fun ω => Real.log (xb ω)) μ) :
    {c ∈ Icc (0 : ℝ) 1 | IsMaxOn (fun c' => growthRate μ S xa xb fun _ => c') (Icc 0 1) c} =
      growthOptimalChoices (μ.map fun ω => (xa ω, xb ω)) := by
  obtain ⟨hprob, hpos₀, h1₀, h2₀⟩ := map_offspring_good hxa hxb hpos h1 h2
  have hset := (maximizers_eq_growthOptimalChoices hpos₀ h1₀ h2₀).1
  simp_rw [growthRate_const (S := S) hxa hxb]
  exact hset

end Companions

/-- **Constant behaviors over generations that are not identically distributed.** Let `P` be a
probability measure on `Ω`, and let `ya t, yb t : Ω → ℝ` be the offspring numbers of the actions
`a` and `b` in generation `t`, measurable, positive almost surely, and with `log (ya t)` and
`log (yb t)` integrable. For `N ≥ 1`, let the time-averaged law `ν_N` be the average over
`t < N` of the laws of `(ya t, yb t)`. Then the lower integrals against `ν_N` are the time averages
of those against the laws of the generations, and the constant behaviors `c ∈ [0, 1]` maximizing
the time-averaged expected log fitness `(1 / N) ∑_{t < N} E[log (c ya t + (1 - c) yb t)]` form the
nonempty set `growthOptimalChoices ν_N`.

Derived here, not the source's: A. W. Lo and R. Zhang, "The evolutionary origin of Bayesian
heuristics and finite memory", iScience 24(8) (2021), 102853, STAR Methods, Proposition 3 and
equations (26)–(28), state the growth-optimal constant behavior for the limits of the time averages
of α-mixing states; here each horizon `N` has its own time averages. -/
theorem time_averaged_maximizers {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (ya yb : ℕ → Ω → ℝ) (hya : ∀ t, Measurable (ya t))
    (hyb : ∀ t, Measurable (yb t)) (hpos : ∀ t, ∀ᵐ ω ∂P, 0 < ya t ω ∧ 0 < yb t ω)
    (hLa : ∀ t, Integrable (fun ω => Real.log (ya t ω)) P)
    (hLb : ∀ t, Integrable (fun ω => Real.log (yb t ω)) P) (N : ℕ) (hN : 0 < N) :
    (∀ g : ℝ × ℝ → ℝ≥0∞, Measurable g →
      ∫⁻ y, g y ∂((N : ℝ≥0∞)⁻¹ • ∑ t ∈ Finset.range N, P.map fun ω => (ya t ω, yb t ω)) =
        (N : ℝ≥0∞)⁻¹ * ∑ t ∈ Finset.range N, ∫⁻ ω, g (ya t ω, yb t ω) ∂P) ∧
    {c ∈ Icc (0 : ℝ) 1 | IsMaxOn (fun c' => (∑ t ∈ Finset.range N,
        ∫ ω, Real.log (c' * ya t ω + (1 - c') * yb t ω) ∂P) / N) (Icc 0 1) c} =
      growthOptimalChoices
        ((N : ℝ≥0∞)⁻¹ • ∑ t ∈ Finset.range N, P.map fun ω => (ya t ω, yb t ω)) ∧
    (growthOptimalChoices
      ((N : ℝ≥0∞)⁻¹ • ∑ t ∈ Finset.range N, P.map fun ω => (ya t ω, yb t ω))).Nonempty :=
  time_averaged_parts hya hyb hpos hLa hLb N hN

/-- **Log growth of constant behaviors over independent generations.** Let `P` be a probability
measure on `Ω`, and let `ya t, yb t : Ω → ℝ` be the offspring numbers of the actions `a` and `b` in
generation `t`, measurable, positive almost surely, with `log (ya t)` and `log (yb t)`
square-integrable, independent over generations (`iIndepFun` of the pairs `(ya t, yb t)`), and with
the second moments of `log (ya t)` and `log (yb t)` at most one constant `C` for every `t`. Then:

* for every constant behavior `c ∈ [0, 1]` and `n₀ > 0`, almost surely the lineage size `n^c_N` is
  positive for every `N`, and `(1 / N) log n^c_N` minus the time-averaged expected log fitness
  `(1 / N) ∑_{t < N} E[log (c ya t + (1 - c) yb t)]` tends to `0`;
* if from some `N` on the time-averaged expected log fitness of `c' ∈ [0, 1]` is at least `δ > 0`
  below that of `c ∈ [0, 1]`, then almost surely `n^{c'}_N / n^c_N → 0`, for any initial sizes
  `n₀' > 0` of `c'` and `n₀ > 0` of `c`.

Derived here, not the source's: A. W. Lo and R. Zhang, "The evolutionary origin of Bayesian
heuristics and finite memory", iScience 24(8) (2021), 102853, main text, "Finite memory in
nonstationary environments", and STAR Methods, Proposition 3 and equations (23)–(28), state the
convergence of the log growth for α-mixing states whose moments are finite in each generation
(Assumptions 1–3 and 5), with no bound common to all generations; stated so, it fails: independent
generations with `x_b = 1`, and `x_a = e` with probability `1 - 1 / t²` and `e^{-t³}` with
probability `1 / t²`, satisfy those assumptions, yet the constant behavior `1` takes over while its
time-averaged expected log fitness tends to `-∞`. -/
theorem independent_generations_log_growth {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (ya yb : ℕ → Ω → ℝ) (hya : ∀ t, Measurable (ya t))
    (hyb : ∀ t, Measurable (yb t)) (hpos : ∀ t, ∀ᵐ ω ∂P, 0 < ya t ω ∧ 0 < yb t ω)
    (hLa : ∀ t, MemLp (fun ω => Real.log (ya t ω)) 2 P)
    (hLb : ∀ t, MemLp (fun ω => Real.log (yb t ω)) 2 P)
    (hind : iIndepFun (fun t ω => (ya t ω, yb t ω)) P) (C : ℝ)
    (hC : ∀ t, ∫ ω, Real.log (ya t ω) ^ 2 ∂P ≤ C ∧ ∫ ω, Real.log (yb t ω) ^ 2 ∂P ≤ C) :
    (∀ c ∈ Icc (0 : ℝ) 1, ∀ n₀ : ℝ, 0 < n₀ → ∀ᵐ ω ∂P,
      (∀ N, 0 < lineageSize n₀ (fun _ => c) (fun t => ya t ω) (fun t => yb t ω) N) ∧
      Tendsto (fun N : ℕ => Real.log (lineageSize n₀ (fun _ => c) (fun t => ya t ω)
          (fun t => yb t ω) N) / N -
        (∑ t ∈ Finset.range N, ∫ ω', Real.log (c * ya t ω' + (1 - c) * yb t ω') ∂P) / N)
        atTop (𝓝 0)) ∧
    (∀ c ∈ Icc (0 : ℝ) 1, ∀ c' ∈ Icc (0 : ℝ) 1, ∀ n₀ n₀' : ℝ, 0 < n₀ → 0 < n₀' →
      (∃ δ > 0, ∀ᶠ N in atTop,
        (∑ t ∈ Finset.range N, ∫ ω, Real.log (c' * ya t ω + (1 - c') * yb t ω) ∂P) / N +
            δ ≤
          (∑ t ∈ Finset.range N, ∫ ω, Real.log (c * ya t ω + (1 - c) * yb t ω) ∂P) / N) →
      ∀ᵐ ω ∂P, Tendsto (fun N : ℕ =>
        lineageSize n₀' (fun _ => c') (fun t => ya t ω) (fun t => yb t ω) N /
          lineageSize n₀ (fun _ => c) (fun t => ya t ω) (fun t => yb t ω) N) atTop
          (𝓝 0)) :=
  nonstationary_parts hya hyb hpos hLa hLb hind C hC

end Domains.Biology.Ecology.GrowthOptimalBehavior
