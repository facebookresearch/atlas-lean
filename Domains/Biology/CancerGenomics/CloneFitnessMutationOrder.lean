/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.PoissonMutationTreeLikelihood
public import Domains.Biology.Dynamics.Replicator
public import MathlibExt.Analysis.Convex.StdSimplexWeights
public import MathlibExt.Probability.Distributions.Multinomial
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Dynamics.PeriodicPts.Defs

/-!
# Clone fitness from mutation order under replicator dynamics

Skums, Tsyvina and Zelikovsky model a tumour by a mutation tree on the clones `0, …, n` (the
base `PoissonMutationTreeLikelihood.MutationTree`, a parent map; clone `0` is the normal
tissue). Between mutation events the relative
abundances follow the replicator equation with constant fitnesses (Eq. (2)); at the event of
clone `i` a fraction `ε` of the abundance of its parent becomes clone `i` (Eq. (3)). For an
order `μ` of the events compatible with the tree, Proposition 1 sets the event times by mean
spacing, `t_i = (μ_i - 1) / θ` and `t_{n+1} = n / θ` (Eq. (7)), and the fitnesses to
`f_i = 1 - θ ∑_{j ∈ A_i \ {0}} 1 / (n - μ_j + 1) * log (ε / (1 - ε) * a_{p_j} / a_j)` (Eq. (8)),
ignoring the jumps of the abundances at later events.

## Main definitions

* `flow`: the solution of the replicator equation with constant fitnesses, in closed form;
  `twoCloneShare`: the share of Eq. (11); `birth`: Eq. (3).
* `ancestors`, `IsCompatibleOrder`, `eventTime` and `samplingTime`
  (Eq. (7)), `fitness` (Eq. (8)).
* `step`, `run`, `sampledState`: the piecewise trajectory of Eqs. (2)–(3) along a list of
  events; `orderedEvents μ` lists the events in the order `μ`, and `laterBirths` counts the
  events after a given one that are born from a given clone.
* `timeLikelihood`, `rateLikelihood`, `mutationLikelihood` and the multinomial mass
  `ProbabilityTheory.multinomialReal` of the counts: the four factors of the likelihood
  `likelihood` (Eq. (4)); `partialLikelihood` (Eq. (6)); `mutationLogLik` (Eq. (13)).
* `correctedFitness`: Eq. (8) with the factors that the jumps contribute.

## Main results

* `isSolution_flow`, `eq_flow_of_isSolution`: the flow solves Eq. (2), and every solution from
  a state on the simplex is the flow.
* `isSolution_pairShare` (Eq. (10)), `share_eq_twoCloneShare` and
  `eq_twoCloneShare_of_isSolution` (Eq. (11)); `birth_share`: after Eq. (3) the new clone
  holds the share `ε` against its parent.
* `twoCloneShare_eq_iff_eq_fitness` (**Proposition 1**): with the two-clone formula (11) over
  the mean-spacing times (7), every clone has its observed share against its parent (Eq. (9))
  iff the fitnesses are those of Eq. (8); `fitness_parent_sub` is Eq. (12).
* `share_eq_iff_eq_div_sum`: on a tree, the share conditions (9) hold iff the abundances are
  the normalized counts.
* `rateLikelihood_le`, `multinomialReal_le_div_sum`, `timeLikelihood_le` and
  `partialLikelihood_le`: the factors of Eq. (6) at their maxima.
* `sampledState_div`: the exact ratios at sampling; `share_sampledState_step_eq_twoCloneShare`:
  Eq. (11) is exact when no later event is born from the pair; `orderedShare_eq_div_iff` and
  `orderedShare_iff_eq_correctedFitness`: the exact form of Proposition 1.
* `mutationLogLik_nonpos` and `log_mutationLikelihood`: Eq. (13).

## Notes on the source (derived corrections)

* The proof of Proposition 1 says that the Poisson time factors are largest at their means.
  A Poisson probability is largest at the integer part of the mean (`timeLikelihood_le`), which
  is the mean only when the mean is an integer (`timeLikelihood_le_of_inv_eq`). The mean
  spacings of Eq. (7) are therefore the source's heuristic, and the time likelihood here takes
  integer spacings.
* The source says that the multinomial factor is largest at `x_i(t_{n+1}) = a_i`; for counts
  `a` the maximum is at `a_i / ∑ a` (`multinomialReal_le_div_sum`).
* Proposition 1 ignores the jumps of `x_i` and `x_{p_i}` at the later births from `i` or
  `p_i`. With the jumps, the argument of the logarithm in Eq. (12) gains the factor
  `(1 - ε) ^ c_i / (1 - ε) ^ c_{p_i}`, where `c_j` counts those births (`laterBirths`,
  `orderedShare_eq_div_iff`), and Eq. (8) is exact when the two counts agree for every clone
  (`correctedFitness_eq_fitness`).
* Eq. (4) evaluates Poisson probabilities at real time differences; `likelihood` takes the
  event times, the sampling time and integer spacings as separate arguments. The joint
  maximization of Eq. (5) and the discrete search over orders that replaces it are not
  formalized.

## References

* P. Skums, V. Tsyvina and A. Zelikovsky, *Inference of clonal selection in cancer populations
  using single-cell sequencing data*, Bioinformatics 35 (2019) i398–i407, Eqs. (2)–(13) and
  Proposition 1. <https://doi.org/10.1093/bioinformatics/btz392>
-/

@[expose] public section

open Real Finset MathlibExt.Biology.Dynamics.Replicator
open ProbabilityTheory (multinomialReal multinomialReal_nonneg)

namespace Domains.Biology.CancerGenomics.CloneFitnessMutationOrder

open Domains.Biology.CancerGenomics.PoissonMutationTreeLikelihood (MutationTree)

/-! ## Constant-fitness replicator dynamics (Eqs. (2), (10) and (11)) -/

section Flow

variable {ι : Type*} [Fintype ι]

/-- **Replicator flow with constant fitnesses.** For fitnesses `F : ι → ℝ`, a time `s : ℝ` and a
state `x : ι → ℝ`, the state with entries `x k * exp (F k * s) / ∑ l, x l * exp (F l * s)`.

Source: Skums, Tsyvina and Zelikovsky, Bioinformatics 35 (2019) i398–i407, Eq. (2) (derived). -/
noncomputable def flow (F : ι → ℝ) (s : ℝ) (x : ι → ℝ) : ι → ℝ :=
  fun k => x k * exp (F k * s) / ∑ l, x l * exp (F l * s)

/-- For fitnesses `F`, a state `x` with `0 ≤ x k` for every `k` and `0 < x j`, and a time `s`,
the normalizer `∑ l, x l * exp (F l * s)` of `flow F s x` is positive. -/
theorem flow_denom_pos {F : ι → ℝ} {x : ι → ℝ} (hx : ∀ k, 0 ≤ x k) {j : ι} (hj : 0 < x j)
    (s : ℝ) : 0 < ∑ l, x l * exp (F l * s) :=
  lt_of_lt_of_le (mul_pos hj (exp_pos _))
    (single_le_sum (f := fun l => x l * exp (F l * s))
      (fun l _ => mul_nonneg (hx l) (exp_pos _).le) (mem_univ j))

/-- For fitnesses `F`, a state `x` with `0 ≤ x k` for every `k`, a time `s` and a clone `k`,
`0 ≤ flow F s x k`. -/
theorem flow_nonneg {F : ι → ℝ} {x : ι → ℝ} (hx : ∀ k, 0 ≤ x k) (s : ℝ) (k : ι) :
    0 ≤ flow F s x k :=
  div_nonneg (mul_nonneg (hx k) (exp_pos _).le)
    (sum_nonneg fun l _ => mul_nonneg (hx l) (exp_pos _).le)

/-- For fitnesses `F`, a state `x` with `0 ≤ x l` for every `l`, a clone `k` with `0 < x k` and
a time `s`, `0 < flow F s x k`. -/
theorem flow_pos {F : ι → ℝ} {x : ι → ℝ} (hx : ∀ l, 0 ≤ x l) {k : ι} (hk : 0 < x k) (s : ℝ) :
    0 < flow F s x k :=
  div_pos (mul_pos hk (exp_pos _)) (flow_denom_pos hx hk s)

/-- For fitnesses `F`, a state `x` with `0 ≤ x l` for every `l`, a time `s` and a clone `k`,
`flow F s x k ≤ 1`. -/
theorem flow_le_one {F : ι → ℝ} {x : ι → ℝ} (hx : ∀ l, 0 ≤ x l) (s : ℝ) (k : ι) :
    flow F s x k ≤ 1 :=
  div_le_one_of_le₀
    (single_le_sum (f := fun l => x l * exp (F l * s))
      (fun l _ => mul_nonneg (hx l) (exp_pos _).le) (mem_univ k))
    (sum_nonneg fun l _ => mul_nonneg (hx l) (exp_pos _).le)

/-- For fitnesses `F`, a state `x` with `0 ≤ x l` for every `l` and `0 < x j`, and a time `s`,
the entries of `flow F s x` sum to `1`. -/
theorem sum_flow {F : ι → ℝ} {x : ι → ℝ} (hx : ∀ l, 0 ≤ x l) {j : ι} (hj : 0 < x j) (s : ℝ) :
    ∑ k, flow F s x k = 1 := by
  simp only [flow, ← sum_div]
  exact div_self (flow_denom_pos hx hj s).ne'

/-- For fitnesses `F` and a state `x` with `∑ k, x k = 1`, `flow F 0 x = x`. -/
theorem flow_zero {F : ι → ℝ} {x : ι → ℝ} (h1 : ∑ k, x k = 1) : flow F 0 x = x := by
  funext k
  simp only [flow, mul_zero, exp_zero, mul_one, h1, div_one]

/-- For fitnesses `F`, a state `x` with `0 ≤ x m` for every `m`, clones `k`, `l` with
`0 < x k` and `0 < x l`, and a time `s`, the flow multiplies the ratio of clones `k` and `l` by
`exp ((F k - F l) * s)`: `flow F s x k / flow F s x l = x k / x l * exp ((F k - F l) * s)`. -/
theorem flow_div {F : ι → ℝ} {x : ι → ℝ} (hx : ∀ m, 0 ≤ x m) {k l : ι} (hk : 0 < x k)
    (hl : 0 < x l) (s : ℝ) :
    flow F s x k / flow F s x l = x k / x l * exp ((F k - F l) * s) := by
  have hZ := (flow_denom_pos (F := F) hx hk s).ne'
  simp only [flow]
  rw [div_div_div_cancel_right₀ hZ, sub_mul, exp_sub]
  field_simp

/-- **The flow solves the replicator equation (Eq. (2)).** For fitnesses `F` and a state `x`
with `0 ≤ x k` for every `k` and `∑ k, x k = 1`, `s ↦ flow F s x` solves the replicator
equation with the constant fitness function `fun _ => F` for all times `t ≥ 0`.

Source: Skums, Tsyvina and Zelikovsky, Bioinformatics 35 (2019) i398–i407, Eq. (2). -/
theorem isSolution_flow {F : ι → ℝ} {x : ι → ℝ} (hx : ∀ k, 0 ≤ x k) (h1 : ∑ k, x k = 1) :
    IsSolution (fun _ => F) fun s => flow F s x := by
  obtain ⟨j, hj⟩ : ∃ j, 0 < x j := by
    by_contra hne
    push Not at hne
    have : ∑ k, x k ≤ 0 := sum_nonpos fun k _ => hne k
    linarith
  refine ⟨fun k t _ => ?_⟩
  have hZ := flow_denom_pos (F := F) hx hj t
  have hE : ∀ l, HasDerivAt (fun s => x l * exp (F l * s)) (x l * (exp (F l * t) * (F l * 1)))
      t := fun l => (((hasDerivAt_id' t).const_mul (F l)).exp).const_mul (x l)
  have hsum := HasDerivAt.fun_sum (u := univ) fun l _ => hE l
  have hq := (hE k).fun_div hsum hZ.ne'
  have hmean : meanFitness (fun _ => F) (flow F t x) =
      (∑ l, x l * (exp (F l * t) * (F l * 1))) / ∑ l, x l * exp (F l * t) := by
    simp only [meanFitness, flow, div_mul_eq_mul_div, ← sum_div]
    congr 1
    exact sum_congr rfl fun l _ => by ring
  change HasDerivAt (fun s => x k * exp (F k * s) / ∑ l, x l * exp (F l * s)) _ t
  convert hq using 1
  rw [hmean]
  simp only [flow]
  set Z := ∑ l, x l * exp (F l * t)
  set S := ∑ l, x l * (exp (F l * t) * (F l * 1))
  field_simp

/-- **Ratios of present clones (log form).** For fitnesses `F`, a solution `x` of the replicator
equation with the constant fitness function `fun _ => F`, clones `i`, `j` with `0 < x 0 i` and
`0 < x 0 j`, and a time `t ≥ 0`,
`log (x t i) - log (x t j) = log (x 0 i) - log (x 0 j) + (F i - F j) * t`. -/
theorem log_sub_log_of_isSolution {F : ι → ℝ} {x : ℝ → ι → ℝ} (h : IsSolution (fun _ => F) x)
    {i j : ι} (hi : 0 < x 0 i) (hj : 0 < x 0 j) {t : ℝ} (ht : 0 ≤ t) :
    log (x t i) - log (x t j) = log (x 0 i) - log (x 0 j) + (F i - F j) * t := by
  have hpos : ∀ k, 0 < x 0 k → ∀ s, 0 ≤ s → 0 < x s k := fun k hk s hs =>
    h.pos_of_pos continuous_const hk hs
  have hderiv : ∀ s, 0 ≤ s →
      HasDerivAt (fun s => log (x s i) - log (x s j) - (F i - F j) * s) 0 s := by
    intro s hs
    have hli := (h.hasDerivAt i s hs).log (hpos i hi s hs).ne'
    have hlj := (h.hasDerivAt j s hs).log (hpos j hj s hs).ne'
    have hd := (hli.fun_sub hlj).fun_sub ((hasDerivAt_id' s).const_mul (F i - F j))
    have hsi := (hpos i hi s hs).ne'
    have hsj := (hpos j hj s hs).ne'
    convert hd using 1
    field_simp
    ring
  have hconst := constant_of_has_deriv_right_zero
    (f := fun s => log (x s i) - log (x s j) - (F i - F j) * s) (a := 0) (b := t)
    (fun s hs => (hderiv s hs.1).continuousAt.continuousWithinAt)
    (fun s hs => (hderiv s hs.1).hasDerivWithinAt) t ⟨ht, le_rfl⟩
  simp only [mul_zero, sub_zero] at hconst
  linarith

/-- **Ratios of present clones.** For fitnesses `F`, a solution `x` of the replicator equation
with the constant fitness function `fun _ => F`, clones `i`, `j` with `0 < x 0 i` and
`0 < x 0 j`, and a time `t ≥ 0`,
`x t i * (x 0 j * exp (F j * t)) = x t j * (x 0 i * exp (F i * t))`. -/
theorem mul_exp_eq_of_isSolution {F : ι → ℝ} {x : ℝ → ι → ℝ} (h : IsSolution (fun _ => F) x)
    {i j : ι} (hi : 0 < x 0 i) (hj : 0 < x 0 j) {t : ℝ} (ht : 0 ≤ t) :
    x t i * (x 0 j * exp (F j * t)) = x t j * (x 0 i * exp (F i * t)) := by
  have hl := log_sub_log_of_isSolution h hi hj ht
  have hti := h.pos_of_pos continuous_const hi ht
  have htj := h.pos_of_pos continuous_const hj ht
  have hL : 0 < x t i * (x 0 j * exp (F j * t)) := mul_pos hti (mul_pos hj (exp_pos _))
  have hR : 0 < x t j * (x 0 i * exp (F i * t)) := mul_pos htj (mul_pos hi (exp_pos _))
  refine log_injOn_pos hL hR ?_
  rw [log_mul hti.ne' (mul_pos hj (exp_pos _)).ne', log_mul hj.ne' (exp_pos _).ne', log_exp,
    log_mul htj.ne' (mul_pos hi (exp_pos _)).ne', log_mul hi.ne' (exp_pos _).ne', log_exp]
  linarith

/-- **Uniqueness: every solution is the flow.** For fitnesses `F`, a solution `x` of the
replicator equation with the constant fitness function `fun _ => F` whose initial state has
`0 ≤ x 0 k` for every `k` and `∑ k, x 0 k = 1`, and a time `t ≥ 0`,
`x t = flow F t (x 0)`.

Source: Skums, Tsyvina and Zelikovsky, Bioinformatics 35 (2019) i398–i407, Eq. (2). -/
theorem eq_flow_of_isSolution {F : ι → ℝ} {x : ℝ → ι → ℝ} (h : IsSolution (fun _ => F) x)
    (h0 : ∀ k, 0 ≤ x 0 k) (h1 : ∑ k, x 0 k = 1) {t : ℝ} (ht : 0 ≤ t) :
    x t = flow F t (x 0) := by
  obtain ⟨j, hj⟩ : ∃ j, 0 < x 0 j := by
    by_contra hne
    push Not at hne
    have : ∑ k, x 0 k ≤ 0 := sum_nonpos fun k _ => hne k
    linarith
  have hZ := flow_denom_pos (F := F) h0 hj t
  have hs := h.sum_eq_one continuous_const h1 ht
  have hjE : 0 < x 0 j * exp (F j * t) := mul_pos hj (exp_pos _)
  have hk : ∀ k, x t k = x t j / (x 0 j * exp (F j * t)) * (x 0 k * exp (F k * t)) := by
    intro k
    rcases (h0 k).eq_or_lt with hk0 | hk0
    · rw [h.eq_zero_of_eq_zero continuous_const hk0.symm ht, ← hk0, zero_mul, mul_zero]
    · rw [div_mul_eq_mul_div, eq_div_iff hjE.ne']
      exact mul_exp_eq_of_isSolution h hk0 hj ht
  have hcZ : x t j / (x 0 j * exp (F j * t)) * ∑ l, x 0 l * exp (F l * t) = 1 := by
    rw [mul_sum, ← hs]
    exact sum_congr rfl fun k _ => (hk k).symm
  funext k
  rw [hk k]
  simp only [flow]
  rw [eq_div_iff hZ.ne']
  calc x t j / (x 0 j * exp (F j * t)) * (x 0 k * exp (F k * t)) * ∑ l, x 0 l * exp (F l * t)
      = x 0 k * exp (F k * t) *
          (x t j / (x 0 j * exp (F j * t)) * ∑ l, x 0 l * exp (F l * t)) := by ring
    _ = x 0 k * exp (F k * t) := by rw [hcZ, mul_one]

/-- **Two-clone reduction (Eq. (10)).** For fitnesses `F`, a solution `x` of the replicator
equation with the constant fitness function `fun _ => F`, and clones `i`, `j` with `0 < x 0 i`
and `0 ≤ x 0 j`, the shares `y s = (x s i / (x s i + x s j), x s j / (x s i + x s j))` solve
the two-type replicator equation with the constant fitnesses `![F i, F j]` for all `t ≥ 0`.

Source: Skums, Tsyvina and Zelikovsky, Bioinformatics 35 (2019) i398–i407, Eq. (10). -/
theorem isSolution_pairShare {F : ι → ℝ} {x : ℝ → ι → ℝ}
    (h : IsSolution (fun _ => F) x) {i j : ι} (hi : 0 < x 0 i) (hj : 0 ≤ x 0 j) :
    IsSolution (fun _ => ![F i, F j])
      fun s => ![x s i / (x s i + x s j), x s j / (x s i + x s j)] := by
  have hpj : ∀ s, 0 ≤ s → 0 ≤ x s j := fun s hs => by
    rcases hj.eq_or_lt with h0 | h0
    · exact (h.eq_zero_of_eq_zero continuous_const h0.symm hs).ge
    · exact (h.pos_of_pos continuous_const h0 hs).le
  refine ⟨fun m t ht => ?_⟩
  have hv : x t i + x t j ≠ 0 :=
    (add_pos_of_pos_of_nonneg (h.pos_of_pos continuous_const hi ht) (hpj t ht)).ne'
  have hdi := h.hasDerivAt i t ht
  have hdj := h.hasDerivAt j t ht
  have hmean : meanFitness (fun _ => ![F i, F j])
      ![x t i / (x t i + x t j), x t j / (x t i + x t j)] =
        x t i / (x t i + x t j) * F i + x t j / (x t i + x t j) * F j := by
    simp [meanFitness, Fin.sum_univ_two]
  revert m
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
  · simp only [Matrix.cons_val_zero]
    rw [hmean]
    convert hdi.fun_div (hdi.fun_add hdj) hv using 1
    field_simp
    ring
  · simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [hmean]
    convert hdj.fun_div (hdi.fun_add hdj) hv using 1
    field_simp
    ring

/-- **Two-clone share (Eq. (11)).** For `ε, f, g, s : ℝ`, the share
`ε * exp (f * s) / ((1 - ε) * exp (g * s) + ε * exp (f * s))`.

Source: Skums, Tsyvina and Zelikovsky, Bioinformatics 35 (2019) i398–i407, Eq. (11). -/
noncomputable def twoCloneShare (ε f g s : ℝ) : ℝ :=
  ε * exp (f * s) / ((1 - ε) * exp (g * s) + ε * exp (f * s))

/-- For `0 < a`, `0 < b` and `f, g, s : ℝ`, `twoCloneShare (a / (a + b)) f g s` equals
`a * exp (f * s) / (b * exp (g * s) + a * exp (f * s))`. -/
theorem twoCloneShare_div_add {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (f g s : ℝ) :
    twoCloneShare (a / (a + b)) f g s = a * exp (f * s) / (b * exp (g * s) + a * exp (f * s)) := by
  have hab : a + b ≠ 0 := (add_pos ha hb).ne'
  have hD : b * exp (g * s) + a * exp (f * s) ≠ 0 :=
    (add_pos (mul_pos hb (exp_pos _)) (mul_pos ha (exp_pos _))).ne'
  have h1 : 1 - a / (a + b) = b / (a + b) := by field_simp; ring
  rw [twoCloneShare, h1, div_eq_div_iff _ hD]
  · field_simp
  · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div]
    exact div_ne_zero hD hab

/-- **Closed-form pair share (Eq. (11)).** For fitnesses `F`, a solution `x` of the replicator
equation with the constant fitness function `fun _ => F`, clones `i`, `j` with `0 < x 0 i` and
`0 < x 0 j`, and a time `t ≥ 0`, `x t i / (x t i + x t j)` equals
`twoCloneShare (x 0 i / (x 0 i + x 0 j)) (F i) (F j) t`.

Source: Skums, Tsyvina and Zelikovsky, Bioinformatics 35 (2019) i398–i407, Eq. (11). -/
theorem share_eq_twoCloneShare {F : ι → ℝ} {x : ℝ → ι → ℝ}
    (h : IsSolution (fun _ => F) x) {i j : ι} (hi : 0 < x 0 i) (hj : 0 < x 0 j) {t : ℝ}
    (ht : 0 ≤ t) :
    x t i / (x t i + x t j) = twoCloneShare (x 0 i / (x 0 i + x 0 j)) (F i) (F j) t := by
  have key := mul_exp_eq_of_isSolution h hi hj ht
  have hti := h.pos_of_pos continuous_const hi ht
  have htj := h.pos_of_pos continuous_const hj ht
  rw [twoCloneShare_div_add hi hj, div_eq_div_iff (add_pos hti htj).ne'
    (add_pos (mul_pos hj (exp_pos _)) (mul_pos hi (exp_pos _))).ne']
  linear_combination key

/-- **Closed form of the two-type system (Eq. (11)).** For `fi, fj, ε : ℝ` with `0 < ε < 1` and
a solution `y` of the two-type replicator equation with the constant fitnesses `![fi, fj]` and
`y 0 = ![ε, 1 - ε]`, at every time `t ≥ 0`, `y t 0 = twoCloneShare ε fi fj t`.

Source: Skums, Tsyvina and Zelikovsky, Bioinformatics 35 (2019) i398–i407, Eq. (11). -/
theorem eq_twoCloneShare_of_isSolution {fi fj ε : ℝ} {y : ℝ → Fin 2 → ℝ}
    (h : IsSolution (fun _ => ![fi, fj]) y) (hε0 : 0 < ε) (hε1 : ε < 1) (hy : y 0 = ![ε, 1 - ε])
    {t : ℝ} (ht : 0 ≤ t) : y t 0 = twoCloneShare ε fi fj t := by
  have hs := h.sum_eq_one continuous_const (by simp [hy, Fin.sum_univ_two]) ht
  have h1 : (0 : ℝ) < 1 - ε := sub_pos.2 hε1
  have hsh := share_eq_twoCloneShare h (i := 0) (j := 1) (by simp [hy, hε0]) (by simp [hy, h1])
    ht
  rw [Fin.sum_univ_two] at hs
  rw [hs, div_one] at hsh
  simpa [hy] using hsh

end Flow

/-! ## Births (Eq. (3)) -/

section Birth

variable {ι : Type*} [DecidableEq ι]

/-- **Birth of a clone (Eq. (3)).** For `ε : ℝ`, a new clone `i`, its parent `q` and a state
`x : ι → ℝ`, the state whose entry at `i` is `ε * x q`, whose entry at `q ≠ i` is
`(1 - ε) * x q`, and whose other entries are those of `x`.

Source: Skums, Tsyvina and Zelikovsky, Bioinformatics 35 (2019) i398–i407, Eq. (3). -/
def birth (ε : ℝ) (i q : ι) (x : ι → ℝ) : ι → ℝ :=
  fun k => if k = i then ε * x q else if k = q then (1 - ε) * x k else x k

/-- For `ε : ℝ`, clones `i`, `q` and a state `x`, `birth ε i q x i = ε * x q`. -/
theorem birth_self (ε : ℝ) (i q : ι) (x : ι → ℝ) : birth ε i q x i = ε * x q := by
  simp [birth]

/-- For `ε : ℝ`, clones `i ≠ q` and a state `x`, `birth ε i q x q = (1 - ε) * x q`. -/
theorem birth_parent (ε : ℝ) {i q : ι} (hiq : i ≠ q) (x : ι → ℝ) :
    birth ε i q x q = (1 - ε) * x q := by
  simp [birth, Ne.symm hiq]

/-- For `ε : ℝ`, clones `i`, `q`, a clone `k ≠ i` and a state `x`,
`birth ε i q x k = (if q = k then 1 - ε else 1) * x k`. -/
theorem birth_of_ne (ε : ℝ) {i q k : ι} (hki : k ≠ i) (x : ι → ℝ) :
    birth ε i q x k = (if q = k then 1 - ε else 1) * x k := by
  by_cases hkq : k = q
  · subst hkq
    simp [birth, hki]
  · simp [birth, hki, hkq, Ne.symm hkq]

/-- For `ε` with `0 ≤ ε ≤ 1`, clones `i`, `q` and a state `x` with `0 ≤ x k` for every `k`,
every entry of `birth ε i q x` is nonnegative. -/
theorem birth_nonneg {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (i q : ι) {x : ι → ℝ}
    (hx : ∀ k, 0 ≤ x k) (k : ι) : 0 ≤ birth ε i q x k := by
  unfold birth
  split_ifs
  · exact mul_nonneg hε0 (hx q)
  · exact mul_nonneg (sub_nonneg.2 hε1) (hx k)
  · exact hx k

/-- For a finite clone type, `ε : ℝ`, clones `i ≠ q` and a state `x`, the total abundance after
the birth is `∑ k, birth ε i q x k = ∑ k, x k - x i`. -/
theorem sum_birth [Fintype ι] (ε : ℝ) {i q : ι} (hiq : i ≠ q) (x : ι → ℝ) :
    ∑ k, birth ε i q x k = ∑ k, x k - x i := by
  have h : ∀ k, birth ε i q x k =
      x k + (if k = i then ε * x q - x i else 0) + (if k = q then -(ε * x q) else 0) := by
    intro k
    by_cases hki : k = i
    · subst hki
      simp [birth, hiq]
    · by_cases hkq : k = q
      · subst hkq
        simp [birth, hki]
        ring
      · simp [birth, hki, hkq]
  simp only [h, sum_add_distrib, sum_ite_eq', mem_univ, ite_true]
  ring

/-- **The new clone's share (Eq. (3)).** For `ε : ℝ`, clones `i ≠ q` and a state `x` with
`x q ≠ 0`, `birth ε i q x i / (birth ε i q x i + birth ε i q x q) = ε`.

Source: Skums, Tsyvina and Zelikovsky, Bioinformatics 35 (2019) i398–i407, Eq. (3). -/
theorem birth_share (ε : ℝ) {i q : ι} (hiq : i ≠ q) {x : ι → ℝ} (hq : x q ≠ 0) :
    birth ε i q x i / (birth ε i q x i + birth ε i q x q) = ε := by
  rw [birth_self, birth_parent ε hiq]
  rw [show ε * x q + (1 - ε) * x q = x q by ring]
  field_simp

end Birth

/-! ## Mutation trees, mean-spacing times and fitness estimates (Eqs. (7), (8) and (12)) -/

section Tree

variable {n : ℕ} (T : MutationTree n)

/-- **Ancestors (the set `A_i`).** For a mutation tree `T` and a node `i`, the nodes
`T.parent^[k] i` for `k = 0, …, n`: the node `i` itself, its parent, its grandparent, and so
on.

Source: Skums, Tsyvina and Zelikovsky, Bioinformatics 35 (2019) i398–i407, Proposition 1. -/
def ancestors (i : Fin (n + 1)) : Finset (Fin (n + 1)) :=
  (range (n + 1)).image fun k => T.parent^[k] i

/-- For a mutation tree `T` and `k : ℕ`, `T.parent^[k] 0 = 0`. -/
theorem iterate_parent_zero (k : ℕ) : T.parent^[k] 0 = 0 :=
  Function.iterate_fixed T.parent_zero k

/-- **Depth at most `n`.** For a mutation tree `T` on the nodes `0, …, n` and a node `i`,
`T.parent^[n] i = 0`. -/
theorem iterate_parent_eq_zero (i : Fin (n + 1)) : T.parent^[n] i = 0 := by
  by_contra hne
  have hnz : ∀ k ≤ n, T.parent^[k] i ≠ 0 := fun k hk h => hne (by
    have hsplit : T.parent^[n] i = T.parent^[n - k] (T.parent^[k] i) := by
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel hk]
    rw [hsplit, h, iterate_parent_zero])
  have hper : ∀ a b, a < b → b ≤ n → T.parent^[a] i = T.parent^[b] i → False := by
    intro a b hab hb heq
    have hp : Function.IsPeriodicPt T.parent (b - a) (T.parent^[a] i) := by
      rw [Function.IsPeriodicPt, Function.IsFixedPt, ← Function.iterate_add_apply,
        Nat.sub_add_cancel hab.le, heq]
    obtain ⟨m, hm⟩ := T.exists_iterate_parent_eq_zero i
    rcases le_or_gt m n with hmn | hmn
    · exact hnz m hmn hm
    · have h1 : T.parent^[m] i = T.parent^[(m - a) % (b - a) + a] i := by
        rw [Function.iterate_add_apply, hp.iterate_mod_apply, ← Function.iterate_add_apply,
          Nat.sub_add_cancel (by omega)]
      have h2 : (m - a) % (b - a) < b - a := Nat.mod_lt _ (by omega)
      exact hnz _ (by omega) (h1 ▸ hm)
  obtain ⟨a, ha, b, hb, hab, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := range (n + 1)) (t := univ.erase (0 : Fin (n + 1)))
    (f := fun k => T.parent^[k] i) (by simp)
    (fun k hk => by simpa using hnz k (by simpa [Nat.lt_succ_iff] using hk))
  rw [mem_range] at ha hb
  rcases lt_or_gt_of_ne hab with h | h
  · exact hper a b h (by omega) heq
  · exact hper b a h (by omega) heq.symm

/-- For a mutation tree `T` and nodes `i`, `j`, `j ∈ ancestors T i` iff
`T.parent^[k] i = j` for some `k ≤ n`. -/
theorem mem_ancestors {i j : Fin (n + 1)} :
    j ∈ ancestors T i ↔ ∃ k ≤ n, T.parent^[k] i = j := by
  simp [ancestors]

/-- For a mutation tree `T` and a node `i`, `i ∈ ancestors T i`. -/
theorem self_mem_ancestors (i : Fin (n + 1)) : i ∈ ancestors T i :=
  (mem_ancestors T).2 ⟨0, Nat.zero_le _, rfl⟩

/-- For a mutation tree `T` and a node `i`, `0 ∈ ancestors T i`. -/
theorem zero_mem_ancestors (i : Fin (n + 1)) : 0 ∈ ancestors T i :=
  (mem_ancestors T).2 ⟨n, le_rfl, iterate_parent_eq_zero T i⟩

/-- For a mutation tree `T`, `ancestors T 0 = {0}`. -/
theorem ancestors_zero : ancestors T 0 = {0} := by
  ext j
  simp only [mem_ancestors, iterate_parent_zero, mem_singleton]
  exact ⟨fun ⟨_, _, h⟩ => h.symm, fun h => ⟨0, Nat.zero_le _, h.symm⟩⟩

/-- For a mutation tree `T` and a node `i ≠ 0`, `i ∉ ancestors T (T.parent i)`. -/
theorem not_mem_ancestors_parent {i : Fin (n + 1)} (hi : i ≠ 0) :
    i ∉ ancestors T (T.parent i) := by
  rw [mem_ancestors]
  rintro ⟨k, -, hk⟩
  have hper : Function.IsPeriodicPt T.parent (k + 1) i := by
    rw [Function.IsPeriodicPt, Function.IsFixedPt, Function.iterate_succ_apply, hk]
  have h1 := (hper.mul_const n).eq
  rw [show (k + 1) * n = k * n + n by ring, Function.iterate_add_apply, iterate_parent_eq_zero,
    iterate_parent_zero] at h1
  exact hi h1.symm

/-- For a mutation tree `T` and a node `i ≠ 0`, `T.parent i ≠ i`. -/
theorem parent_ne_self {i : Fin (n + 1)} (hi : i ≠ 0) : T.parent i ≠ i := fun h =>
  not_mem_ancestors_parent T hi (by rw [h]; exact self_mem_ancestors T i)

/-- For a mutation tree `T` and a node `i ≠ 0`,
`ancestors T i = insert i (ancestors T (T.parent i))`. -/
theorem ancestors_of_ne_zero {i : Fin (n + 1)} (hi : i ≠ 0) :
    ancestors T i = insert i (ancestors T (T.parent i)) := by
  ext j
  simp only [mem_insert, mem_ancestors]
  constructor
  · rintro ⟨k, hk, rfl⟩
    rcases k with _ | k
    · exact Or.inl rfl
    · exact Or.inr ⟨k, by omega, (Function.iterate_succ_apply _ _ _).symm⟩
  · rintro (rfl | ⟨k, hk, rfl⟩)
    · exact ⟨0, Nat.zero_le _, rfl⟩
    · rcases hk.lt_or_eq with hk | rfl
      · exact ⟨k + 1, hk, Function.iterate_succ_apply _ _ _⟩
      · refine ⟨k, le_rfl, ?_⟩
        rw [← Function.iterate_succ_apply, Function.iterate_succ_apply',
          iterate_parent_eq_zero, T.parent_zero]

end Tree

/-- **Compatible order (positions `μ_i`).** For a mutation tree `T`, a permutation `μ` of the
nodes is compatible with `T` when `μ 0 = 0` and every node `i ≠ 0` comes after its parent:
`μ (T.parent i) < μ i`.

Source: Skums, Tsyvina and Zelikovsky, Bioinformatics 35 (2019) i398–i407, Section 2.3. -/
structure IsCompatibleOrder {n : ℕ} (T : MutationTree n) (μ : Equiv.Perm (Fin (n + 1))) :
    Prop where
  /-- The root has position `0`. -/
  map_zero : μ 0 = 0
  /-- Every node other than the root comes after its parent. -/
  parent_lt : ∀ i, i ≠ 0 → μ (T.parent i) < μ i

variable {n : ℕ}

/-- **Mean-spacing event time (Eq. (7)).** For `θ : ℝ`, a permutation `μ` of the nodes and a
node `i`, the time `(μ i - 1) / θ`.

Source: Skums, Tsyvina and Zelikovsky, Bioinformatics 35 (2019) i398–i407, Eq. (7). -/
noncomputable def eventTime (θ : ℝ) (μ : Equiv.Perm (Fin (n + 1))) (i : Fin (n + 1)) : ℝ :=
  (((μ i : ℕ) : ℝ) - 1) / θ

/-- **Mean-spacing sampling time (Eq. (7)).** For `n : ℕ` and `θ : ℝ`, the time `n / θ`.

Source: Skums, Tsyvina and Zelikovsky, Bioinformatics 35 (2019) i398–i407, Eq. (7). -/
noncomputable def samplingTime (n : ℕ) (θ : ℝ) : ℝ :=
  n / θ

/-- For `θ : ℝ`, a permutation `μ` of the nodes `0, …, n` and a node `i`, the time from `i`'s
event to sampling is `samplingTime n θ - eventTime θ μ i = (n - μ i + 1) / θ`. -/
theorem samplingTime_sub_eventTime (θ : ℝ) (μ : Equiv.Perm (Fin (n + 1))) (i : Fin (n + 1)) :
    samplingTime n θ - eventTime θ μ i = ((n : ℝ) - (μ i : ℕ) + 1) / θ := by
  rw [samplingTime, eventTime, ← sub_div]
  ring_nf

/-- For `θ : ℝ`, a permutation `μ` of the nodes and a node `i` with `μ i = 1` (the first event),
`eventTime θ μ i = 0`. -/
theorem eventTime_eq_zero (θ : ℝ) {μ : Equiv.Perm (Fin (n + 1))} {i : Fin (n + 1)}
    (h : (μ i : ℕ) = 1) : eventTime θ μ i = 0 := by
  simp [eventTime, h]

/-- **Mean spacing.** For `θ ≠ 0`, a permutation `μ` of the nodes and nodes `i`, `j` with
`μ j = μ i + 1`, `eventTime θ μ j - eventTime θ μ i = 1 / θ`. -/
theorem eventTime_sub_eventTime {θ : ℝ} (hθ : θ ≠ 0) {μ : Equiv.Perm (Fin (n + 1))}
    {i j : Fin (n + 1)} (h : (μ j : ℕ) = μ i + 1) : eventTime θ μ j - eventTime θ μ i = 1 / θ := by
  rw [eventTime, eventTime, h]
  push_cast
  field_simp
  ring

/-- For `θ : ℝ`, a permutation `μ` of the nodes `0, …, n` and a node `i` with `μ i = n` (the
last event), `samplingTime n θ - eventTime θ μ i = 1 / θ`. -/
theorem samplingTime_sub_eventTime_of_last (θ : ℝ) {μ : Equiv.Perm (Fin (n + 1))}
    {i : Fin (n + 1)} (h : (μ i : ℕ) = n) : samplingTime n θ - eventTime θ μ i = 1 / θ := by
  rw [samplingTime_sub_eventTime, h]
  ring

/-- For `0 < θ`, a permutation `μ` of the nodes `0, …, n` and a node `i`,
`0 < samplingTime n θ - eventTime θ μ i`. -/
theorem samplingTime_sub_eventTime_pos {θ : ℝ} (hθ : 0 < θ) (μ : Equiv.Perm (Fin (n + 1)))
    (i : Fin (n + 1)) : 0 < samplingTime n θ - eventTime θ μ i := by
  rw [samplingTime_sub_eventTime]
  have : ((μ i : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.lt_succ_iff.mp (μ i).isLt
  exact div_pos (by linarith) hθ

/-- For `0 < θ`, a permutation `μ` of the nodes `0, …, n` and a node `i`,
`1 / (samplingTime n θ - eventTime θ μ i) = θ * (1 / (n - μ i + 1))`. -/
theorem one_div_samplingTime_sub_eventTime {θ : ℝ} (hθ : 0 < θ) (μ : Equiv.Perm (Fin (n + 1)))
    (i : Fin (n + 1)) :
    1 / (samplingTime n θ - eventTime θ μ i) = θ * (1 / ((n : ℝ) - (μ i : ℕ) + 1)) := by
  have : ((μ i : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.lt_succ_iff.mp (μ i).isLt
  have hpos : (0 : ℝ) < n - (μ i : ℕ) + 1 := by linarith
  rw [samplingTime_sub_eventTime]
  field_simp

/-- **Fitness estimate (Eq. (8)).** For `ε, θ : ℝ`, a mutation tree `T`, a permutation `μ` of
the nodes, abundances `a` and a node `i`, the value
`1 - θ * ∑ j ∈ A_i \ {0}, 1 / (n - μ j + 1) * log (ε / (1 - ε) * (a (T.parent j) / a j))`,
where `A_i = ancestors T i`.

Source: Skums, Tsyvina and Zelikovsky, Bioinformatics 35 (2019) i398–i407, Eq. (8). -/
noncomputable def fitness (ε θ : ℝ) (T : MutationTree n) (μ : Equiv.Perm (Fin (n + 1)))
    (a : Fin (n + 1) → ℝ) (i : Fin (n + 1)) : ℝ :=
  1 - θ * ∑ j ∈ (ancestors T i).erase 0,
    1 / ((n : ℝ) - (μ j : ℕ) + 1) * log (ε / (1 - ε) * (a (T.parent j) / a j))

/-- For `ε, θ : ℝ`, a mutation tree `T`, a permutation `μ` and abundances `a`, the root has the
fitness estimate `fitness ε θ T μ a 0 = 1`. -/
theorem fitness_zero (ε θ : ℝ) (T : MutationTree n) (μ : Equiv.Perm (Fin (n + 1)))
    (a : Fin (n + 1) → ℝ) : fitness ε θ T μ a 0 = 1 := by
  simp [fitness, ancestors_zero T]

/-- **Parent-child fitness differences (Eq. (12) at the times of Eq. (7)).** For `ε, θ : ℝ`, a
mutation tree `T`, a permutation `μ`, abundances `a` and a node `i ≠ 0`,
`fitness ε θ T μ a (T.parent i) - fitness ε θ T μ a i` equals
`θ * (1 / (n - μ i + 1) * log (ε / (1 - ε) * (a (T.parent i) / a i)))`.

Source: Skums, Tsyvina and Zelikovsky, Bioinformatics 35 (2019) i398–i407, Eq. (12). -/
theorem fitness_parent_sub (ε θ : ℝ) (T : MutationTree n) (μ : Equiv.Perm (Fin (n + 1)))
    (a : Fin (n + 1) → ℝ) {i : Fin (n + 1)} (hi : i ≠ 0) :
    fitness ε θ T μ a (T.parent i) - fitness ε θ T μ a i =
      θ * (1 / ((n : ℝ) - (μ i : ℕ) + 1) * log (ε / (1 - ε) * (a (T.parent i) / a i))) := by
  have hnot : i ∉ (ancestors T (T.parent i)).erase 0 := fun h =>
    not_mem_ancestors_parent T hi (mem_of_mem_erase h)
  rw [fitness, fitness, ancestors_of_ne_zero T hi, erase_insert_of_ne hi, sum_insert hnot]
  ring

/-- For a mutation tree `T` and functions `G`, `H` on the nodes with `G 0 = H 0` and
`G (T.parent i) - G i = H (T.parent i) - H i` for every node `i ≠ 0`, `G = H`. -/
theorem eq_of_parent_sub (T : MutationTree n) {G H : Fin (n + 1) → ℝ} (h0 : G 0 = H 0)
    (h : ∀ i, i ≠ 0 → G (T.parent i) - G i = H (T.parent i) - H i) : G = H := by
  have key : ∀ k i, T.parent^[k] i = 0 → G i = H i := by
    intro k
    induction k with
    | zero =>
      intro i hi
      rw [Function.iterate_zero_apply] at hi
      rw [hi, h0]
    | succ k ih =>
      intro i hi
      by_cases hi0 : i = 0
      · rw [hi0, h0]
      · have hp := ih (T.parent i) (by rwa [← Function.iterate_succ_apply])
        have h1 := h i hi0
        linarith
  funext i
  exact key n i (iterate_parent_eq_zero T i)

/-- **Uniqueness of the fitness estimate.** For `ε, θ : ℝ`, a mutation tree `T`, a permutation
`μ`, abundances `a` and fitnesses `F` with `F 0 = 1` such that every node `i ≠ 0` has
`F (T.parent i) - F i = θ * (1 / (n - μ i + 1) * log (ε / (1 - ε) * (a (T.parent i) / a i)))`,
`F = fitness ε θ T μ a`. -/
theorem eq_fitness {ε θ : ℝ} (T : MutationTree n) (μ : Equiv.Perm (Fin (n + 1)))
    {a F : Fin (n + 1) → ℝ} (hF0 : F 0 = 1)
    (hF : ∀ i, i ≠ 0 → F (T.parent i) - F i =
      θ * (1 / ((n : ℝ) - (μ i : ℕ) + 1) * log (ε / (1 - ε) * (a (T.parent i) / a i)))) :
    F = fitness ε θ T μ a :=
  eq_of_parent_sub T (by rw [hF0, fitness_zero]) fun i hi => by
    rw [hF i hi, fitness_parent_sub ε θ T μ a hi]

/-- **Inverting the two-clone share.** For `ε` with `0 < ε < 1`, `f, g : ℝ`, `0 < s`, `0 < a` and
`0 < b`, `twoCloneShare ε f g s = a / (a + b)` iff
`g - f = 1 / s * log (ε / (1 - ε) * (b / a))`. -/
theorem twoCloneShare_eq_div_iff {ε f g s a b : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hs : 0 < s)
    (ha : 0 < a) (hb : 0 < b) :
    twoCloneShare ε f g s = a / (a + b) ↔ g - f = 1 / s * log (ε / (1 - ε) * (b / a)) := by
  have h1ε : 0 < 1 - ε := sub_pos.2 hε1
  have hEf := exp_pos (f * s)
  have hEg := exp_pos (g * s)
  have hD : 0 < (1 - ε) * exp (g * s) + ε * exp (f * s) :=
    add_pos (mul_pos h1ε hEg) (mul_pos hε0 hEf)
  have hc : 0 < ε / (1 - ε) * (b / a) := mul_pos (div_pos hε0 h1ε) (div_pos hb ha)
  have hkey : exp (f * s) * (ε / (1 - ε) * (b / a)) = ε * b * exp (f * s) / ((1 - ε) * a) := by
    field_simp
  have hL : twoCloneShare ε f g s = a / (a + b) ↔
      ε * b * exp (f * s) = (1 - ε) * a * exp (g * s) := by
    rw [twoCloneShare, div_eq_div_iff hD.ne' (add_pos ha hb).ne']
    constructor <;> intro h <;> linarith
  have hR : g - f = 1 / s * log (ε / (1 - ε) * (b / a)) ↔
      ε * b * exp (f * s) = (1 - ε) * a * exp (g * s) := by
    rw [one_div, ← div_eq_inv_mul, eq_div_iff hs.ne', sub_mul]
    constructor
    · intro h
      have hg : g * s = f * s + log (ε / (1 - ε) * (b / a)) := by linarith
      rw [hg, exp_add, exp_log hc, hkey]
      field_simp
    · intro h
      have he : exp (g * s) = exp (f * s + log (ε / (1 - ε) * (b / a))) := by
        rw [exp_add, exp_log hc, hkey, h]
        field_simp
      have := exp_injective he
      linarith
  rw [hL, hR]

/-- **Proposition 1 (closed-form fitness).** For `ε` with `0 < ε < 1`, `0 < θ`, a mutation tree
`T`, a permutation `μ` of the nodes, abundances `a` with `0 < a k` for every `k` and fitnesses
`F` with `F 0 = 1`: every node `i ≠ 0` has two-clone share
`twoCloneShare ε (F i) (F (T.parent i)) (samplingTime n θ - eventTime θ μ i)` (Eq. (11) from
`i`'s mean-spacing event time to the sampling time, Eq. (7)) equal to the observed share
`a i / (a i + a (T.parent i))` (Eq. (9)) iff `F = fitness ε θ T μ a` (Eq. (8)).

Source: Skums, Tsyvina and Zelikovsky, Bioinformatics 35 (2019) i398–i407, Proposition 1. -/
theorem twoCloneShare_eq_iff_eq_fitness {ε θ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hθ : 0 < θ)
    (T : MutationTree n) (μ : Equiv.Perm (Fin (n + 1))) {a F : Fin (n + 1) → ℝ}
    (ha : ∀ k, 0 < a k) (hF0 : F 0 = 1) :
    (∀ i, i ≠ 0 → twoCloneShare ε (F i) (F (T.parent i)) (samplingTime n θ - eventTime θ μ i) =
      a i / (a i + a (T.parent i))) ↔ F = fitness ε θ T μ a := by
  have hs := one_div_samplingTime_sub_eventTime (n := n) hθ μ
  constructor
  · intro h
    refine eq_fitness T μ hF0 fun i hi => ?_
    have := (twoCloneShare_eq_div_iff hε0 hε1 (samplingTime_sub_eventTime_pos hθ μ i) (ha i)
      (ha (T.parent i))).1 (h i hi)
    rw [this, hs]
    ring
  · rintro rfl i hi
    rw [twoCloneShare_eq_div_iff hε0 hε1 (samplingTime_sub_eventTime_pos hθ μ i) (ha i)
      (ha (T.parent i)), hs, fitness_parent_sub ε θ T μ a hi]
    ring

/-! ## Abundance likelihood and the share conditions (Eq. (9)) -/

/-- For a finite clone type, counts `a` and abundances `x`, the multinomial mass of the counts at
their own total is `multinomialReal (∑ k, a k) x a = Nat.multinomial univ a * ∏ k, x k ^ a k`. -/
private theorem multinomialReal_sum_self {ι : Type*} [Fintype ι] (a : ι → ℕ) (x : ι → ℝ) :
    multinomialReal (∑ k, a k) x a = (Nat.multinomial univ a : ℝ) * ∏ k, x k ^ a k := by
  rw [multinomialReal, ite_eq_left rfl]

/-- **Maximum of the abundance likelihood.** For a finite clone type, counts `a` with
`0 < ∑ k, a k` and abundances `x` with `0 ≤ x k` for every `k` and `∑ k, x k = 1`, the
multinomial mass of the counts satisfies `multinomialReal (∑ k, a k) x a ≤
multinomialReal (∑ k, a k) (fun k => a k / ∑ l, a l) a`.

Source: Skums, Tsyvina and Zelikovsky, Bioinformatics 35 (2019) i398–i407, proof of Proposition 1
(derived: the source writes `x_i = a_i`). -/
theorem multinomialReal_le_div_sum {ι : Type*} [Fintype ι] (a : ι → ℕ) (ha : 0 < ∑ k, a k)
    {x : ι → ℝ} (hx0 : ∀ k, 0 ≤ x k) (hx1 : ∑ k, x k = 1) :
    multinomialReal (∑ k, a k) x a ≤
      multinomialReal (∑ k, a k) (fun k => (a k : ℝ) / ∑ l, (a l : ℝ)) a := by
  have hpos : 0 < ∑ l, (a l : ℝ) := by exact_mod_cast ha
  have h := Convexity.StdSimplex.prod_rpow_le_prod_rpow_normalizeWeights
    (a := fun k => (a k : ℝ)) (fun _ => Nat.cast_nonneg _) hx0 hx1
  simp only [Real.rpow_natCast, Convexity.StdSimplex.normalizeWeights_of_pos hpos] at h
  rw [multinomialReal_sum_self, multinomialReal_sum_self]
  exact mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)

/-- **The share conditions (Eq. (9)).** For a mutation tree `T`, abundances `a` and `x` with
`0 < a k` and `0 < x k` for every `k` and `∑ k, x k = 1`: every node `i ≠ 0` has
`x i / (x i + x (T.parent i)) = a i / (a i + a (T.parent i))` iff
`x = fun k => a k / ∑ l, a l`.

Source: Skums, Tsyvina and Zelikovsky, Bioinformatics 35 (2019) i398–i407, Eq. (9). -/
theorem share_eq_iff_eq_div_sum (T : MutationTree n) {a x : Fin (n + 1) → ℝ}
    (ha : ∀ k, 0 < a k) (hx : ∀ k, 0 < x k) (h1 : ∑ k, x k = 1) :
    (∀ i, i ≠ 0 → x i / (x i + x (T.parent i)) = a i / (a i + a (T.parent i))) ↔
      x = fun k => a k / ∑ l, a l := by
  have hS : 0 < ∑ l, a l := sum_pos (fun l _ => ha l) univ_nonempty
  constructor
  · intro h
    have hcross : ∀ i, i ≠ 0 → x i * a (T.parent i) = a i * x (T.parent i) := by
      intro i hi
      have := h i hi
      rw [div_eq_div_iff (add_pos (hx i) (hx _)).ne' (add_pos (ha i) (ha _)).ne'] at this
      linarith
    have key : ∀ k i, T.parent^[k] i = 0 → x i * a 0 = a i * x 0 := by
      intro k
      induction k with
      | zero =>
        intro i hi
        rw [Function.iterate_zero_apply] at hi
        rw [hi]
        ring
      | succ k ih =>
        intro i hi
        by_cases hi0 : i = 0
        · rw [hi0]
          ring
        · have hp := ih (T.parent i) (by rwa [← Function.iterate_succ_apply])
          have hc := hcross i hi0
          apply mul_right_cancel₀ (ha (T.parent i)).ne'
          linear_combination a 0 * hc + a i * hp
    have hall : ∀ k, x k * a 0 = a k * x 0 := fun k => key n k (iterate_parent_eq_zero T k)
    have hsum : a 0 = (∑ l, a l) * x 0 := by
      have := sum_congr rfl fun k (_ : k ∈ univ) => hall k
      rw [← sum_mul, ← sum_mul, h1, one_mul] at this
      exact this
    funext k
    rw [eq_div_iff hS.ne']
    apply mul_right_cancel₀ (hx 0).ne'
    linear_combination hall k - x k * hsum
  · rintro rfl i _
    rw [← add_div, div_div_div_cancel_right₀ hS.ne']

/-! ## Rate and time likelihoods -/

section RateTime

open ProbabilityTheory MeasureTheory

variable {ι : Type*} [Fintype ι]

/-- **Rate likelihood.** For a finite index type, `θ, ν : ℝ` and rates `Θ`, the product
`∏ j, gaussianPDFReal θ (ν ^ 2).toNNReal (Θ j)` of Mathlib's Gaussian density function with mean
`θ` and variance parameter `(ν ^ 2).toNNReal` at the rates.

Source: Skums, Tsyvina and Zelikovsky, Bioinformatics 35 (2019) i398–i407, Eq. (4). -/
noncomputable def rateLikelihood (θ ν : ℝ) (Θ : ι → ℝ) : ℝ :=
  ∏ j, gaussianPDFReal θ (ν ^ 2).toNNReal (Θ j)

/-- For `m : ℝ`, a variance `v : ℝ≥0` and `x : ℝ`,
`gaussianPDFReal m v x ≤ gaussianPDFReal m v m`. -/
private theorem gaussianPDFReal_le_self (m : ℝ) (v : NNReal) (x : ℝ) :
    gaussianPDFReal m v x ≤ gaussianPDFReal m v m := by
  rw [gaussianPDFReal, gaussianPDFReal, sub_self]
  refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) (inv_nonneg.2 (sqrt_nonneg _))
  have h : 0 ≤ (x - m) ^ 2 / (2 * (v : ℝ)) := by positivity
  rw [neg_div, neg_div]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, neg_zero]
  linarith

/-- For a finite index type, `θ, ν : ℝ` and rates `Θ`, `0 ≤ rateLikelihood θ ν Θ`. -/
theorem rateLikelihood_nonneg (θ ν : ℝ) (Θ : ι → ℝ) : 0 ≤ rateLikelihood θ ν Θ :=
  Finset.prod_nonneg fun _ _ => gaussianPDFReal_nonneg _ _ _

/-- **Maximum of the rate likelihood.** For a finite index type, `θ, ν : ℝ` and rates `Θ`,
`rateLikelihood θ ν Θ ≤ rateLikelihood θ ν fun _ : ι => θ`.

Source: Skums, Tsyvina and Zelikovsky, Bioinformatics 35 (2019) i398–i407, proof of
Proposition 1. -/
theorem rateLikelihood_le (θ ν : ℝ) (Θ : ι → ℝ) :
    rateLikelihood θ ν Θ ≤ rateLikelihood θ ν fun _ : ι => θ :=
  Finset.prod_le_prod₀ (fun _ _ => gaussianPDFReal_nonneg _ _ _) fun _ _ =>
    gaussianPDFReal_le_self _ _ _

/-- **Time likelihood.** For a finite index type, rates `Θ` and inter-event spacings `d : ι → ℕ`,
the product over `j` of the probability `(poissonMeasure (1 / Θ j).toNNReal).real {d j}` that a
Poisson variable with mean `(1 / Θ j).toNNReal` equals `d j`.

Source: Skums, Tsyvina and Zelikovsky, Bioinformatics 35 (2019) i398–i407, Eq. (4) (derived:
integer spacings). -/
noncomputable def timeLikelihood (Θ : ι → ℝ) (d : ι → ℕ) : ℝ :=
  ∏ j, (poissonMeasure (1 / Θ j).toNNReal).real {d j}

/-- For a finite index type, rates `Θ` and spacings `d`, `0 ≤ timeLikelihood Θ d`. -/
theorem timeLikelihood_nonneg (Θ : ι → ℝ) (d : ι → ℕ) : 0 ≤ timeLikelihood Θ d :=
  Finset.prod_nonneg fun _ _ => measureReal_nonneg

/-- For a mean `r : ℝ≥0` and `k : ℕ`, the Poisson probabilities satisfy
`P{k + 1} = P{k} * (r / (k + 1))`. -/
private theorem poisson_succ (r : NNReal) (k : ℕ) :
    (poissonMeasure r).real {k + 1} = (poissonMeasure r).real {k} * ((r : ℝ) / (k + 1)) := by
  rw [poissonMeasure_real_singleton, poissonMeasure_real_singleton, pow_succ, Nat.factorial_succ]
  push_cast
  field_simp

/-- **Mode of the Poisson distribution.** For a mean `r : ℝ≥0` and `k : ℕ`, the Poisson
probability of `k` is at most that of `⌊r⌋₊`:
`(poissonMeasure r).real {k} ≤ (poissonMeasure r).real {⌊(r : ℝ)⌋₊}`. -/
private theorem poissonMeasure_real_le_floor (r : NNReal) (k : ℕ) :
    (poissonMeasure r).real {k} ≤ (poissonMeasure r).real {⌊(r : ℝ)⌋₊} := by
  set m := ⌊(r : ℝ)⌋₊ with hmdef
  have hm : (m : ℝ) ≤ r := Nat.floor_le r.2
  have hm1 : (r : ℝ) < m + 1 := Nat.lt_floor_add_one _
  have hnn : ∀ j, 0 ≤ (poissonMeasure r).real {j} := fun _ => measureReal_nonneg
  rcases le_total k m with hk | hk
  · have up : ∀ d, d ≤ m → (poissonMeasure r).real {m - d} ≤ (poissonMeasure r).real {m} := by
      intro d
      induction d with
      | zero => intro _; simp
      | succ d ih =>
        intro hd
        refine le_trans ?_ (ih (by omega))
        have hsub : m - d = (m - (d + 1)) + 1 := by omega
        rw [hsub, poisson_succ]
        have hle : ((m - (d + 1) : ℕ) : ℝ) + 1 ≤ r := by
          have : ((m - (d + 1) : ℕ) : ℝ) + 1 ≤ m := by
            exact_mod_cast (by omega : m - (d + 1) + 1 ≤ m)
          linarith
        have hr : 1 ≤ (r : ℝ) / ((m - (d + 1) : ℕ) + 1) := by
          rw [le_div_iff₀ (by positivity)]
          linarith
        exact le_mul_of_one_le_right (hnn _) hr
    have := up (m - k) (Nat.sub_le _ _)
    rwa [Nat.sub_sub_self hk] at this
  · induction k, hk using Nat.le_induction with
    | base => exact le_rfl
    | succ k hk ih =>
      refine le_trans ?_ ih
      rw [poisson_succ]
      have hmk : (m : ℝ) ≤ k := by exact_mod_cast hk
      have hr : (r : ℝ) / (k + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]
        linarith
      exact mul_le_of_le_one_right (hnn k) hr

/-- **Maximum of the time likelihood.** For a finite index type, rates `Θ` and spacings `d`,
`timeLikelihood Θ d ≤ timeLikelihood Θ fun j => ⌊((1 / Θ j).toNNReal : ℝ)⌋₊`. -/
theorem timeLikelihood_le (Θ : ι → ℝ) (d : ι → ℕ) :
    timeLikelihood Θ d ≤ timeLikelihood Θ fun j => ⌊((1 / Θ j).toNNReal : ℝ)⌋₊ :=
  Finset.prod_le_prod₀ (fun _ _ => measureReal_nonneg) fun _ _ => poissonMeasure_real_le_floor _ _

/-- **Integer mean spacings maximize the time likelihood.** For a finite index type, rates `Θ`
and `m : ι → ℕ` with `1 / Θ j = m j` for every `j`, and spacings `d`,
`timeLikelihood Θ d ≤ timeLikelihood Θ m`.

Source: Skums, Tsyvina and Zelikovsky, Bioinformatics 35 (2019) i398–i407, proof of Proposition 1
(derived correction). -/
theorem timeLikelihood_le_of_inv_eq (Θ : ι → ℝ) {m : ι → ℕ} (hm : ∀ j, 1 / Θ j = m j)
    (d : ι → ℕ) : timeLikelihood Θ d ≤ timeLikelihood Θ m := by
  have hfl : (fun j => ⌊((1 / Θ j).toNNReal : ℝ)⌋₊) = m := by
    funext j
    rw [hm j, Real.coe_toNNReal _ (Nat.cast_nonneg _), Nat.floor_natCast]
  have h := timeLikelihood_le Θ d
  rwa [hfl] at h

end RateTime

/-! ## The piecewise trajectory (Eqs. (2)–(3)), the likelihoods (Eqs. (4) and (6)) and the
mutation log-likelihood (Eq. (13)) -/

section Trajectory

/-- **One mutation event.** For a mutation tree `T`, fitnesses `F`, `ε : ℝ`, event times `t`, a
state-time pair `xs = (x, s)` and a node `e`: the pair of
`birth ε e (T.parent e) (flow F (t e - s) x)` and the time `t e`.

Source: Skums, Tsyvina and Zelikovsky, Bioinformatics 35 (2019) i398–i407, Eqs. (2)–(3). -/
noncomputable def step (T : MutationTree n) (F : Fin (n + 1) → ℝ) (ε : ℝ) (t : Fin (n + 1) → ℝ)
    (xs : (Fin (n + 1) → ℝ) × ℝ) (e : Fin (n + 1)) : (Fin (n + 1) → ℝ) × ℝ :=
  (birth ε e (T.parent e) (flow F (t e - xs.2) xs.1), t e)

/-- **Events in turn.** For a mutation tree `T`, fitnesses `F`, `ε : ℝ`, event times `t`, a list
`L` of nodes and a state-time pair `xs`, the pair `L.foldl (step T F ε t) xs` reached from `xs`
by `step` at the events of `L` in turn. -/
noncomputable def run (T : MutationTree n) (F : Fin (n + 1) → ℝ) (ε : ℝ) (t : Fin (n + 1) → ℝ)
    (L : List (Fin (n + 1))) (xs : (Fin (n + 1) → ℝ) × ℝ) : (Fin (n + 1) → ℝ) × ℝ :=
  L.foldl (step T F ε t) xs

/-- **State at the sampling time.** For a mutation tree `T`, fitnesses `F`, `ε : ℝ`, event times
`t`, a sampling time `τ`, a list `L` of nodes and a state-time pair `xs`, the state
`flow F (τ - u) y`, where `(y, u) = run T F ε t L xs`.

Source: Skums, Tsyvina and Zelikovsky, Bioinformatics 35 (2019) i398–i407, Eqs. (2)–(3). -/
noncomputable def sampledState (T : MutationTree n) (F : Fin (n + 1) → ℝ) (ε : ℝ)
    (t : Fin (n + 1) → ℝ) (τ : ℝ) (L : List (Fin (n + 1))) (xs : (Fin (n + 1) → ℝ) × ℝ) :
    Fin (n + 1) → ℝ :=
  flow F (τ - (run T F ε t L xs).2) (run T F ε t L xs).1

/-- **Mutation likelihood (the third factor of Eq. (4)).** For a mutation tree `T`, fitnesses
`F`, `ε : ℝ`, event times `t`, a list `L` of nodes and a state-time pair `xs`, the product over
the events `e` of `L`, in turn, of `flow F (t e - s) x (T.parent e)`, where `(x, s)` is the pair
reached from `xs` by `step` at the events of `L` before `e`.

Source: Skums, Tsyvina and Zelikovsky, Bioinformatics 35 (2019) i398–i407, Eq. (4). -/
noncomputable def mutationLikelihood (T : MutationTree n) (F : Fin (n + 1) → ℝ) (ε : ℝ)
    (t : Fin (n + 1) → ℝ) : List (Fin (n + 1)) → (Fin (n + 1) → ℝ) × ℝ → ℝ
  | [], _ => 1
  | e :: L, xs =>
    flow F (t e - xs.2) xs.1 (T.parent e) * mutationLikelihood T F ε t L (step T F ε t xs e)

/-- **Mutation log-likelihood (Eq. (13)).** For a mutation tree `T`, fitnesses `F`, `ε : ℝ`,
event times `t`, a list `L` of nodes and a state-time pair `xs`, the sum over the events `e` of
`L`, in turn, of `log (flow F (t e - s) x (T.parent e))`, where `(x, s)` is the pair reached
from `xs` by `step` at the events of `L` before `e`.

Source: Skums, Tsyvina and Zelikovsky, Bioinformatics 35 (2019) i398–i407, Eq. (13). -/
noncomputable def mutationLogLik (T : MutationTree n) (F : Fin (n + 1) → ℝ) (ε : ℝ)
    (t : Fin (n + 1) → ℝ) : List (Fin (n + 1)) → (Fin (n + 1) → ℝ) × ℝ → ℝ
  | [], _ => 0
  | e :: L, xs =>
    log (flow F (t e - xs.2) xs.1 (T.parent e)) + mutationLogLik T F ε t L (step T F ε t xs e)

variable (T : MutationTree n) (F : Fin (n + 1) → ℝ) (t : Fin (n + 1) → ℝ)

/-- For a mutation tree `T`, fitnesses `F`, `ε : ℝ`, event times `t`, a sampling time `τ`, lists
`L₁`, `L₂` of nodes, a node `e` and a state-time pair `xs`,
`sampledState T F ε t τ (L₁ ++ e :: L₂) xs` equals
`sampledState T F ε t τ L₂ (step T F ε t (run T F ε t L₁ xs) e)`. -/
theorem sampledState_append_cons (ε τ : ℝ) (L₁ L₂ : List (Fin (n + 1))) (e : Fin (n + 1))
    (xs : (Fin (n + 1) → ℝ) × ℝ) :
    sampledState T F ε t τ (L₁ ++ e :: L₂) xs =
      sampledState T F ε t τ L₂ (step T F ε t (run T F ε t L₁ xs) e) := by
  simp [sampledState, run, List.foldl_append]

/-- **Logarithm of the mutation likelihood.** For a mutation tree `T`, fitnesses `F`, `ε : ℝ`,
event times `t`, a list `L` and a state-time pair `xs` with
`mutationLikelihood T F ε t L xs ≠ 0`,
`log (mutationLikelihood T F ε t L xs) = mutationLogLik T F ε t L xs`. -/
theorem log_mutationLikelihood (ε : ℝ) (L : List (Fin (n + 1))) (xs : (Fin (n + 1) → ℝ) × ℝ)
    (h : mutationLikelihood T F ε t L xs ≠ 0) :
    log (mutationLikelihood T F ε t L xs) = mutationLogLik T F ε t L xs := by
  induction L generalizing xs with
  | nil => simp [mutationLikelihood, mutationLogLik]
  | cons e L ih =>
    rw [mutationLikelihood] at h ⊢
    rw [mutationLogLik, log_mul (left_ne_zero_of_mul h) (right_ne_zero_of_mul h),
      ih _ (right_ne_zero_of_mul h)]

/-- **Nonnegative states stay nonnegative.** For a mutation tree `T`, fitnesses `F`, `ε` with
`0 ≤ ε ≤ 1`, event times `t`, a list `L`, a state `x` with `0 ≤ x k` for every `k` and a time
`s`, every entry of `(run T F ε t L (x, s)).1` is nonnegative. -/
theorem run_nonneg {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (L : List (Fin (n + 1)))
    {x : Fin (n + 1) → ℝ} (hx : ∀ k, 0 ≤ x k) (s : ℝ) (k : Fin (n + 1)) :
    0 ≤ (run T F ε t L (x, s)).1 k := by
  induction L generalizing x s with
  | nil => exact hx k
  | cons e L ih =>
    exact ih (fun m => birth_nonneg hε0 hε1 _ _ (flow_nonneg hx _) m) (t e)

/-- **Clones born before stay present.** For a mutation tree `T`, fitnesses `F`, `ε` with
`0 ≤ ε < 1`, event times `t`, a list `L`, a state `x` with `0 ≤ x m` for every `m`, a time `s`
and a node `k ∉ L` with `0 < x k`, `0 < (run T F ε t L (x, s)).1 k`. -/
theorem run_pos {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) (L : List (Fin (n + 1)))
    {x : Fin (n + 1) → ℝ} (hx : ∀ m, 0 ≤ x m) (s : ℝ) {k : Fin (n + 1)} (hkL : k ∉ L)
    (hk : 0 < x k) : 0 < (run T F ε t L (x, s)).1 k := by
  induction L generalizing x s with
  | nil => exact hk
  | cons e L ih =>
    have hke : k ≠ e := fun h => hkL (h ▸ List.mem_cons_self)
    refine ih (fun m => birth_nonneg hε0 hε1.le _ _ (flow_nonneg hx _) m) (t e)
      (fun h => hkL (List.mem_cons_of_mem _ h)) ?_
    rw [birth_of_ne ε hke]
    refine mul_pos ?_ (flow_pos hx hk _)
    split_ifs <;> linarith

/-- **The mutation log-likelihood is at most `0`.** For a mutation tree `T`, fitnesses `F`, `ε`
with `0 ≤ ε ≤ 1`, event times `t`, a list `L`, a state `x` with `0 ≤ x k` for every `k` and a
time `s`, `mutationLogLik T F ε t L (x, s) ≤ 0`. -/
theorem mutationLogLik_nonpos {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (L : List (Fin (n + 1)))
    {x : Fin (n + 1) → ℝ} (hx : ∀ k, 0 ≤ x k) (s : ℝ) : mutationLogLik T F ε t L (x, s) ≤ 0 := by
  induction L generalizing x s with
  | nil => simp [mutationLogLik]
  | cons e L ih =>
    rw [mutationLogLik]
    have h1 := log_nonpos (flow_nonneg (F := F) hx (t e - s) (T.parent e))
      (flow_le_one (F := F) hx (t e - s) (T.parent e))
    have h2 := ih (x := birth ε e (T.parent e) (flow F (t e - s) x))
      (fun m => birth_nonneg hε0 hε1 _ _ (flow_nonneg hx _) m) (t e)
    exact add_nonpos h1 h2

/-- **Exact ratios at sampling.** For a mutation tree `T`, fitnesses `F`, `ε` with `0 ≤ ε < 1`,
event times `t`, a sampling time `τ`, a list `L`, a state `x` with `0 ≤ x m` for every `m`, a
time `s` and nodes `k, l ∉ L` with `0 < x k` and `0 < x l`, the state
`y = sampledState T F ε t τ L (x, s)` has
`y k / y l = x k / x l * exp ((F k - F l) * (τ - s)) * ((1 - ε) ^ c k / (1 - ε) ^ c l)`, where
`c j = L.countP (fun e => T.parent e = j)` counts the events of `L` born from `j`.

Source: Skums, Tsyvina and Zelikovsky, Bioinformatics 35 (2019) i398–i407, proof of Proposition 1
(derived: with the jumps). -/
theorem sampledState_div {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) (τ : ℝ) (L : List (Fin (n + 1)))
    {x : Fin (n + 1) → ℝ} (hx : ∀ m, 0 ≤ x m) (s : ℝ) {k l : Fin (n + 1)} (hk : 0 < x k)
    (hl : 0 < x l) (hkL : k ∉ L) (hlL : l ∉ L) :
    sampledState T F ε t τ L (x, s) k / sampledState T F ε t τ L (x, s) l =
      x k / x l * exp ((F k - F l) * (τ - s)) *
        ((1 - ε) ^ L.countP (fun e => T.parent e = k) /
          (1 - ε) ^ L.countP (fun e => T.parent e = l)) := by
  induction L generalizing x s with
  | nil =>
    simp only [List.countP_nil, pow_zero, div_one, mul_one]
    exact flow_div hx hk hl _
  | cons e L ih =>
    have hke : k ≠ e := fun h => hkL (h ▸ List.mem_cons_self)
    have hle : l ≠ e := fun h => hlL (h ▸ List.mem_cons_self)
    have hkL' : k ∉ L := fun h => hkL (List.mem_cons_of_mem _ h)
    have hlL' : l ∉ L := fun h => hlL (List.mem_cons_of_mem _ h)
    have h1ε : 0 < 1 - ε := sub_pos.2 hε1
    have hf0 := flow_nonneg (F := F) hx (t e - s)
    have hfk := flow_pos (F := F) hx hk (t e - s)
    have hfl := flow_pos (F := F) hx hl (t e - s)
    have hb : ∀ m, 0 < (if T.parent e = m then 1 - ε else (1 : ℝ)) := fun m => by
      split_ifs <;> linarith
    have hy0 := fun m => birth_nonneg hε0 hε1.le e (T.parent e) hf0 m
    have hyk := birth_of_ne ε hke (q := T.parent e) (flow F (t e - s) x)
    have hyl := birth_of_ne ε hle (q := T.parent e) (flow F (t e - s) x)
    have hyk0 : 0 < birth ε e (T.parent e) (flow F (t e - s) x) k := by
      rw [hyk]
      exact mul_pos (hb k) hfk
    have hyl0 : 0 < birth ε e (T.parent e) (flow F (t e - s) x) l := by
      rw [hyl]
      exact mul_pos (hb l) hfl
    have hih := ih hy0 (t e) hyk0 hyl0 hkL' hlL'
    have hsplit : sampledState T F ε t τ (e :: L) (x, s) =
        sampledState T F ε t τ L (birth ε e (T.parent e) (flow F (t e - s) x), t e) := rfl
    have hfd := flow_div (F := F) hx hk hl (t e - s)
    have hexp : exp ((F k - F l) * (τ - s)) =
        exp ((F k - F l) * (t e - s)) * exp ((F k - F l) * (τ - t e)) := by
      rw [← exp_add]
      ring_nf
    rw [hsplit, hih, hyk, hyl, List.countP_cons, List.countP_cons, hexp, pow_add, pow_add]
    have hfk' := hfk.ne'
    have hfl' := hfl.ne'
    have hxl := hl.ne'
    have hpow : ∀ j : ℕ, (1 - ε) ^ j ≠ 0 := fun j => (pow_pos h1ε j).ne'
    rw [mul_div_mul_comm (if T.parent e = k then 1 - ε else 1), hfd]
    simp only [decide_eq_true_eq]
    split_ifs <;> field_simp

/-- **Inverting a pair share.** For `0 < u`, `0 < v`, `0 < a`, `0 < b`, `0 < c`, `0 < d` and
`D : ℝ` with `u / v = c * exp (D * d)`: `u / (u + v) = a / (a + b)` iff
`-D = 1 / d * log (c * (b / a))`. -/
private theorem div_add_eq_div_iff_of_div_eq {u v a b c d D : ℝ} (hu : 0 < u) (hv : 0 < v)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (h : u / v = c * exp (D * d)) :
    u / (u + v) = a / (a + b) ↔ -D = 1 / d * log (c * (b / a)) := by
  have hcb : 0 < c * (b / a) := mul_pos hc (div_pos hb ha)
  have hL : u / (u + v) = a / (a + b) ↔ c * exp (D * d) * b = a := by
    rw [div_eq_div_iff (add_pos hu hv).ne' (add_pos ha hb).ne', ← h, div_mul_eq_mul_div,
      div_eq_iff hv.ne']
    constructor <;> intro h' <;> linear_combination h'
  have hR : -D = 1 / d * log (c * (b / a)) ↔ c * exp (D * d) * b = a := by
    rw [one_div, ← div_eq_inv_mul, eq_div_iff hd.ne']
    constructor
    · intro h'
      have hD : D * d = -log (c * (b / a)) := by
        rw [← h']
        ring
      rw [hD, exp_neg, exp_log hcb]
      field_simp
    · intro h'
      have he : exp (D * d) = exp (-log (c * (b / a))) := by
        rw [exp_neg, exp_log hcb]
        apply eq_inv_of_mul_eq_one_left
        calc exp (D * d) * (c * (b / a)) = c * exp (D * d) * b / a := by ring
          _ = 1 := by rw [h', div_self ha.ne']
      rw [neg_mul, exp_injective he, neg_neg]
  rw [hL, hR]

/-- **Entries of the sampled state are positive.** For a mutation tree `T`, fitnesses `F`, `ε`
with `0 ≤ ε < 1`, event times `t`, a sampling time `τ`, a list `L`, a state `x` with `0 ≤ x m`
for every `m`, a time `s` and a node `k ∉ L` with `0 < x k`,
`0 < sampledState T F ε t τ L (x, s) k`. -/
theorem sampledState_pos {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) (τ : ℝ) (L : List (Fin (n + 1)))
    {x : Fin (n + 1) → ℝ} (hx : ∀ m, 0 ≤ x m) (s : ℝ) {k : Fin (n + 1)} (hkL : k ∉ L)
    (hk : 0 < x k) : 0 < sampledState T F ε t τ L (x, s) k :=
  flow_pos (run_nonneg T F t hε0 hε1.le L hx s) (run_pos T F t hε0 hε1 L hx s hkL hk) _

/-- **Exact share equation for one clone (Eqs. (9)–(12) without approximation).** For a mutation
tree `T`, fitnesses `F`, `ε` with `0 < ε < 1`, event times `t`, a sampling time `τ`, a list `L`
of later events, a state-time pair `xs` with `0 ≤ xs.1 k` for every `k`, a node `i ≠ 0` with
`i ∉ L`, `T.parent i ∉ L`, `0 < xs.1 (T.parent i)` and `t i < τ`, and `0 < a`, `0 < b`: the
state `y = sampledState T F ε t τ L (step T F ε t xs i)` has
`y i / (y i + y (T.parent i)) = a / (a + b)` iff `F (T.parent i) - F i` equals
`1 / (τ - t i) * log (ε / (1 - ε) * ((1 - ε) ^ c i / (1 - ε) ^ c (T.parent i)) * (b / a))`,
where `c j = L.countP (fun e => T.parent e = j)` counts the events of `L` born from `j`.

Source: Skums, Tsyvina and Zelikovsky, Bioinformatics 35 (2019) i398–i407, Eqs. (9)–(12)
(derived: with the jumps). -/
theorem share_sampledState_step_eq_div_iff {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) {τ : ℝ}
    {L : List (Fin (n + 1))} {xs : (Fin (n + 1) → ℝ) × ℝ} (hw : ∀ k, 0 ≤ xs.1 k)
    {i : Fin (n + 1)} (hi : i ≠ 0) (hiL : i ∉ L) (hqL : T.parent i ∉ L)
    (hq : 0 < xs.1 (T.parent i)) (hτ : t i < τ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    sampledState T F ε t τ L (step T F ε t xs i) i /
        (sampledState T F ε t τ L (step T F ε t xs i) i +
          sampledState T F ε t τ L (step T F ε t xs i) (T.parent i)) = a / (a + b) ↔
      F (T.parent i) - F i = 1 / (τ - t i) *
        log (ε / (1 - ε) * ((1 - ε) ^ L.countP (fun e => T.parent e = i) /
          (1 - ε) ^ L.countP (fun e => T.parent e = T.parent i)) * (b / a)) := by
  have hiq : i ≠ T.parent i := (parent_ne_self T hi).symm
  have h1ε : 0 < 1 - ε := sub_pos.2 hε1
  have hf0 := flow_nonneg (F := F) hw (t i - xs.2)
  have hfq := flow_pos (F := F) hw hq (t i - xs.2)
  have hz0 := birth_nonneg hε0.le hε1.le i (T.parent i) hf0
  have hzi := birth_self ε i (T.parent i) (flow F (t i - xs.2) xs.1)
  have hzq := birth_parent ε hiq (flow F (t i - xs.2) xs.1)
  have hzi0 : 0 < birth ε i (T.parent i) (flow F (t i - xs.2) xs.1) i := by
    rw [hzi]
    exact mul_pos hε0 hfq
  have hzq0 : 0 < birth ε i (T.parent i) (flow F (t i - xs.2) xs.1) (T.parent i) := by
    rw [hzq]
    exact mul_pos h1ε hfq
  have hstep : step T F ε t xs i = (birth ε i (T.parent i) (flow F (t i - xs.2) xs.1), t i) :=
    rfl
  rw [hstep]
  have hratio := sampledState_div T F t hε0.le hε1 τ L hz0 (t i) hzi0 hzq0 hiL hqL
  have hyi := sampledState_pos T F t hε0.le hε1 τ L hz0 (t i) hiL hzi0
  have hyq := sampledState_pos T F t hε0.le hε1 τ L hz0 (t i) hqL hzq0
  have hzz : birth ε i (T.parent i) (flow F (t i - xs.2) xs.1) i /
      birth ε i (T.parent i) (flow F (t i - xs.2) xs.1) (T.parent i) = ε / (1 - ε) := by
    rw [hzi, hzq]
    field_simp
  rw [hzz] at hratio
  have hK : 0 < (1 - ε) ^ L.countP (fun e => T.parent e = i) /
      (1 - ε) ^ L.countP (fun e => T.parent e = T.parent i) :=
    div_pos (pow_pos h1ε _) (pow_pos h1ε _)
  have h' := hratio.trans (mul_right_comm _ _ _)
  rw [div_add_eq_div_iff_of_div_eq hyi hyq ha hb (mul_pos (div_pos hε0 h1ε) hK)
    (sub_pos.2 hτ) h', neg_sub]

/-- **The two-clone formula is exact without later births from the pair (Eq. (11)).** For a
mutation tree `T`, fitnesses `F`, `ε` with `0 < ε < 1`, event times `t`, a sampling time `τ`, a
list `L` of later events, a state-time pair `xs` with `0 ≤ xs.1 k` for every `k`, and a node
`i ≠ 0` with `i ∉ L`, `T.parent i ∉ L`, `0 < xs.1 (T.parent i)` and no event of `L` born from `i`
or from `T.parent i`: the state `y = sampledState T F ε t τ L (step T F ε t xs i)` has
`y i / (y i + y (T.parent i)) = twoCloneShare ε (F i) (F (T.parent i)) (τ - t i)`.

Source: Skums, Tsyvina and Zelikovsky, Bioinformatics 35 (2019) i398–i407, Eq. (11) (derived). -/
theorem share_sampledState_step_eq_twoCloneShare {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (τ : ℝ)
    {L : List (Fin (n + 1))} {xs : (Fin (n + 1) → ℝ) × ℝ} (hw : ∀ k, 0 ≤ xs.1 k)
    {i : Fin (n + 1)} (hi : i ≠ 0) (hiL : i ∉ L) (hqL : T.parent i ∉ L)
    (hq : 0 < xs.1 (T.parent i)) (hci : L.countP (fun e => T.parent e = i) = 0)
    (hcq : L.countP (fun e => T.parent e = T.parent i) = 0) :
    sampledState T F ε t τ L (step T F ε t xs i) i /
        (sampledState T F ε t τ L (step T F ε t xs i) i +
          sampledState T F ε t τ L (step T F ε t xs i) (T.parent i)) =
      twoCloneShare ε (F i) (F (T.parent i)) (τ - t i) := by
  have hiq : i ≠ T.parent i := (parent_ne_self T hi).symm
  have h1ε : 0 < 1 - ε := sub_pos.2 hε1
  have hf0 := flow_nonneg (F := F) hw (t i - xs.2)
  have hfq := flow_pos (F := F) hw hq (t i - xs.2)
  have hz0 := birth_nonneg hε0.le hε1.le i (T.parent i) hf0
  have hzi := birth_self ε i (T.parent i) (flow F (t i - xs.2) xs.1)
  have hzq := birth_parent ε hiq (flow F (t i - xs.2) xs.1)
  have hzi0 : 0 < birth ε i (T.parent i) (flow F (t i - xs.2) xs.1) i := by
    rw [hzi]
    exact mul_pos hε0 hfq
  have hzq0 : 0 < birth ε i (T.parent i) (flow F (t i - xs.2) xs.1) (T.parent i) := by
    rw [hzq]
    exact mul_pos h1ε hfq
  have hstep : step T F ε t xs i = (birth ε i (T.parent i) (flow F (t i - xs.2) xs.1), t i) :=
    rfl
  rw [hstep]
  have hratio := sampledState_div T F t hε0.le hε1 τ L hz0 (t i) hzi0 hzq0 hiL hqL
  have hyi := sampledState_pos T F t hε0.le hε1 τ L hz0 (t i) hiL hzi0
  have hyq := sampledState_pos T F t hε0.le hε1 τ L hz0 (t i) hqL hzq0
  rw [hci, hcq, hzi, hzq] at hratio
  simp only [pow_zero, div_one, mul_one] at hratio
  rw [show (F i - F (T.parent i)) * (τ - t i) = F i * (τ - t i) - F (T.parent i) * (τ - t i) by
    ring, exp_sub, div_eq_iff hyq.ne'] at hratio
  rw [twoCloneShare, div_eq_div_iff (add_pos hyi hyq).ne'
    (add_pos (mul_pos h1ε (exp_pos _)) (mul_pos hε0 (exp_pos _))).ne', hratio]
  field_simp
  ring

/-- **Events in the order `μ`.** For a permutation `μ` of the nodes `0, …, n`, the list
`[μ.symm 1, …, μ.symm n]` of the nodes at positions `1, …, n`.

Source: Skums, Tsyvina and Zelikovsky, Bioinformatics 35 (2019) i398–i407, Section 2.3. -/
def orderedEvents (μ : Equiv.Perm (Fin (n + 1))) : List (Fin (n + 1)) :=
  List.ofFn fun m : Fin n => μ.symm m.succ

/-- For a permutation `μ` of the nodes `0, …, n`, `(orderedEvents μ).length = n`. -/
theorem length_orderedEvents (μ : Equiv.Perm (Fin (n + 1))) : (orderedEvents μ).length = n :=
  List.length_ofFn

/-- For a permutation `μ` of the nodes, `m : ℕ` and a node `k` in
`(orderedEvents μ).drop m` (an event after the first `m`), `m < μ k`. -/
theorem lt_of_mem_drop_orderedEvents {μ : Equiv.Perm (Fin (n + 1))} {m : ℕ} {k : Fin (n + 1)}
    (h : k ∈ (orderedEvents μ).drop m) : m < (μ k : ℕ) := by
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 h
  simp [orderedEvents]

/-- For a permutation `μ` of the nodes with `μ 0 = 0`, `0 ∉ orderedEvents μ`. -/
theorem zero_not_mem_orderedEvents {μ : Equiv.Perm (Fin (n + 1))} (h0 : μ 0 = 0) :
    (0 : Fin (n + 1)) ∉ orderedEvents μ := fun h => by
  have := lt_of_mem_drop_orderedEvents (m := 0) (by simpa using h)
  simp [h0] at this

/-- For a permutation `μ` of the nodes with `μ 0 = 0` and a node `i ≠ 0`, `orderedEvents μ`
splits at `i`'s position: it equals
`(orderedEvents μ).take (μ i - 1) ++ i :: (orderedEvents μ).drop (μ i)`. -/
theorem orderedEvents_split {μ : Equiv.Perm (Fin (n + 1))} (h0 : μ 0 = 0) {i : Fin (n + 1)}
    (hi : i ≠ 0) :
    orderedEvents μ =
      (orderedEvents μ).take ((μ i : ℕ) - 1) ++ i :: (orderedEvents μ).drop (μ i) := by
  have hpos : 1 ≤ (μ i : ℕ) := by
    rcases Nat.eq_zero_or_pos (μ i : ℕ) with h | h
    · exact absurd (μ.injective (Fin.ext (by rw [h, h0]; rfl))) hi
    · exact h
  have hlen : (μ i : ℕ) - 1 < (orderedEvents μ).length := by
    rw [length_orderedEvents]
    have := (μ i).isLt
    omega
  conv_lhs => rw [← List.take_append_drop ((μ i : ℕ) - 1) (orderedEvents μ)]
  rw [List.drop_eq_getElem_cons hlen, Nat.sub_add_cancel hpos]
  congr 2
  simp only [orderedEvents, List.getElem_ofFn]
  rw [Equiv.symm_apply_eq]
  exact Fin.ext (by simp; omega)

/-- **Present clones before each event.** For a mutation tree `T`, fitnesses `F`, `ε` with
`0 < ε < 1`, event times `t`, a compatible order `μ` and a time `s`: for every `k ≤ n` and every
node `j` with `μ j ≤ k`, `0 < (run T F ε t ((orderedEvents μ).take k) (Pi.single 0 1, s)).1 j`. -/
theorem run_take_pos {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) {μ : Equiv.Perm (Fin (n + 1))}
    (hμ : IsCompatibleOrder T μ) (s : ℝ) :
    ∀ k, k ≤ n → ∀ j, (μ j : ℕ) ≤ k →
      0 < (run T F ε t ((orderedEvents μ).take k) (Pi.single 0 1, s)).1 j := by
  have hδ : ∀ m, 0 ≤ (Pi.single 0 1 : Fin (n + 1) → ℝ) m := fun m => by
    by_cases hm : m = 0 <;> simp [hm]
  intro k
  induction k with
  | zero =>
    intro _ j hj
    have hj0 : j = 0 := by
      have : μ j = μ 0 := by
        rw [hμ.map_zero]
        exact Fin.ext (by simpa using hj)
      exact μ.injective this
    subst hj0
    simp [run]
  | succ k ih =>
    intro hk j hj
    have hlen : k < (orderedEvents μ).length := by
      rw [length_orderedEvents]
      omega
    have hμe : (μ (orderedEvents μ)[k] : ℕ) = k + 1 := by
      simp [orderedEvents]
    have he0 : (orderedEvents μ)[k] ≠ 0 := fun h => by
      rw [h, hμ.map_zero] at hμe
      simp at hμe
    have hrun : run T F ε t ((orderedEvents μ).take (k + 1)) (Pi.single 0 1, s) =
        step T F ε t (run T F ε t ((orderedEvents μ).take k) (Pi.single 0 1, s))
          (orderedEvents μ)[k] := by
      rw [List.take_succ_eq_append_getElem hlen]
      simp only [run, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have hp0 := run_nonneg T F t hε0.le hε1.le ((orderedEvents μ).take k) hδ s
    rw [hrun]
    simp only [step]
    by_cases hje : j = (orderedEvents μ)[k]
    · rw [hje, birth_self]
      have hlt := hμ.parent_lt _ he0
      rw [Fin.lt_def, hμe] at hlt
      exact mul_pos hε0 (flow_pos hp0 (ih (by omega) _ (by omega)) _)
    · rw [birth_of_ne ε hje]
      have hne : (μ j : ℕ) ≠ k + 1 := fun h =>
        hje (μ.injective (Fin.ext (by rw [h, hμe])))
      refine mul_pos ?_ (flow_pos hp0 (ih (by omega) j (by omega)) _)
      split_ifs <;> linarith

/-- **Later births from a clone.** For a mutation tree `T`, a permutation `μ` of the nodes and
nodes `i`, `k`, the number of events after `i`'s position (in `(orderedEvents μ).drop (μ i)`)
whose parent is `k`. -/
def laterBirths (μ : Equiv.Perm (Fin (n + 1))) (i k : Fin (n + 1)) : ℕ :=
  ((orderedEvents μ).drop (μ i)).countP fun e => T.parent e = k

/-- **Proposition 1, exact form.** For `ε` with `0 < ε < 1`, `0 < θ`, a mutation tree `T`, a
compatible order `μ`, fitnesses `F`, abundances `a` with `0 < a k` for every `k` and a node
`i ≠ 0`: start from the normal clone alone (`Pi.single 0 1` at time `0`), run the events of
`orderedEvents μ` at the mean-spacing times `eventTime θ μ` (Eqs. (2), (3) and (7)) and sample at
`samplingTime n θ`; the sampled state `y` has `y i / (y i + y (T.parent i)) =
a i / (a i + a (T.parent i))` (Eq. (9)) iff `F (T.parent i) - F i` equals
`1 / (samplingTime n θ - eventTime θ μ i) * log (ε / (1 - ε) * K * (a (T.parent i) / a i))`
with `K = (1 - ε) ^ laterBirths T μ i i / (1 - ε) ^ laterBirths T μ i (T.parent i)`; this is
Eq. (12) with the factor `K` from the births after `i`'s from `i` and from its parent.

Source: Skums, Tsyvina and Zelikovsky, Bioinformatics 35 (2019) i398–i407, Eq. (12) (derived:
with the jumps). -/
theorem orderedShare_eq_div_iff {ε θ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hθ : 0 < θ)
    {μ : Equiv.Perm (Fin (n + 1))} (hμ : IsCompatibleOrder T μ) {a : Fin (n + 1) → ℝ}
    (ha : ∀ k, 0 < a k) {i : Fin (n + 1)} (hi : i ≠ 0) :
    sampledState T F ε (eventTime θ μ) (samplingTime n θ) (orderedEvents μ) (Pi.single 0 1, 0) i /
        (sampledState T F ε (eventTime θ μ) (samplingTime n θ) (orderedEvents μ)
            (Pi.single 0 1, 0) i +
          sampledState T F ε (eventTime θ μ) (samplingTime n θ) (orderedEvents μ)
            (Pi.single 0 1, 0) (T.parent i)) = a i / (a i + a (T.parent i)) ↔
      F (T.parent i) - F i = 1 / (samplingTime n θ - eventTime θ μ i) *
        log (ε / (1 - ε) * ((1 - ε) ^ laterBirths T μ i i /
          (1 - ε) ^ laterBirths T μ i (T.parent i)) * (a (T.parent i) / a i)) := by
  have hδ : ∀ m, 0 ≤ (Pi.single 0 1 : Fin (n + 1) → ℝ) m := fun m => by
    by_cases hm : m = 0 <;> simp [hm]
  have hlt := hμ.parent_lt i hi
  rw [Fin.lt_def] at hlt
  have hle : (μ i : ℕ) - 1 ≤ n := by
    have := (μ i).isLt
    omega
  rw [orderedEvents_split hμ.map_zero hi, sampledState_append_cons]
  refine share_sampledState_step_eq_div_iff T F (eventTime θ μ) hε0 hε1
    (run_nonneg T F _ hε0.le hε1.le _ hδ 0) hi
    (fun h => by have := lt_of_mem_drop_orderedEvents h; omega)
    (fun h => by have := lt_of_mem_drop_orderedEvents h; omega)
    (run_take_pos T F _ hε0 hε1 hμ 0 _ hle _ (by omega))
    (by linarith [samplingTime_sub_eventTime_pos (n := n) hθ μ i]) (ha i) (ha _)

/-- **Likelihood (Eq. (4)).** For a mutation tree `T`, fitnesses `F`, `ε, θ, ν : ℝ`, a list `L`
of events, event times `t`, a sampling time `τ`, rates `Θ : Fin n → ℝ`, spacings
`d : Fin n → ℕ` and counts `a`: the product of `timeLikelihood Θ d`, `rateLikelihood θ ν Θ`,
`mutationLikelihood T F ε t L (Pi.single 0 1, 0)` and the multinomial mass
`multinomialReal (∑ k, a k) (sampledState T F ε t τ L (Pi.single 0 1, 0)) a`.

Source: Skums, Tsyvina and Zelikovsky, Bioinformatics 35 (2019) i398–i407, Eq. (4). -/
noncomputable def likelihood (ε θ ν : ℝ) (L : List (Fin (n + 1))) (τ : ℝ) (Θ : Fin n → ℝ)
    (d : Fin n → ℕ) (a : Fin (n + 1) → ℕ) : ℝ :=
  timeLikelihood Θ d * rateLikelihood θ ν Θ * mutationLikelihood T F ε t L (Pi.single 0 1, 0) *
    multinomialReal (∑ k, a k) (sampledState T F ε t τ L (Pi.single 0 1, 0)) a

/-- **Partial likelihood (Eq. (6)).** For a mutation tree `T`, fitnesses `F`, `ε, θ, ν : ℝ`, a
list `L` of events, event times `t`, a sampling time `τ`, rates `Θ : Fin n → ℝ`, spacings
`d : Fin n → ℕ` and counts `a`: the product of `timeLikelihood Θ d`, `rateLikelihood θ ν Θ` and
the multinomial mass `multinomialReal (∑ k, a k) (sampledState T F ε t τ L (Pi.single 0 1, 0)) a`.

Source: Skums, Tsyvina and Zelikovsky, Bioinformatics 35 (2019) i398–i407, Eq. (6). -/
noncomputable def partialLikelihood (ε θ ν : ℝ) (L : List (Fin (n + 1))) (τ : ℝ)
    (Θ : Fin n → ℝ) (d : Fin n → ℕ) (a : Fin (n + 1) → ℕ) : ℝ :=
  timeLikelihood Θ d * rateLikelihood θ ν Θ *
    multinomialReal (∑ k, a k) (sampledState T F ε t τ L (Pi.single 0 1, 0)) a

/-- For a mutation tree `T`, fitnesses `F`, `ε, θ, ν : ℝ`, a list `L`, event times `t`, a
sampling time `τ`, rates `Θ`, spacings `d` and counts `a`, `likelihood T F t ε θ ν L τ Θ d a`
equals the product of `partialLikelihood T F t ε θ ν L τ Θ d a` and
`mutationLikelihood T F ε t L (Pi.single 0 1, 0)`. -/
theorem likelihood_eq_partialLikelihood_mul (ε θ ν : ℝ) (L : List (Fin (n + 1))) (τ : ℝ)
    (Θ : Fin n → ℝ) (d : Fin n → ℕ) (a : Fin (n + 1) → ℕ) :
    likelihood T F t ε θ ν L τ Θ d a =
      partialLikelihood T F t ε θ ν L τ Θ d a *
        mutationLikelihood T F ε t L (Pi.single 0 1, 0) := by
  rw [likelihood, partialLikelihood]
  ring

/-- **The factors of Eq. (6) at their maxima (proof of Proposition 1).** For a mutation tree `T`,
fitnesses `F`, `ε` with `0 ≤ ε < 1`, `θ, ν : ℝ`, a list `L` of events with `0 ∉ L`, event times
`t`, a sampling time `τ`, rates `Θ`, spacings `d` and counts `a` with `0 < ∑ k, a k`:
`partialLikelihood T F t ε θ ν L τ Θ d a` is at most the product of
`timeLikelihood Θ fun j => ⌊((1 / Θ j).toNNReal : ℝ)⌋₊`, `rateLikelihood θ ν fun _ => θ` and
`multinomialReal (∑ k, a k) (fun k => a k / ∑ l, a l) a`.

Source: Skums, Tsyvina and Zelikovsky, Bioinformatics 35 (2019) i398–i407, Eq. (6) and the proof
of Proposition 1 (derived correction). -/
theorem partialLikelihood_le {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) (θ ν : ℝ)
    {L : List (Fin (n + 1))} (h0L : (0 : Fin (n + 1)) ∉ L) (τ : ℝ) (Θ : Fin n → ℝ)
    (d : Fin n → ℕ) {a : Fin (n + 1) → ℕ} (ha : 0 < ∑ k, a k) :
    partialLikelihood T F t ε θ ν L τ Θ d a ≤
      timeLikelihood Θ (fun j => ⌊((1 / Θ j).toNNReal : ℝ)⌋₊) *
        rateLikelihood θ ν (fun _ : Fin n => θ) *
          multinomialReal (∑ k, a k) (fun k => (a k : ℝ) / ∑ l, (a l : ℝ)) a := by
  have hδ : ∀ m, 0 ≤ (Pi.single 0 1 : Fin (n + 1) → ℝ) m := fun m => by
    by_cases hm : m = 0 <;> simp [hm]
  have hy0 := run_nonneg T F t hε0 hε1.le L hδ 0
  have hy1 := run_pos T F t hε0 hε1 L hδ 0 h0L (by simp)
  have hs0 : ∀ k, 0 ≤ sampledState T F ε t τ L (Pi.single 0 1, 0) k :=
    flow_nonneg hy0 _
  have hs1 : ∑ k, sampledState T F ε t τ L (Pi.single 0 1, 0) k = 1 := sum_flow hy0 hy1 _
  rw [partialLikelihood]
  refine mul_le_mul (mul_le_mul (timeLikelihood_le Θ d) (rateLikelihood_le θ ν Θ)
    (rateLikelihood_nonneg θ ν Θ) (timeLikelihood_nonneg _ _))
    (multinomialReal_le_div_sum a ha hs0 hs1) (multinomialReal_nonneg hs0 a)
    (mul_nonneg (timeLikelihood_nonneg _ _) (rateLikelihood_nonneg θ ν _))

/-- **Corrected fitness.** For `ε, θ : ℝ`, a mutation tree `T`, a permutation `μ` of the nodes,
abundances `a` and a node `i`, the value `1 - θ * ∑ j ∈ A_i \ {0}, 1 / (n - μ j + 1) *
log (ε / (1 - ε) * K j * (a (T.parent j) / a j))`, where `A_i = ancestors T i` and
`K j = (1 - ε) ^ laterBirths T μ j j / (1 - ε) ^ laterBirths T μ j (T.parent j)`.

Source: Skums, Tsyvina and Zelikovsky, Bioinformatics 35 (2019) i398–i407, Eq. (8) (derived: with
the jumps). -/
noncomputable def correctedFitness (ε θ : ℝ) (μ : Equiv.Perm (Fin (n + 1)))
    (a : Fin (n + 1) → ℝ) (i : Fin (n + 1)) : ℝ :=
  1 - θ * ∑ j ∈ (ancestors T i).erase 0, 1 / ((n : ℝ) - (μ j : ℕ) + 1) *
    log (ε / (1 - ε) * ((1 - ε) ^ laterBirths T μ j j / (1 - ε) ^ laterBirths T μ j (T.parent j)) *
      (a (T.parent j) / a j))

/-- For `ε, θ : ℝ`, a mutation tree `T`, a permutation `μ`, abundances `a` and a node `i ≠ 0`,
`correctedFitness T ε θ μ a (T.parent i) - correctedFitness T ε θ μ a i` equals
`θ * (1 / (n - μ i + 1) * log (ε / (1 - ε) * K * (a (T.parent i) / a i)))` with
`K = (1 - ε) ^ laterBirths T μ i i / (1 - ε) ^ laterBirths T μ i (T.parent i)`. -/
theorem correctedFitness_parent_sub (ε θ : ℝ) (μ : Equiv.Perm (Fin (n + 1)))
    (a : Fin (n + 1) → ℝ) {i : Fin (n + 1)} (hi : i ≠ 0) :
    correctedFitness T ε θ μ a (T.parent i) - correctedFitness T ε θ μ a i =
      θ * (1 / ((n : ℝ) - (μ i : ℕ) + 1) *
        log (ε / (1 - ε) * ((1 - ε) ^ laterBirths T μ i i /
          (1 - ε) ^ laterBirths T μ i (T.parent i)) * (a (T.parent i) / a i))) := by
  have hnot : i ∉ (ancestors T (T.parent i)).erase 0 := fun h =>
    not_mem_ancestors_parent T hi (mem_of_mem_erase h)
  rw [correctedFitness, correctedFitness, ancestors_of_ne_zero T hi, erase_insert_of_ne hi,
    sum_insert hnot]
  ring

/-- For `ε, θ : ℝ`, a mutation tree `T`, a permutation `μ` and abundances `a`,
`correctedFitness T ε θ μ a 0 = 1`. -/
theorem correctedFitness_zero (ε θ : ℝ) (μ : Equiv.Perm (Fin (n + 1))) (a : Fin (n + 1) → ℝ) :
    correctedFitness T ε θ μ a 0 = 1 := by
  simp [correctedFitness, ancestors_zero T]

/-- **The correction vanishes with balanced later births.** For `ε < 1`, `θ : ℝ`, a mutation
tree `T`, a permutation `μ` and abundances `a` such that every node `j ≠ 0` has
`laterBirths T μ j j = laterBirths T μ j (T.parent j)`,
`correctedFitness T ε θ μ a = fitness ε θ T μ a`.

Source: Skums, Tsyvina and Zelikovsky, Bioinformatics 35 (2019) i398–i407, Eq. (8) (derived). -/
theorem correctedFitness_eq_fitness {ε : ℝ} (hε1 : ε < 1) (θ : ℝ) {μ : Equiv.Perm (Fin (n + 1))}
    (a : Fin (n + 1) → ℝ)
    (h : ∀ j, j ≠ 0 → laterBirths T μ j j = laterBirths T μ j (T.parent j)) :
    correctedFitness T ε θ μ a = fitness ε θ T μ a := by
  funext i
  rw [correctedFitness, fitness]
  congr 2
  refine sum_congr rfl fun j hj => ?_
  rw [h j (ne_of_mem_erase hj), div_self (pow_pos (sub_pos.2 hε1) _).ne', mul_one]

/-- **Proposition 1, exact fitnesses.** For `ε` with `0 < ε < 1`, `0 < θ`, a mutation tree `T`, a
compatible order `μ`, abundances `a` with `0 < a k` for every `k` and fitnesses `F` with
`F 0 = 1`: in the sampled state `y` of the normal clone alone (`Pi.single 0 1` at time `0`)
after the events of `orderedEvents μ` at the times `eventTime θ μ` and the sampling time
`samplingTime n θ`, every node `i ≠ 0` has `y i / (y i + y (T.parent i)) =
a i / (a i + a (T.parent i))` (Eq. (9)) iff `F = correctedFitness T ε θ μ a`.

Source: Skums, Tsyvina and Zelikovsky, Bioinformatics 35 (2019) i398–i407, Proposition 1
(derived: with the jumps). -/
theorem orderedShare_iff_eq_correctedFitness {ε θ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hθ : 0 < θ) {μ : Equiv.Perm (Fin (n + 1))} (hμ : IsCompatibleOrder T μ)
    {a : Fin (n + 1) → ℝ} (ha : ∀ k, 0 < a k) (hF0 : F 0 = 1) :
    (∀ i, i ≠ 0 →
      sampledState T F ε (eventTime θ μ) (samplingTime n θ) (orderedEvents μ)
          (Pi.single 0 1, 0) i /
        (sampledState T F ε (eventTime θ μ) (samplingTime n θ) (orderedEvents μ)
            (Pi.single 0 1, 0) i +
          sampledState T F ε (eventTime θ μ) (samplingTime n θ) (orderedEvents μ)
            (Pi.single 0 1, 0) (T.parent i)) = a i / (a i + a (T.parent i))) ↔
      F = correctedFitness T ε θ μ a := by
  have hs := one_div_samplingTime_sub_eventTime (n := n) hθ μ
  constructor
  · intro h
    refine eq_of_parent_sub T (by rw [hF0, correctedFitness_zero]) fun i hi => ?_
    rw [(orderedShare_eq_div_iff T F hε0 hε1 hθ hμ ha hi).1 (h i hi), hs,
      correctedFitness_parent_sub T ε θ μ a hi]
    ring
  · rintro rfl i hi
    rw [orderedShare_eq_div_iff T _ hε0 hε1 hθ hμ ha hi, hs,
      correctedFitness_parent_sub T ε θ μ a hi]
    ring

end Trajectory

end Domains.Biology.CancerGenomics.CloneFitnessMutationOrder
