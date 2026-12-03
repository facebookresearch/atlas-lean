/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Statistics.Resampling.CyclicRowShift
public import Mathlib.Probability.ProductMeasure
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.StrongLaw

/-!
# The cyclic-shift permutation test

By `ProbabilityTheory.uniformOn_pi`, a uniform offset vector has independent uniform row offsets.
The observed matrix is fixed throughout. The draws are independent offset vectors sampled
with replacement. This sampling limit increases the number of draws, not the number of columns.
It is distinct from Theorem 1 of the source. That theorem fixes the number of rows and lets
the number of columns grow. Its rows are independent copies of a first-order stationary ergodic
Markov chain on a countable state space, with maximum transition probability strictly below one
and finite `p₁(u)p₁(v)/p₂(u,v)` for every pair (`0/0 = 0`). For statistics invariant under a
common shift of the rows, it compares their true orbit-conditional and uniform-orbit laws in
probability, uniformly over events in the statistic. No such null-law comparison is used here.

Source: V. Walter, F. A. Wright and A. B. Nobel, *Consistent testing for recurrent genomic
aberrations*, Biometrika 102 (2015), §§2.2–2.4. https://doi.org/10.1093/biomet/asv046
-/

@[expose] public section

namespace MathlibExt.Probability.Statistics.CyclicShift

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology

variable {n m : ℕ} [NeZero m]

/-- For a fixed real matrix and `N + 1` draws of row offsets, count shifted statistics at
least as large as the observed statistic, divide by the number of draws, and floor at the
reciprocal of that same number. For a lower tail use the negated statistic. -/
noncomputable def monteCarlo {N : ℕ} (T : (Fin n → Fin m → ℝ) → ℝ) (X : Fin n → Fin m → ℝ)
    (k : Fin (N + 1) → Fin n → Fin m) : ℝ :=
  max (((univ.filter fun i => T X ≤ T (shift (k i) X)).card : ℝ) / (N + 1)) (1 / (N + 1))

omit [NeZero m] in
theorem monteCarlo_bounds {N : ℕ} (T : (Fin n → Fin m → ℝ) → ℝ) (X : Fin n → Fin m → ℝ)
    (k : Fin (N + 1) → Fin n → Fin m) :
    1 / (N + 1 : ℝ) ≤ monteCarlo T X k ∧ monteCarlo T X k ≤ 1 := by
  refine ⟨le_max_right _ _, max_le ?_ ?_⟩
  · apply (div_le_one (by positivity)).2
    exact_mod_cast (card_filter_le univ (fun i => T X ≤ T (shift (k i) X)))
      |>.trans_eq (by simp)
  · exact (div_le_one (by positivity)).2 (le_add_of_nonneg_left (Nat.cast_nonneg N))

omit [NeZero m] in
private theorem first_draws {N : ℕ} (T : (Fin n → Fin m → ℝ) → ℝ) (X : Fin n → Fin m → ℝ)
    (ω : ℕ → Fin n → Fin m) :
    monteCarlo T X (fun i : Fin (N + 1) => ω i) =
      max ((∑ i ∈ range (N + 1), (if T X ≤ T (shift (ω i) X) then 1 else 0 : ℝ)) /
        (N + 1)) (1 / (N + 1)) := by
  rw [monteCarlo, ← Fin.sum_univ_eq_sum_range, sum_boole]

/-- At a fixed matrix, as the number of independent uniform draws grows, the floored estimate
converges in probability to the inclusive tail of the uniform orbit law. No distributional
assumption on the observed matrix is involved. -/
theorem tendstoInMeasure_monteCarlo (T : (Fin n → Fin m → ℝ) → ℝ) (X : Fin n → Fin m → ℝ) :
    TendstoInMeasure (Measure.infinitePi (fun _ : ℕ => uniformOn (Set.univ : Set (Fin n → Fin m))))
      (fun N ω => monteCarlo T X (fun i : Fin (N + 1) => ω i)) atTop (fun _ => exactTail T X) := by
  let U := uniformOn (Set.univ : Set (Fin n → Fin m))
  let P := Measure.infinitePi (fun _ : ℕ => U)
  let A : Set (Fin n → Fin m) := {k | T X ≤ T (shift k X)}
  let b := A.indicator (1 : (Fin n → Fin m) → ℝ)
  have hA : MeasurableSet A := A.toFinite.measurableSet
  have hb : Measurable b := measurable_of_finite b
  let Y (i : ℕ) (ω : ℕ → Fin n → Fin m) := b (ω i)
  have hi (i : ℕ) : IdentDistrib (Y i) b P U := by
    have he := measurePreserving_eval_infinitePi (fun _ : ℕ => U) i
    have h : IdentDistrib (Function.eval i) id P U :=
      ⟨he.measurable.aemeasurable, measurable_id.aemeasurable,
        he.map_eq.trans (Measure.map_id).symm⟩
    exact h.comp hb
  have hind : iIndepFun Y P := iIndepFun_infinitePi (X := fun _ : ℕ => b) (fun _ => hb)
  have hint : Integrable b U := (integrable_const (1 : ℝ)).indicator hA
  have law := strong_law_ae_real Y ((hi 0).symm.integrable_snd hint)
    (fun i j hij => hind.indepFun hij) (fun i => (hi i).trans (hi 0).symm)
  have mean : (∫ ω, Y 0 ω ∂P) = exactTail T X :=
    (hi 0).integral_eq.trans ((integral_indicator_one hA).trans (exactTail_eq_measure T X).symm)
  have hp : 0 ≤ exactTail T X := by rw [exactTail_eq_offset_fraction]; positivity
  have hm (i : ℕ) : Measurable (Y i) := hb.comp (measurable_pi_apply i)
  have eqv (N : ℕ) (ω : ℕ → Fin n → Fin m) :
      monteCarlo T X (fun i : Fin (N + 1) => ω i) =
        max ((∑ i ∈ range (N + 1), Y i ω) / (N + 1)) (1 / (N + 1)) := by
    simp only [first_draws, Y, b, A, Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply]
  apply tendstoInMeasure_of_tendsto_ae
  · intro N
    simp_rw [eqv]
    exact ((Finset.measurable_sum _ (fun i _ => hm i)).div_const _ |>.max measurable_const)
      |>.aestronglyMeasurable
  · filter_upwards [law] with ω hω
    rw [mean] at hω
    simp_rw [eqv]
    simpa only [Function.comp_apply, Nat.cast_add, Nat.cast_one, max_eq_left hp] using
      (hω.comp (tendsto_add_atTop_nat 1)).max
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))

end MathlibExt.Probability.Statistics.CyclicShift
