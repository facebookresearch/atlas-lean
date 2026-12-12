/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Probability.IdentDistrib
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Integrable increments and finite mixtures of laws -/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped NNReal

namespace ProbabilityTheory.IdentDistrib

/-- If two real random variables on the same finite measure space have the same law and their
pointwise difference is integrable, the difference has mean zero. Neither marginal needs a first
moment, and the variables need not be independent.

Sources: derived here by bounded truncation, for the stationary log-density increment in Hening,
Nguyen and Chesson, *A general theory of coexistence and extinction for stochastic ecological
communities*, J. Math. Biol. 82 (2021), Proposition 2.1. -/
theorem integral_sub_eq_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {X Y : Ω → ℝ} (h : IdentDistrib X Y P P) (hint : Integrable (fun w => X w - Y w) P) :
    ∫ w, (X w - Y w) ∂P = 0 := by
  let cut (n : ℕ) (v : ℝ) := max (-(n : ℝ)) (min v n)
  have hm (n : ℕ) : Measurable (cut n) := measurable_const.max (measurable_id.min measurable_const)
  have fixed (n : ℕ) (v : ℝ) (hv : |v| ≤ n) : cut n v = v := by
    rw [abs_le] at hv
    simp [cut, min_eq_left hv.2, max_eq_right hv.1]
  have hi (n : ℕ) {Z : Ω → ℝ} (hZ : AEMeasurable Z P) : Integrable (fun w => cut n (Z w)) P := by
    refine (integrable_const (n : ℝ)).mono' ((hm n).comp_aemeasurable hZ).aestronglyMeasurable ?_
    filter_upwards with w
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨le_max_left .., max_le (by linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]) (min_le_right ..)⟩
  have hz (n : ℕ) : (∫ w, (cut n (X w) - cut n (Y w)) ∂P) = 0 := by
    rw [integral_sub (hi n h.aemeasurable_fst) (hi n h.aemeasurable_snd), sub_eq_zero]
    exact (h.comp (hm n)).integral_eq
  have hlim := tendsto_integral_of_dominated_convergence (μ := P)
    (F := fun n w => cut n (X w) - cut n (Y w)) (f := fun w => X w - Y w)
    (fun w => |X w - Y w|)
    (fun n => ((hi n h.aemeasurable_fst).sub (hi n h.aemeasurable_snd)).aestronglyMeasurable)
    hint.abs (fun n => ae_of_all _ fun w => by
      rw [Real.norm_eq_abs]
      simp only [cut, max_comm (-(n : ℝ))]
      apply (abs_max_sub_max_le_abs ..).trans
      simpa using abs_min_sub_min_le_max (X w) n (Y w) n)
    (ae_of_all _ fun w => by
      obtain ⟨N, hN⟩ := exists_nat_ge (max |X w| |Y w|)
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop N] with n hn
      have hb := hN.trans (Nat.cast_le.mpr hn : (N : ℝ) ≤ n)
      rw [fixed n _ ((le_max_left ..).trans hb), fixed n _ ((le_max_right ..).trans hb)])
  exact tendsto_nhds_unique hlim (by simpa only [hz] using (tendsto_const_nhds (x := (0 : ℝ))
    (f := (atTop : Filter ℕ))))

end ProbabilityTheory.IdentDistrib

namespace MeasureTheory

/-- For a real observable integrable with strictly negative integral at every measure in a set,
these same two properties hold at every finite convex mixture (nonnegative weights of sum one).
The measures need not be probabilities, and no uniform negative bound is required.

Sources: derived here for the outsider sign condition (2.8) of Hening, Nguyen and Chesson,
J. Math. Biol. 82 (2021), Definition 2.1, using linearity of integrals in the measure. -/
theorem integrable_integral_neg_of_mem_convexHull {Z : Type*} [MeasurableSpace Z]
    {f : Z → ℝ} {M : Set (Measure Z)} {μ : Measure Z}
    (h : ∀ ν ∈ M, Integrable f ν ∧ (∫ z, f z ∂ν) < 0) (hμ : μ ∈ convexHull ℝ≥0 M) :
    Integrable f μ ∧ (∫ z, f z ∂μ) < 0 := by
  apply convexHull_min (t := {ν : Measure Z | Integrable f ν ∧ (∫ z, f z ∂ν) < 0})
    (fun ν hν => h ν hν) _ hμ
  intro ν hν η hη a b _ _ hab
  have hi := hν.1.smul_measure_nnreal (c := a)
  have hj := hη.1.smul_measure_nnreal (c := b)
  refine ⟨hi.add_measure hj, ?_⟩
  rw [integral_add_measure hi hj, integral_smul_nnreal_measure, integral_smul_nnreal_measure]
  rcases eq_or_ne a 0 with rfl | ha
  · simpa [show b = 1 by simpa using hab] using hη.2
  · exact add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg (by exact_mod_cast pos_iff_ne_zero.mpr ha)
      hν.2) (mul_nonpos_of_nonneg_of_nonpos b.coe_nonneg hη.2.le)

end MeasureTheory
