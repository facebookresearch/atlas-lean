/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Complex.Exponential

import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Descriptor-divergence aggregation in GuacaMol

For `k ≥ 1` supplied descriptor divergences in `[0, ∞]`, GuacaMol averages `exp (-d)`,
with a zero contribution at infinity. The denominator counts *all* descriptors, even those
with infinite divergence. At `k = 0` the Lean definition is zero by totalized division;
this is not a benchmark score. The single-descriptor factor does not depend on `k`.

The input is the vector of divergences, not the samples or distributions used to estimate them.
No direction of KL divergence, density estimator, or fixed descriptor count is assumed.

Source: N. Brown, M. Fiscato, M. H. S. Segler and A. C. Vaucher, *GuacaMol: Benchmarking
Models for de Novo Molecular Design*, §3.1.5 and appendix, Eq. (3)
([doi:10.1021/acs.jcim.8b00839](https://doi.org/10.1021/acs.jcim.8b00839)).
-/

@[expose] public section

namespace Domains.Chemistry.Cheminformatics.DescriptorDivergenceScore

open scoped ENNReal Topology

/-- The contribution of any extended nonnegative divergence `d`, independent of the descriptor
count: a finite value contributes `exp (-d.toReal)` and infinity contributes zero. -/
noncomputable def expNegDivergence (d : ℝ≥0∞) : ℝ :=
  if d = ⊤ then 0 else Real.exp (-d.toReal)

/-- For any extended nonnegative `d`, its single-descriptor factor belongs to `[0, 1]`. -/
theorem expNegDivergence_mem_Icc (d : ℝ≥0∞) : expNegDivergence d ∈ Set.Icc 0 1 := by
  by_cases h : d = ⊤
  · simp [expNegDivergence, h]
  · simp only [expNegDivergence, h, ↓reduceIte]
    exact ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (neg_nonpos.mpr ENNReal.toReal_nonneg)⟩

/-- For every extended nonnegative divergence, its factor is one exactly at zero. -/
@[simp] theorem expNegDivergence_eq_one_iff (d : ℝ≥0∞) : expNegDivergence d = 1 ↔ d = 0 := by
  by_cases h : d = ⊤
  · simp [expNegDivergence, h]
  · simp [expNegDivergence, h, Real.exp_eq_one_iff, ENNReal.toReal_eq_zero_iff]

/-- For every extended nonnegative divergence, its factor vanishes exactly at infinity. -/
@[simp] theorem expNegDivergence_eq_zero_iff (d : ℝ≥0∞) : expNegDivergence d = 0 ↔ d = ⊤ := by
  by_cases h : d = ⊤ <;> simp [expNegDivergence, h, (Real.exp_pos _).ne']

/-- Strictly increasing a divergence strictly decreases its factor, even if the larger
value is infinite. In particular this holds for any two strictly ordered finite values. -/
theorem expNegDivergence_strictAnti : StrictAnti expNegDivergence := by
  intro a b hab
  have ha : a ≠ ⊤ := hab.ne_top
  by_cases hb : b = ⊤
  · simpa [expNegDivergence, hb, ha] using Real.exp_pos (-a.toReal)
  · simpa [expNegDivergence, ha, hb] using (ENNReal.toReal_lt_toReal ha hb).2 hab

/-- Increasing a divergence weakly decreases its factor, with no finiteness assumption. -/
theorem expNegDivergence_antitone : Antitone expNegDivergence :=
  expNegDivergence_strictAnti.antitone

/-- The arithmetic mean of the `k` descriptor factors. The benchmark requires `0 < k`;
for `k = 0` the formula instead gives zero by totalized division. -/
noncomputable def descriptorDivergenceScore {k : ℕ} (D : Fin k → ℝ≥0∞) : ℝ :=
  (∑ i, expNegDivergence (D i)) / k

/-- With `0 < k`, the score of any `k` supplied extended nonnegative divergences is in `[0, 1]`. -/
theorem descriptorDivergenceScore_mem_Icc {k : ℕ} (hk : 0 < k) (D : Fin k → ℝ≥0∞) :
    descriptorDivergenceScore D ∈ Set.Icc 0 1 := by
  have h : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  refine ⟨div_nonneg (Finset.sum_nonneg fun i _ ↦ (expNegDivergence_mem_Icc (D i)).1) h.le,
    (div_le_iff₀ h).2 ?_⟩
  simpa using Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ (expNegDivergence_mem_Icc (D i)).2

/-- For `0 < k`, the score equals one exactly when all `k` supplied divergences are zero. -/
theorem descriptorDivergenceScore_eq_one_iff {k : ℕ} (hk : 0 < k) (D : Fin k → ℝ≥0∞) :
    descriptorDivergenceScore D = 1 ↔ ∀ i, D i = 0 := by
  rw [descriptorDivergenceScore, div_eq_iff (Nat.cast_ne_zero.mpr hk.ne')]
  simpa using Finset.sum_eq_sum_iff_of_le (s := Finset.univ)
    (fun i _ ↦ (expNegDivergence_mem_Icc (D i)).2)

/-- For `0 < k`, the score equals zero exactly when all `k` supplied divergences are infinite. -/
theorem descriptorDivergenceScore_eq_zero_iff {k : ℕ} (hk : 0 < k) (D : Fin k → ℝ≥0∞) :
    descriptorDivergenceScore D = 0 ↔ ∀ i, D i = ⊤ := by
  rw [descriptorDivergenceScore, div_eq_iff (Nat.cast_ne_zero.mpr hk.ne')]
  simpa using Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ)
    (fun i _ ↦ (expNegDivergence_mem_Icc (D i)).1)

/-- At any fixed `k`, pointwise larger divergences cannot improve the score. This also holds
for the zero-valued extension at `k = 0`. -/
theorem descriptorDivergenceScore_antitone {k : ℕ} :
    Antitone (descriptorDivergenceScore (k := k)) := by
  intro D₁ D₂ h
  exact div_le_div_of_nonneg_right
    (Finset.sum_le_sum fun i _ ↦ expNegDivergence_antitone (h i)) (Nat.cast_nonneg _)

/-- For `0 < k`, a pointwise increase in divergence strictly decreases the score if at
least one coordinate strictly increases. The larger value there may be infinite. -/
theorem descriptorDivergenceScore_lt_of_lt {k : ℕ} (hk : 0 < k) {D₁ D₂ : Fin k → ℝ≥0∞}
    (hle : ∀ i, D₁ i ≤ D₂ i) (hlt : ∃ i, D₁ i < D₂ i) :
    descriptorDivergenceScore D₂ < descriptorDivergenceScore D₁ := by
  obtain ⟨j, hj⟩ := hlt
  exact div_lt_div_of_pos_right (Finset.sum_lt_sum (fun i _ ↦ expNegDivergence_antitone (hle i))
    ⟨j, Finset.mem_univ j, expNegDivergence_strictAnti hj⟩) (Nat.cast_pos.mpr hk)

/-- Permuting any `k` supplied divergences preserves the score; this includes the empty
vector at `k = 0`, outside the benchmark. -/
theorem descriptorDivergenceScore_comp_perm {k : ℕ} (D : Fin k → ℝ≥0∞) (σ : Equiv.Perm (Fin k)) :
    descriptorDivergenceScore (D ∘ σ) = descriptorDivergenceScore D := by
  exact congrArg (· / (k : ℝ)) (Equiv.sum_comp σ (expNegDivergence ∘ D))

/-- For `0 < k`, if exactly `m` of the supplied divergences are infinite, only `k - m`
factors can contribute, so the score is at most `(k - m) / k`. -/
theorem descriptorDivergenceScore_le_of_card_top {k m : ℕ} (hk : 0 < k) (D : Fin k → ℝ≥0∞)
    (hm : (Finset.univ.filter fun i ↦ D i = ⊤).card = m) :
    descriptorDivergenceScore D ≤ ((k : ℝ) - m) / k := by
  apply div_le_div_of_nonneg_right _ (Nat.cast_pos.mpr hk).le
  calc
    ∑ i, expNegDivergence (D i) ≤ ∑ i, if D i ≠ ⊤ then (1 : ℝ) else 0 := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      by_cases hi : D i = ⊤
      · simp [expNegDivergence, hi]
      · simpa [hi] using (expNegDivergence_mem_Icc (D i)).2
    _ = _ := by
      rw [Finset.sum_boole, eq_sub_iff_add_eq, add_comm]
      have hc := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun i ↦ D i = ⊤)
      rw [hm, Finset.card_univ, Fintype.card_fin] at hc
      exact_mod_cast hc

/-- As a single extended nonnegative divergence tends to infinity, its factor tends to zero,
independently of any descriptor count. -/
theorem tendsto_expNegDivergence_top :
    Filter.Tendsto expNegDivergence (𝓝 ⊤) (𝓝 0) := by
  apply tendsto_order.2
  constructor
  · intro a ha
    exact Filter.Eventually.of_forall fun d ↦ ha.trans_le (expNegDivergence_mem_Icc d).1
  · intro ε hε
    have h : Filter.Tendsto (fun r : NNReal ↦ Real.exp (-(r : ℝ))) Filter.atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp (NNReal.tendsto_coe_atTop.2 Filter.tendsto_id)
    obtain ⟨r, hr⟩ := (h.eventually_lt_const hε).exists
    filter_upwards [Ioi_mem_nhds (ENNReal.coe_lt_top (r := r))] with d hd
    apply (expNegDivergence_antitone (le_of_lt hd)).trans_lt
    simpa [expNegDivergence] using hr

private theorem score_update {k : ℕ} (D : Fin k → ℝ≥0∞) (j : Fin k) (d : ℝ≥0∞) :
    descriptorDivergenceScore (Function.update D j d) =
      ((∑ i ∈ Finset.univ.erase j, expNegDivergence (D i)) + expNegDivergence d) / k := by
  unfold descriptorDivergenceScore
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j), Function.update_self]
  congr 2
  apply Finset.sum_congr rfl
  intro i hi
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]

/-- Fix `j : Fin k` (so `0 < k`) and all other divergences. As the `j`th value tends to
infinity, the score tends to the sum of the remaining factors divided by the original `k`. -/
theorem tendsto_descriptorDivergenceScore_update_top {k : ℕ} (D : Fin k → ℝ≥0∞) (j : Fin k) :
    Filter.Tendsto (fun d ↦ descriptorDivergenceScore (Function.update D j d)) (𝓝 ⊤)
      (𝓝 ((∑ i ∈ Finset.univ.erase j, expNegDivergence (D i)) / k)) := by
  simp only [score_update]
  simpa using (tendsto_expNegDivergence_top.const_add
    (∑ i ∈ Finset.univ.erase j, expNegDivergence (D i))).div_const (k : ℝ)

/-- Fix `j : Fin k` (so `0 < k`). The limit after sending its divergence to infinity is
positive exactly when some *other* divergence is finite. Thus it vanishes for a singleton
or when every remaining divergence is infinite. -/
theorem descriptorDivergenceScore_limit_pos_iff {k : ℕ} (D : Fin k → ℝ≥0∞) (j : Fin k) :
    0 < (∑ i ∈ Finset.univ.erase j, expNegDivergence (D i)) / (k : ℝ) ↔
      ∃ i ≠ j, D i ≠ ⊤ := by
  have hk : 0 < (k : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt j.isLt)
  rw [div_pos_iff_of_pos_right hk, Finset.sum_pos_iff_of_nonneg
    (fun i _ ↦ (expNegDivergence_mem_Icc (D i)).1)]
  simp [lt_iff_le_and_ne, (expNegDivergence_mem_Icc _).1, ne_comm (a := (0 : ℝ))]

/-- For `0 < k` and finite divergences at every coordinate, Jensen's inequality bounds the
score below by the exponential of minus their arithmetic mean. -/
theorem exp_neg_mean_le_descriptorDivergenceScore {k : ℕ} (hk : 0 < k) (D : Fin k → ℝ≥0∞)
    (hfin : ∀ i, D i ≠ ⊤) :
    Real.exp (-(∑ i, (D i).toReal) / k) ≤ descriptorDivergenceScore D := by
  have hk' : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  have h := convexOn_exp.map_sum_le (t := Finset.univ) (w := fun _ : Fin k ↦ (k : ℝ)⁻¹)
    (p := fun i ↦ -(D i).toReal) (fun _ _ ↦ inv_nonneg.mpr (Nat.cast_nonneg _))
    (by simp [hk']) (fun _ _ ↦ Set.mem_univ _)
  simpa [smul_eq_mul, ← Finset.mul_sum, Finset.sum_neg_distrib, descriptorDivergenceScore,
    expNegDivergence, hfin, div_eq_inv_mul] using h

end Domains.Chemistry.Cheminformatics.DescriptorDivergenceScore
