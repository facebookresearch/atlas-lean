/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Mathlib

/-!
# Measure-theoretic helpers for the minorization: products of Gaussians dominate a multiple of
Lebesgue measure on a box.
-/

-- The containing proof uses private declarations from this module through `import all`.
set_option linter.privateModule false

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace Domains.Biology.Ecology.StochasticFoodChain.MinorProb
/- `Measure.pi` is monotone in each factor, for finite measures. -/
theorem pi_mono {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] (μ ν : ∀ i, Measure (α i)) [∀ i, IsFiniteMeasure (μ i)]
    [∀ i, IsFiniteMeasure (ν i)] (h : ∀ i, μ i ≤ ν i) : Measure.pi μ ≤ Measure.pi ν := by
  classical
  set ρ : ∀ i, Measure (α i) := fun i => ν i - μ i
  have hρ : ∀ i, ν i = μ i + ρ i := fun i => by
    rw [add_comm]; exact (Measure.sub_add_cancel_of_le (h i)).symm
  have : ∀ i, IsFiniteMeasure (ρ i) := fun i => by
    have : ρ i ≤ ν i := Measure.sub_le; exact isFiniteMeasure_of_le _ this
  set m : Finset ι → Measure (∀ i, α i) := fun J =>
    Measure.pi (fun i => if i ∈ J then μ i else ρ i)
  have hsum : Measure.pi ν = ∑ J ∈ (Finset.univ : Finset ι).powerset, m J := by
    refine Measure.pi_eq fun s hs => ?_
    rw [FunLike.coe_sum, Finset.sum_apply]
    simp only [m]
    have : ∀ J : Finset ι, Measure.pi (fun i => if i ∈ J then μ i else ρ i) (Set.pi univ s) =
        (∏ i ∈ J, μ i (s i)) * ∏ i ∈ Finset.univ \ J, ρ i (s i) := by
      intro J
      have : ∀ i, SigmaFinite (if i ∈ J then μ i else ρ i) := fun i => by
        split_ifs <;> infer_instance
      rw [Measure.pi_pi]
      rw [← Finset.prod_mul_prod_compl J]
      congr 1
      · exact Finset.prod_congr rfl fun i hi => by simp [hi]
      · rw [Finset.compl_eq_univ_sdiff]
        exact Finset.prod_congr rfl fun i hi => by
          simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hi; simp [hi]
    simp_rw [this]
    rw [← Finset.prod_add]
    exact Finset.prod_congr rfl fun i _ => by rw [hρ i, add_apply]
  rw [hsum]
  have hmem : (Finset.univ : Finset ι) ∈ (Finset.univ : Finset ι).powerset :=
    Finset.mem_powerset.mpr le_rfl
  have hle : m Finset.univ ≤ ∑ J ∈ (Finset.univ : Finset ι).powerset, m J :=
    Finset.single_le_sum (f := m) (fun _ _ => Measure.zero_le _) hmem
  refine le_trans (le_of_eq ?_) hle
  simp only [m, Finset.mem_univ, ↓reduceIte]

theorem gaussianPDFReal_ge {v : ℝ≥0} {R x : ℝ} (hx : |x| ≤ R) :
    gaussianPDFReal 0 v R ≤ gaussianPDFReal 0 v x := by
  simp only [gaussianPDFReal, sub_zero]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  have h1 : x ^ 2 ≤ R ^ 2 := by
    have := sq_le_sq' (abs_le.mp hx).1 (abs_le.mp hx).2; simpa using this
  have h2 : (0 : ℝ) ≤ 2 * v := by positivity
  rw [neg_div, neg_div, neg_le_neg_iff]
  exact div_le_div_of_nonneg_right h1 h2

/- A one-dimensional centred Gaussian dominates a multiple of Lebesgue measure on `[-R, R]`. -/
theorem gaussianReal_ge (v : ℝ≥0) (hv : v ≠ 0) (R : ℝ) :
    (gaussianPDFReal 0 v R).toNNReal • volume.restrict (Icc (-R) R) ≤ gaussianReal 0 v := by
  rw [Measure.le_iff]
  intro A hA
  rw [gaussianReal_of_var_ne_zero 0 hv, withDensity_apply _ hA, smul_apply,
    Measure.restrict_apply hA, ENNReal.smul_def]
  calc ((gaussianPDFReal 0 v R).toNNReal : ℝ≥0∞) * volume (A ∩ Icc (-R) R)
      = ∫⁻ _x in A ∩ Icc (-R) R, ((gaussianPDFReal 0 v R).toNNReal : ℝ≥0∞) := by
        rw [setLIntegral_const, mul_comm]
    _ ≤ ∫⁻ x in A ∩ Icc (-R) R, gaussianPDF 0 v x := by
        refine setLIntegral_mono (measurable_gaussianPDF 0 v) fun x hx => ?_
        rw [gaussianPDF, ENNReal.ofNNReal_toNNReal]
        exact ENNReal.ofReal_le_ofReal (gaussianPDFReal_ge (abs_le.mpr ⟨hx.2.1, hx.2.2⟩))
    _ ≤ ∫⁻ x in A, gaussianPDF 0 v x := lintegral_mono_set inter_subset_left

/- **Products of centred Gaussians dominate a multiple of Lebesgue measure on a box.** -/
theorem gaussian_pi_ge (n : ℕ) (v : ℝ≥0) (hv : v ≠ 0) (R : ℝ) :
    ((gaussianPDFReal 0 v R).toNNReal ^ n) •
        (volume.restrict (Set.pi univ fun _ : Fin n => Icc (-R) R)) ≤
      Measure.pi (fun _ : Fin n => gaussianReal 0 v) := by
  set c := (gaussianPDFReal 0 v R).toNNReal
  have heq : Measure.pi (fun _ : Fin n => c • volume.restrict (Icc (-R) R)) =
      (c ^ n) • volume.restrict (Set.pi univ fun _ : Fin n => Icc (-R) R) := by
    refine Measure.pi_eq fun s hs => ?_
    rw [smul_apply, Measure.restrict_apply (MeasurableSet.univ_pi hs),
      ← Set.pi_inter_distrib, volume_pi_pi]
    simp only [smul_apply, Measure.restrict_apply (hs _), ENNReal.smul_def, smul_eq_mul]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    push_cast
    rfl
  rw [← heq]
  exact pi_mono _ _ fun _ => gaussianReal_ge v hv R

end Domains.Biology.Ecology.StochasticFoodChain.MinorProb
