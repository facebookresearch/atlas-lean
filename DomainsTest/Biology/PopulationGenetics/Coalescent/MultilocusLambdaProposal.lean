/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationGenetics.Coalescent.MultilocusLambdaSampling
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Numeric regressions for the exact and approximate multilocus proposal formulas. -/

open Finset Matrix MeasureTheory unitInterval
open scoped ENNReal BigOperators
open Domains.Biology.PopulationGenetics.Coalescent.MultilocusLambda
open MathlibExt.Biology.PopulationGenetics.Coalescent.LambdaCoalescent

private abbrev Alleles (_ : Fin 1) := Fin 2
private abbrev H := Haplotype Alleles

private def A : H := fun _ => 0
private def B : H := fun _ => 1

private theorem a_ne_b : A ≠ B := by decide
private theorem b_ne_a : B ≠ A := a_ne_b.symm

private theorem hap_eq (h : H) : h = A ∨ h = B := by
  have hv : h 0 = 0 ∨ h 0 = 1 := by
    generalize h 0 = j
    decide +revert
  rcases hv with h0 | h0
  · left
    funext i
    exact Subsingleton.elim i 0 ▸ h0
  · right
    funext i
    exact Subsingleton.elim i 0 ▸ h0

private theorem univ_hap : (univ : Finset H) = {A, B} := by
  ext h
  obtain rfl | rfl := hap_eq h <;> simp

private theorem size_two (n : Counts Alleles) : sampleSize n = n A + n B := by
  simp [sampleSize, univ_hap, a_ne_b]

private noncomputable def freq (r : ℝ) (hr : r ∈ Set.Icc (0 : ℝ) 1) : frequencyVectors Alleles :=
  ⟨fun h => if h = A then r else 1 - r, by
    rw [frequencyVectors, Convexity.StdSimplex.range_toFun_comp_weights]
    simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    refine ⟨fun h => ?_, ?_⟩
    · split_ifs <;> [exact hr.1; exact sub_nonneg.mpr hr.2]
    · simp [univ_hap, a_ne_b, b_ne_a]⟩

-- X_A is 1/2 with probability 1/4 and 5/6 with probability 3/4. Its first two
-- moments agree with the stationary Beta(6,2) law for the two-lineage fixture.
private noncomputable def f₁ : frequencyVectors Alleles := freq (1 / 2) (by constructor <;> norm_num)
private noncomputable def f₂ : frequencyVectors Alleles := freq (5 / 6) (by constructor <;> norm_num)

private theorem quarter_finite : (1 / 4 : ℝ≥0∞) ≠ ∞ := by finiteness
private theorem three_quarters_finite : (3 / 4 : ℝ≥0∞) ≠ ∞ := by finiteness

private noncomputable def μ : ProbabilityMeasure (frequencyVectors Alleles) :=
  ⟨(1 / 4 : ℝ≥0∞) • Measure.dirac f₁ + (3 / 4 : ℝ≥0∞) • Measure.dirac f₂, by
    refine ⟨?_⟩
    simp only [add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
    apply (ENNReal.toReal_eq_one_iff _).mp
    rw [ENNReal.toReal_add quarter_finite three_quarters_finite]
    norm_num [ENNReal.toReal_div]⟩

private theorem fixture_likelihood (n : Counts Alleles) : orderedLikelihood μ n =
    (1 / 4 : ℝ) * ((1 / 2) ^ n A * (1 / 2) ^ n B) +
      (3 / 4 : ℝ) * ((5 / 6) ^ n A * (1 / 6) ^ n B) := by
  let f (x : frequencyVectors Alleles) := ∏ h, x.val h ^ n h
  change ∫ x, f x ∂((1 / 4 : ℝ≥0∞) • Measure.dirac f₁ + (3 / 4 : ℝ≥0∞) • Measure.dirac f₂) = _
  have h (c : ℝ≥0∞) (x : frequencyVectors Alleles) (hc : c ≠ ∞) :
      Integrable f (c • Measure.dirac x) :=
    (integrable_dirac (by simp)).smul_measure hc
  rw [integral_add_measure (h _ _ quarter_finite) (h _ _ three_quarters_finite),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
  have h₁ : f f₁ = (1 / 2 : ℝ) ^ n A * (1 / 2 : ℝ) ^ n B := by
    norm_num [f, f₁, freq, univ_hap, a_ne_b, b_ne_a]
  have h₂ : f f₂ = (5 / 6 : ℝ) ^ n A * (1 / 6 : ℝ) ^ n B := by
    norm_num [f, f₂, freq, univ_hap, a_ne_b, b_ne_a]
  rw [h₁, h₂]
  norm_num [ENNReal.toReal_div]

private def ab : Counts Alleles := copies A 1 + copies B 1
private def aa : Counts Alleles := copies A 2

private theorem size_aaa : sampleSize (copies A 3) = 3 := by
  simp [size_two, copies, a_ne_b]

private theorem size_ab : sampleSize ab = 2 := by
  simp [size_two, ab, copies, Pi.add_apply, a_ne_b, b_ne_a]

private theorem size_aa : sampleSize aa = 2 := by
  simp [size_two, aa, copies, a_ne_b]

private theorem size_a : sampleSize (copies A 1) = 1 := by
  simp [size_two, copies, a_ne_b]

private theorem ab_drop_b : ab - copies B 1 = copies A 1 := by
  funext h
  obtain rfl | rfl := hap_eq h <;> simp [ab, copies, Pi.add_apply, Pi.sub_apply, a_ne_b,
    b_ne_a]

private theorem aa_drop_a : aa - copies A 1 = copies A 1 := by
  funext h
  obtain rfl | rfl := hap_eq h <;> simp [aa, copies, Pi.sub_apply, a_ne_b]

private theorem a_plus_a : copies A 1 + copies A 1 = aa := by
  funext h
  obtain rfl | rfl := hap_eq h <;> simp [aa, copies, Pi.add_apply, a_ne_b]

private theorem update_b : Function.update B 0 0 = A := by decide

-- Effective mutation rates are 1 from A to B and 3 from B to A.
private noncomputable def asym : MutationModel Alleles where
  rate := fun _ => 3
  transition := fun _ a b => if a = 0 then (if b = 0 then 2 / 3 else 1 / 3)
    else if b = 0 then 1 else 0
  stochastic := by
    intro l
    apply Matrix.mem_rowStochastic_iff_sum.mpr
    constructor
    · intro a b
      split_ifs <;> norm_num
    · intro a
      rw [Fin.sum_univ_two]
      by_cases ha : a = 0 <;> norm_num [ha, show (1 : Fin 2) ≠ 0 by decide]

private noncomputable def king : Measure I := Measure.dirac 0
private instance : IsFiniteMeasure king := by unfold king; infer_instance

private def eMut : Event Alleles := .inl (B, ⟨0, 0⟩)
private def eCoal : Event Alleles := .inr (A, 2)

private theorem ab_mut : predecessor ab eMut = aa := by
  simpa only [eMut, predecessor, update_b, ab_drop_b] using a_plus_a

private theorem aa_coal : predecessor aa eCoal = copies A 1 := by
  simpa only [eCoal, predecessor, Nat.reduceSub] using aa_drop_a

private theorem king_total_two : totalEventRate king asym 2 = 7 := by
  norm_num [totalEventRate, king, totalMergerRate_dirac_zero, asym, MutationModel.totalRate]

private theorem approx_lA : orderedLikelihood μ (copies A 1) = 3 / 4 := by
  rw [fixture_likelihood]
  norm_num [copies, a_ne_b]
private theorem approx_lAA : orderedLikelihood μ aa = 7 / 12 := by
  rw [fixture_likelihood]
  norm_num [aa, copies, a_ne_b]
private theorem approx_lAB : orderedLikelihood μ ab = 1 / 6 := by
  rw [fixture_likelihood]
  norm_num [ab, copies, Pi.add_apply, a_ne_b, b_ne_a]
private theorem approx_lBB : orderedLikelihood μ (copies B 2) = 1 / 12 := by
  rw [fixture_likelihood]
  norm_num [copies, b_ne_a]

private theorem approx_lB : orderedLikelihood μ (copies B 1) = 1 / 4 := by
  rw [fixture_likelihood]
  norm_num [copies, b_ne_a]

private theorem ab_drop_a : ab - copies A 1 = copies B 1 := by
  funext h
  obtain rfl | rfl := hap_eq h <;> simp [ab, copies, Pi.add_apply, Pi.sub_apply, a_ne_b, b_ne_a]

private theorem b_plus_b : copies B 1 + copies B 1 = copies B 2 := by
  funext h
  obtain rfl | rfl := hap_eq h <;> simp [copies, Pi.add_apply, b_ne_a]

private theorem qMut : exactProposal king asym μ ab eMut = 1 / 2 := by
  unfold exactProposal
  rw [size_ab, ite_eq_left (by decide), king_total_two]
  simp only [eMut, proposalWeight, compatibleRate, update_b, ab_drop_b, csd, a_plus_a,
    approx_lA, approx_lAA, show copies A 1 + copies B 1 = ab from rfl, approx_lAB]
  norm_num [ab, copies, Pi.add_apply, a_ne_b, asym, B]

-- All four mutation labels and both binary-merger labels at the mixed sample.
example : exactProposal king asym μ ab (.inl (A, ⟨0, 0⟩)) +
    exactProposal king asym μ ab (.inl (A, ⟨0, 1⟩)) +
    exactProposal king asym μ ab eMut +
    exactProposal king asym μ ab (.inl (B, ⟨0, 1⟩)) +
    exactProposal king asym μ ab (.inr (A, 2)) +
    exactProposal king asym μ ab (.inr (B, 2)) = 1 := by
  have haa : Function.update A 0 0 = A := by decide
  have hab : Function.update A 0 1 = B := by decide
  have hbb : Function.update B 0 1 = B := by decide
  have hba : copies B 1 + copies A 1 = ab := by rw [add_comm]; rfl
  rw [qMut]
  simp only [exactProposal, size_ab, ite_eq_left (by decide : 1 < 2), king_total_two,
    proposalWeight, compatibleRate, haa, hab, hbb, ab_drop_a, ab_drop_b, csd, hba, b_plus_b,
    approx_lB, approx_lA, approx_lBB, show copies A 1 + copies B 1 = ab from rfl, approx_lAB]
  norm_num [ab, copies, Pi.add_apply, a_ne_b, b_ne_a, asym, A, B]

private theorem qCoal : exactProposal king asym μ aa eCoal = 9 / 49 := by
  unfold exactProposal
  rw [size_aa, ite_eq_left (by decide), king_total_two]
  simp only [eCoal, proposalWeight, compatibleRate, Nat.reduceSub, size_aa,
    show predecessor aa (.inr (A, 2)) = copies A 1 from aa_coal, csd, a_plus_a, approx_lAA,
    approx_lA]
  norm_num [aa, copies, king, mergerRate_dirac_zero]

private theorem fixture_history_proposal : historyProposal king asym μ ab [eMut, eCoal] = 9 / 98 := by
  norm_num [historyProposal, ab_mut, aa_coal, qMut, qCoal, size_a]

private noncomputable def mixed : Measure I :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 2 : ℝ≥0∞) • Measure.dirac 1

private theorem half_finite : (1 / 2 : ℝ≥0∞) ≠ ∞ := by finiteness

private instance : IsFiniteMeasure mixed := by
  unfold mixed
  let _ := (Measure.dirac (0 : I)).smul_finite half_finite
  let _ := (Measure.dirac (1 : I)).smul_finite half_finite
  infer_instance

private theorem mixed_moment (p q : ℕ) :
    (∫ x : I, (x : ℝ) ^ p * (1 - (x : ℝ)) ^ q ∂mixed) =
      (1 / 2 : ℝ) * (0 ^ p * 1 ^ q) + (1 / 2 : ℝ) * (1 ^ p * 0 ^ q) := by
  unfold mixed
  have h (x : I) : Integrable (fun y : I => (y : ℝ) ^ p * (1 - (y : ℝ)) ^ q)
      ((1 / 2 : ℝ≥0∞) • Measure.dirac x) :=
    (integrable_dirac eNorm_lt_top).smul_measure half_finite
  rw [integral_add_measure (h 0) (h 1), integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac]
  norm_num [ENNReal.toReal_div]

private theorem mixed₂ : mergerRate mixed 3 2 = 1 / 2 := by
  rw [mergerRate_of_le mixed (by decide : 2 ≤ 2) (by decide : 2 ≤ 3), mixed_moment]
  norm_num

private theorem mixed₃ : mergerRate mixed 3 3 = 1 / 2 := by
  rw [mergerRate_of_le mixed (by decide : 2 ≤ 3) (by decide : 3 ≤ 3), mixed_moment]
  norm_num

private theorem mixed_trunk_rate_aa : trunkRate mixed aa = 2 / 3 := by
  rw [trunkRate, size_aa, totalMergerRate]
  have hk : Icc (2 : ℕ) 3 = {2, 3} := by decide
  norm_num [hk, mixed₂, mixed₃]

private noncomputable def noMutation : MutationModel Alleles where
  rate := fun _ => 0
  transition := fun _ => 1
  stochastic := fun _ => one_mem _

example : trunkCsd mixed noMutation aa A = 1 := by
  rw [trunkCsd_of_rate_zero mixed noMutation (fun _ => rfl) aa (by
    rw [mixed_trunk_rate_aa]
    norm_num)]
  unfold trunkFrequencies
  rw [size_aa]
  norm_num [aa, copies]

example : trunkCsd mixed noMutation (copies A 1) A = 1 := by
  have hα : trunkRate mixed (copies A 1) = 1 / 2 := by
    rw [trunkRate, size_a, totalMergerRate]
    have h22 : mergerRate mixed 2 2 = 1 := by
      rw [mergerRate_of_le mixed (by decide : 2 ≤ 2) (by decide : 2 ≤ 2), mixed_moment]
      norm_num
    have hk : Icc (2 : ℕ) 2 = {2} := by decide
    norm_num [hk, h22]
  rw [trunkCsd_of_rate_zero mixed noMutation (fun _ => rfl) _ (by rw [hα]; norm_num)]
  unfold trunkFrequencies
  rw [size_a]
  norm_num [copies]

-- At a one-lineage root no further approximate proposal event is taken.
example : trunkProposal mixed noMutation (copies A 1) (.inr (A, 2)) = 0 := by
  norm_num [trunkProposal, trunkProposalWith, size_a]

-- Unlike Kingman, the mixed measure assigns a positive weight to a three-merger.
example : compatibleRate mixed asym (copies A 3) (.inr (A, 3)) = 1 / 2 := by
  have hsz : sampleSize (copies A 3) = 3 := by simp [size_two, copies, a_ne_b]
  change ↑(((copies A 3) A).choose 3) * mergerRate mixed (sampleSize (copies A 3)) 3 = _
  rw [hsz, mixed₃]
  norm_num [copies]

example : predecessor (copies A 3) (.inr (A, 3)) = copies A 1 := by
  funext h
  obtain rfl | rfl := hap_eq h <;> simp [predecessor, copies, Pi.sub_apply, a_ne_b]

-- From a homogeneous A trunk, the j-step A coordinate is a sum of two geometric terms.
-- The mutation-event matrix is [[2,1],[3,0]], with stationary row (3/4,1/4) and
-- remaining row eigenvector (1/4,-1/4) of eigenvalue -1.
private def colPair (a b : ℝ) : H → ℝ := fun h => if h = A then a else b

private theorem asym_matrix (g h : H) :
    asym.eventRate g h = if g = A then (if h = A then 2 else 1)
      else if h = A then 3 else 0 := by
  have haa : Function.update A 0 0 = A := by decide
  have hab : Function.update A 0 1 = B := by decide
  have hbb : Function.update B 0 1 = B := by decide
  obtain rfl | rfl := hap_eq g <;> obtain rfl | rfl := hap_eq h <;>
    norm_num [MutationModel.eventRate, Fin.sum_univ_two, haa, hab, update_b, hbb, asym, A, B,
      a_ne_b, b_ne_a, show (1 : Fin 2) ≠ 0 by decide]

private theorem asym_pow (v : ℝ) (j : ℕ) :
    colPair 1 0 ᵥ* ((v • asym.eventRate) ^ j) =
      colPair (3 / 4 * (3 * v) ^ j + 1 / 4 * (-v) ^ j)
        (1 / 4 * (3 * v) ^ j - 1 / 4 * (-v) ^ j) := by
  induction j with
  | zero => norm_num
  | succ j ih =>
    rw [pow_succ, ← Matrix.vecMul_vecMul, ih]
    funext h
    obtain rfl | rfl := hap_eq h <;>
      simp [Matrix.vecMul_apply_eq_sum, univ_hap, colPair, asym_matrix, Matrix.smul_apply,
        a_ne_b, b_ne_a, pow_succ] <;> ring

private theorem csd_homogeneous_A (Λ : Measure I) [IsFiniteMeasure Λ]
    (m : ℕ) (hm : 0 < m) (α : ℝ) (hα : 0 < α) (hr : trunkRate Λ (copies A m) = α) :
    trunkCsd Λ asym (copies A m) A = (α + 3) / (α + 4) ∧
      trunkCsd Λ asym (copies A m) B = 1 / (α + 4) := by
  have hsz : sampleSize (copies A m) = m := by simp [size_two, copies, a_ne_b]
  have hfreq : trunkFrequencies (copies A m) = colPair 1 0 := by
    funext h
    unfold trunkFrequencies
    rw [hsz]
    obtain rfl | rfl := hap_eq h
    · simp [colPair, copies, Nat.ne_of_gt hm]
    · simp [colPair, copies, b_ne_a]
  have ht : asym.totalRate = 3 := by norm_num [MutationModel.totalRate, asym]
  let v : ℝ := (3 + α)⁻¹
  have hv : 0 < v := by dsimp [v]; positivity
  have h3v : 3 * v < 1 := by
    dsimp [v]
    rw [← div_eq_mul_inv, div_lt_one (by positivity)]
    linarith
  have hv' : v < 1 := by linarith
  have hs : Summable (fun j : ℕ => (3 * v) ^ j) :=
    summable_geometric_of_lt_one (by positivity) h3v
  have ht' : Summable (fun j : ℕ => (-v) ^ j) :=
    summable_geometric_of_abs_lt_one (by simpa [abs_of_pos hv] using hv')
  have hsval : (∑' j : ℕ, (3 * v) ^ j) = (1 - 3 * v)⁻¹ := by
    exact tsum_geometric_of_lt_one (by positivity) h3v
  have htval : (∑' j : ℕ, (-v) ^ j) = (1 - -v)⁻¹ := by
    exact tsum_geometric_of_abs_lt_one (by simpa [abs_of_pos hv] using hv')
  simp only [trunkCsd, hr, ht, hfreq]
  change (∑' j : ℕ, α / (3 + α) * (colPair 1 0 ᵥ* ((v • asym.eventRate) ^ j)) A) = _ ∧
    (∑' j : ℕ, α / (3 + α) * (colPair 1 0 ᵥ* ((v • asym.eventRate) ^ j)) B) = _
  simp only [asym_pow, colPair, ite_true, ite_eq_right b_ne_a, tsum_mul_left]
  rw [(hs.mul_left (3 / 4 : ℝ)).tsum_add (ht'.mul_left (1 / 4 : ℝ)),
    (hs.mul_left (1 / 4 : ℝ)).tsum_sub (ht'.mul_left (1 / 4 : ℝ))]
  simp only [tsum_mul_left, hsval, htval]
  have hden : 3 + α ≠ 0 := by positivity
  have hden' : α + 4 ≠ 0 := by positivity
  have hα' : α ≠ 0 := ne_of_gt hα
  have h₁ : 1 - 3 * v = α / (3 + α) := by
    dsimp [v]
    field_simp
    ring
  have h₂ : 1 - -v = (α + 4) / (3 + α) := by
    dsimp [v]
    field_simp
    ring
  rw [h₁, h₂]
  constructor <;> (field_simp; ring)

private theorem homogeneous_fixture (π : Counts Alleles → H → ℝ) (h : H) (n : Counts Alleles)
    (k : ℕ) (hk : 0 < k) : homogeneousCsd π (copies h k) n = repeatedCsd π n h k := by
  have hsize : sampleSize (copies h k) = k := by
    obtain rfl | rfl := hap_eq h <;> simp [size_two, copies, a_ne_b, b_ne_a]
  have hd (g : H) (hg : g ≠ h) : copies h k ≠ copies g k := by
    intro he
    have hx := congrFun he h
    simp [copies, hg] at hx
    omega
  unfold homogeneousCsd
  rw [hsize, ite_eq_right hk.ne', Finset.sum_eq_single_of_mem h (Finset.mem_univ _)]
  · simp
  · intro g _ hg
    simp [hd g hg]

private theorem fixture_triple_proposal (Λ₀ : Measure I) [IsFiniteMeasure Λ₀]
    (qa qb ra : ℝ) (hqa₀ : qa ≠ 0) (hqa : trunkCsd Λ₀ asym aa A = qa)
    (hqb : trunkCsd Λ₀ asym aa B = qb) (hra : trunkCsd Λ₀ asym (copies A 1) A = ra) :
    trunkProposalWith mixed Λ₀ asym (copies A 3) (.inr (A, 3)) =
      ((1 / 2) / (ra * qa)) / (6 + 9 * (qb / qa) + (3 / 2) / qa + (1 / 2) / (ra * qa)) := by
  have hdrop : copies A 3 - copies A 1 = aa := by
    funext h
    obtain rfl | rfl := hap_eq h <;> simp [aa, copies, Pi.sub_apply, a_ne_b]
  have hdrop₂ : copies A 3 - copies A 2 = copies A 1 := by
    funext h
    obtain rfl | rfl := hap_eq h <;> simp [copies, Pi.sub_apply, a_ne_b]
  have hzero (h : H) : copies h 0 = (0 : Counts Alleles) := by simp [copies]
  have haa : Function.update A 0 0 = A := by decide
  have hab : Function.update A 0 1 = B := by decide
  have hk : Icc (2 : ℕ) 3 = {2, 3} := by decide
  unfold trunkProposalWith
  simp only [size_aaa, ite_eq_left (by decide : 1 < 3)]
  simp only [univ_hap, Finset.sum_insert (by simp [a_ne_b] : A ∉ ({B} : Finset H)),
    Finset.sum_singleton, Fin.sum_univ_one, Fin.sum_univ_two]
  have hkB : Icc 2 (copies A 3 B) = ∅ := by simp [copies, a_ne_b]
  have hkA : Icc 2 (copies A 3 A) = {2, 3} := by simpa [copies] using hk
  simp only [hkA, hkB, Finset.sum_empty, Finset.sum_insert (by decide : 2 ∉ ({3} : Finset ℕ)),
    Finset.sum_singleton, proposalWeight, compatibleRate, size_aaa, mixed₂, mixed₃,
    predecessor, Nat.reduceSub, hdrop, hdrop₂, haa, hab]
  simp only [homogeneous_fixture _ _ _ 1 (by decide), homogeneous_fixture _ _ _ 2 (by decide),
    repeatedCsd, Finset.prod_range_succ, Finset.prod_range_zero, hzero, add_zero, one_mul,
    hqa, hqb, hra, a_plus_a]
  norm_num [copies, a_ne_b, asym, A, Fin.zero_eta, div_self hqa₀,
    show (1 : Fin 2) ≠ 0 by decide]
  ring

-- Both proposals use the same genuine three-merger rate. Only the CSD measure changes.
example : trunkProposalWith mixed king asym (copies A 3) (.inr (A, 3)) = 5 / 68 ∧
    trunkProposalWith mixed mixed asym (copies A 3) (.inr (A, 3)) = 3 / 41 := by
  have hα : trunkRate mixed (copies A 1) = 1 / 2 := by
    rw [trunkRate, size_a, totalMergerRate]
    have h22 : mergerRate mixed 2 2 = 1 := by
      rw [mergerRate_of_le mixed (by decide : 2 ≤ 2) (by decide : 2 ≤ 2), mixed_moment]
      norm_num
    norm_num [show Icc (2 : ℕ) 2 = {2} by decide, h22]
  have ki₁ := csd_homogeneous_A king 1 (by decide) (1 / 2) (by norm_num) (by
    unfold king
    rw [trunkRate_dirac_zero, size_a]
    norm_num)
  have ki₂ := csd_homogeneous_A king 2 (by decide) 1 (by norm_num) (by
    unfold king
    rw [trunkRate_dirac_zero, ← show aa = copies A 2 from rfl, size_aa]
    norm_num)
  have mx₁ := csd_homogeneous_A mixed 1 (by decide) (1 / 2) (by norm_num) hα
  have mx₂ := csd_homogeneous_A mixed 2 (by decide) (2 / 3) (by norm_num) mixed_trunk_rate_aa
  constructor
  · rw [fixture_triple_proposal king _ _ _ (by norm_num) ki₂.1 ki₂.2 ki₁.1]
    norm_num
  · rw [fixture_triple_proposal mixed _ _ _ (by norm_num) mx₂.1 mx₂.2 mx₁.1]
    norm_num

private theorem caa : compatibleRate king asym aa eCoal = 1 := by
  change (↑((aa A).choose 2) : ℝ) * mergerRate king (sampleSize aa) 2 = 1
  rw [size_aa]
  norm_num [aa, copies, king, mergerRate_dirac_zero]

private theorem fixture_history_weight : historyWeight king asym μ ab [eMut, eCoal] = 3 / 196 := by
  simp only [historyWeight, size_ab, size_aa, ab_mut, aa_coal, size_a,
    ite_eq_left (by decide : 1 < 2), king_total_two, approx_lA, caa]
  norm_num [eMut, compatibleRate, ab, copies, Pi.add_apply, a_ne_b, asym, B]

example : historyWeight king asym μ ab [eMut, eCoal] /
    historyProposal king asym μ ab [eMut, eCoal] = orderedLikelihood μ ab := by
  rw [fixture_history_weight, fixture_history_proposal, approx_lAB]
  norm_num
