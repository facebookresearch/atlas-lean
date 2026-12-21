/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.StationarySymbolReturnIdentity
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

open MeasureTheory Set Function
open scoped ENNReal

-- The two-cycle visits both letters from every start, so its mean return time is two,
-- for any invariant probability law. The hypothesis does not supply its return times.
open scoped Classical in
example (μ : Measure Bool) [IsProbabilityMeasure μ]
    (mp : MeasurePreserving Bool.not μ μ) :
    (∫⁻ w : Bool, ∑' n : ℕ, (if ∀ j < n, Bool.not^[j+1] w ≠ w then 1 else 0 : ℝ≥0∞) ∂μ) = 2 := by
  have h := InformationTheory.stationary_symbol_return_identity μ Bool.not mp id
    (fun a => measurableSet_singleton a)
  have visit (a : Bool) : μ {w : Bool | ∃ k : ℕ,id (Bool.not^[k] w)=a} = 1 := by
    have eq : {w : Bool | ∃ k : ℕ,id (Bool.not^[k] w)=a} = univ := by
      apply eq_univ_of_forall;intro w
      by_cases hw : w=a
      · exact ⟨0,hw⟩
      · exact ⟨1,by cases w <;> cases a <;> simp_all⟩
    rw [eq,measure_univ]
  have eq := h.2.2.1 visit
  simp only [Fintype.card_bool,Nat.cast_ofNat,id_eq] at eq
  rw [←eq];apply lintegral_congr;intro w;apply tsum_congr;intro n
  split_ifs <;> rfl

-- A nonergodic invariant law: mass `1/2` on the fixed state `0` (letter `0`), and mass `1/4`
-- on each state of the two-cycle `1 ↔ 2` (letters `0` and `1`). Letter `2` is never used.
private noncomputable def μ3 : Measure (Fin 3) :=
  (2⁻¹ : ℝ≥0∞) • Measure.dirac 0 + (4⁻¹ : ℝ≥0∞) • Measure.dirac 1 +
    (4⁻¹ : ℝ≥0∞) • Measure.dirac 2

private def T3 : Fin 3 → Fin 3 := ![0, 2, 1]

private def X3 : Fin 3 → Fin 3 := ![0, 0, 1]

private lemma μ3_apply (s : Set (Fin 3)) : μ3 s =
    s.indicator (fun _ => (2⁻¹ : ℝ≥0∞)) 0 + s.indicator (fun _ => (4⁻¹ : ℝ≥0∞)) 1 +
      s.indicator (fun _ => (4⁻¹ : ℝ≥0∞)) 2 := by
  simp [μ3, Set.indicator]

private lemma quarters : (4⁻¹ : ℝ≥0∞) + 4⁻¹ = 2⁻¹ := by
  rw [← ENNReal.toReal_eq_toReal_iff' (by simp) (by simp), ENNReal.toReal_add (by simp) (by simp)]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  norm_num

private instance : IsProbabilityMeasure μ3 :=
  ⟨by rw [μ3_apply]; simp [add_assoc, quarters, ENNReal.inv_two_add_inv_two]⟩

private lemma mp3 : MeasurePreserving T3 μ3 μ3 := by
  refine ⟨Measurable.of_discrete, ?_⟩
  ext s hs
  rw [Measure.map_apply Measurable.of_discrete hs, μ3_apply, μ3_apply]
  have e0 : (0 : Fin 3) ∈ T3 ⁻¹' s ↔ (0 : Fin 3) ∈ s := Iff.rfl
  have e1 : (1 : Fin 3) ∈ T3 ⁻¹' s ↔ (2 : Fin 3) ∈ s := Iff.rfl
  have e2 : (2 : Fin 3) ∈ T3 ⁻¹' s ↔ (1 : Fin 3) ∈ s := Iff.rfl
  classical
  simp only [Set.indicator_apply, e0, e1, e2]
  ring

private lemma visit3 :
    {w : Fin 3 | ∃ k : ℕ, X3 (T3^[k] w) = 0} = univ ∧
      {w : Fin 3 | ∃ k : ℕ, X3 (T3^[k] w) = 1} = {1, 2} ∧
      {w : Fin 3 | ∃ k : ℕ, X3 (T3^[k] w) = 2} = ∅ := by
  have fix (k : ℕ) : T3^[k] 0 = 0 := Function.iterate_fixed (by rfl) k
  have never (w : Fin 3) : X3 w ≠ 2 := by fin_cases w <;> decide
  refine ⟨?_, ?_, ?_⟩
  · apply eq_univ_of_forall; intro w; fin_cases w
    · exact ⟨0, rfl⟩
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
  · ext w; fin_cases w
    · simp [fix, X3]
    · exact iff_of_true ⟨1, rfl⟩ (by simp)
    · exact iff_of_true ⟨0, rfl⟩ (by simp)
  · ext w; simp [never]

-- The letter-`1` cylinder has mass `1/4`, but its unnormalised return-tail sum and its
-- visitation probability are both `1/2`; the unused letter `2` has visitation probability `0`;
-- and the mean return time is `3/2`, neither `2` (the used letters) nor `3` (the alphabet).
open scoped Classical in
example :
    μ3 {w | X3 w = 1} = 4⁻¹ ∧
    (∑' n : ℕ, μ3 {w | X3 w = 1 ∧ ∀ j < n, X3 (T3^[j+1] w) ≠ 1}) = 2⁻¹ ∧
    μ3 {w | ∃ k : ℕ, X3 (T3^[k] w) = 1} = 2⁻¹ ∧
    μ3 {w | ∃ k : ℕ, X3 (T3^[k] w) = 2} = 0 ∧
    (∫⁻ w, ∑' n : ℕ, (if ∀ j < n, X3 (T3^[j+1] w) ≠ X3 w then 1 else 0 : ℝ≥0∞) ∂μ3) =
      1 + 2⁻¹ := by
  have h := InformationTheory.stationary_symbol_return_identity μ3 T3 mp3 X3
    (fun _ => MeasurableSet.of_discrete)
  obtain ⟨v0, v1, v2⟩ := visit3
  have m1 : μ3 {w | ∃ k : ℕ, X3 (T3^[k] w) = 1} = 2⁻¹ := by
    rw [v1, μ3_apply]; simp [Set.indicator, quarters]
  have m2 : μ3 {w | ∃ k : ℕ, X3 (T3^[k] w) = 2} = 0 := by rw [v2, measure_empty]
  refine ⟨?_, (h.1 1).trans m1, m1, m2, ?_⟩
  · rw [μ3_apply]; simp [Set.indicator, X3]
  · have e := h.2.1
    simp only [Fin.sum_univ_three, m1, m2, v0, measure_univ, add_zero] at e
    rw [← e]; apply lintegral_congr; intro w; apply tsum_congr; intro n
    split_ifs <;> rfl
