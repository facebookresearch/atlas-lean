/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Process.PoissonProcess
import MathlibExt.Probability.ExponentialClockWindowKernel
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # Avoidance probabilities of the descendants of a Yule immigrant -/

open MeasureTheory ProbabilityTheory PoissonProcess Set Real
open scoped ENNReal

namespace Domains.Biology.PopulationGenetics.YuleImmigration

private lemma prod_rates (n : ℕ) : (∏ i ∈ Finset.range n, (1 + (i : ℝ))) = n.factorial := by
  simpa [add_comm] using (show (∏ i ∈ Finset.range n, ((i : ℝ) + 1)) = n.factorial by
    exact_mod_cast Finset.prod_range_add_one_eq_factorial n)

private lemma birth_gap_avoids {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : ℕ → Ω → ℝ} (hw : ∀ i : ℕ, HasLaw (W i) (expMeasure (i+1)) P)
    (hi : iIndepFun W P) (a b : ℝ) (hab : a ≤ b) {U : Set ℝ} (hU : MeasurableSet U) (n : ℕ) :
    P {ω | (a + arrivalTime W n ω ≤ b ∧ b < a + arrivalTime W (n+1) ω) ∧
      ∀ j < n, a + arrivalTime W (j+1) ω ∉ U} =
      ENNReal.ofReal (exp (a - b) * (exp (-b) * ∫ x in a..b, Uᶜ.indicator exp x) ^ n) := by
  classical
  let g : ℝ → ℝ := Uᶜ.indicator 1
  have hm : Measurable g := measurable_const.indicator hU.compl
  have h0 (x : ℝ) : 0 ≤ g x := indicator_nonneg (fun _ _ ↦ zero_le_one) _
  have hInt (l u : ℝ) : IntervalIntegrable g volume l u := by
    rw [intervalIntegrable_iff]
    exact (integrableOn_const (C := (1 : ℝ)) (s := Set.uIoc l u)
      (by simp : volume (Set.uIoc l u) ≠ ∞)).indicator hU.compl
  have hg (x : ℝ) : exp x * g x = Uᶜ.indicator exp x := by by_cases hx : x ∈ U <;> simp [g, hx]
  have h := ExponentialClock.lintegral_weighted_birth_gap (r := 1) (δ := 1) zero_lt_one zero_le_one
    (fun i ↦ by simpa [add_comm] using hw i) hi hm h0 hInt n a b hab
  let A := {ω | (a + arrivalTime W n ω ≤ b ∧ b < a + arrivalTime W (n+1) ω) ∧
    ∀ j < n, a + arrivalTime W (j+1) ω ∉ U}
  have hS (j : ℕ) : AEMeasurable (fun ω ↦ a + arrivalTime W j ω) P := by
    apply AEMeasurable.const_add
    change AEMeasurable (fun ω ↦ ∑ i ∈ Finset.range j, W i ω) P
    simpa only [← Finset.sum_apply] using
      Finset.aemeasurable_sum (Finset.range j) (fun l _ ↦ (hw l).aemeasurable)
  have hA : NullMeasurableSet A P := by
    dsimp only [A]
    rw [Set.ofPred_and]
    apply NullMeasurableSet.inter
    · exact (nullMeasurableSet_le (hS n) aemeasurable_const).inter
        (nullMeasurableSet_lt aemeasurable_const (hS (n+1)))
    · simp only [Set.ofPred_forall]
      exact NullMeasurableSet.iInter fun j ↦ NullMeasurableSet.iInter fun _ ↦
        (hS (j+1)).nullMeasurableSet_preimage hU.compl
  rw [← lintegral_indicator_one₀ hA]
  convert h using 1
  · apply lintegral_congr
    intro ω
    by_cases hf : a + arrivalTime W n ω ≤ b ∧ b < a + arrivalTime W (n+1) ω
    · by_cases hu : ∀ j < n, a + arrivalTime W (j+1) ω ∉ U
      · rw [indicator_of_mem (show ω ∈ A from ⟨hf, hu⟩), ite_eq_left hf]
        change 1 = _
        symm
        exact Finset.prod_eq_one fun j hj ↦ by simp [g, hu j (Finset.mem_range.mp hj)]
      · obtain ⟨j, hj, hjU⟩ : ∃ j < n, a + arrivalTime W (j+1) ω ∈ U := by simpa using hu
        rw [indicator_of_notMem (show ω ∉ A from fun h ↦ h.2 j hj hjU), ite_eq_left hf]
        symm
        exact Finset.prod_eq_zero (Finset.mem_range.mpr hj) (by simp [g, hjU])
    · simp [A, hf]
  · simp only [one_mul, mul_one, hg, prod_rates, mul_pow]
    rw [div_self (by positivity : (n.factorial : ℝ) ≠ 0), one_mul]
    have he : exp (a - (1 + (n:ℝ))*b) = exp (a-b) * exp (-b) ^ n := by
      rw [← exp_nat_mul, ← exp_add]; congr 1; ring
    rw [he]; ring_nf

/-- For an immigrant founded at time `a ≤ b`, the probability that **none of its subsequent
births** through time `b` fall in a measurable set `U` is
`exp a / (exp a + ∫[a,b] 1_U(x) exp(x) dx)`. The founding birth is not included.
The holding times starting with the founding member are independent exponentials with respective
rates `1, 2, …`.

Sources: derived here from the Yule model of da Silva, Jamshidpey and Tavaré, *Another view of
sequential sampling in the birth process with immigration*, arXiv:2210.07307v2, §2. Specializing
to one or two time windows gives the individual-family probabilities integrated in §3, Lemmas 1–2.
-/
public theorem prob_no_descendant_birth {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {W : ℕ → Ω → ℝ} (hw : ∀ i : ℕ, HasLaw (W i) (expMeasure (i+1)) P)
    (hi : iIndepFun W P) (a b : ℝ) (hab : a ≤ b) {U : Set ℝ} (hU : MeasurableSet U) :
    P.real {ω | ∀ j, a + arrivalTime W (j+1) ω ≤ b → a + arrivalTime W (j+1) ω ∉ U} =
      exp a / (exp a + ∫ x in a..b, U.indicator exp x) := by
  classical
  let S (n : ℕ) (ω : Ω) := a + arrivalTime W n ω
  let A (V : Set ℝ) (n : ℕ) := {ω | (S n ω ≤ b ∧ b < S (n+1) ω) ∧ ∀ j < n, S (j+1) ω ∉ V}
  have hS (j : ℕ) : AEMeasurable (S j) P := by
    apply AEMeasurable.const_add
    change AEMeasurable (fun ω ↦ ∑ i ∈ Finset.range j, W i ω) P
    simpa only [← Finset.sum_apply] using
      Finset.aemeasurable_sum (Finset.range j) (fun l _ ↦ (hw l).aemeasurable)
  have hm : ∀ᵐ ω ∂P, Monotone (fun n ↦ S n ω) := by
    have hp : ∀ᵐ ω ∂P, ∀ i, 0 < W i ω := ae_all_iff.mpr fun i ↦ by
      have h := ae_interarrival_pos (r := (i : NNReal) + 1) (by positivity)
        (T := fun _ : ℕ ↦ W i) (P := P) (fun _ ↦ by simpa using hw i)
      filter_upwards [h] with ω hω using hω 0
    filter_upwards [hp] with ω hω j k hjk using add_le_add_right
      (arrivalTime_mono W ω (fun i ↦ (hω i).le) hjk) a
  have hmass (V : Set ℝ) (hV : MeasurableSet V) :
      P.real (⋃ n, A V n) = exp (a-b) * (1 - exp (-b) * ∫ x in a..b, Vᶜ.indicator exp x)⁻¹ := by
    have hA (n : ℕ) : NullMeasurableSet (A V n) P := by
      dsimp only [A]
      rw [Set.ofPred_and]
      apply NullMeasurableSet.inter
      · exact (nullMeasurableSet_le (hS n) aemeasurable_const).inter
          (nullMeasurableSet_lt aemeasurable_const (hS (n+1)))
      · simp only [Set.ofPred_forall]
        exact NullMeasurableSet.iInter fun j ↦ NullMeasurableSet.iInter fun _ ↦
          (hS (j+1)).nullMeasurableSet_preimage hV.compl
    have hd : Pairwise (Function.onFun (AEDisjoint P) (A V)) := by
      intro i j hij
      apply measure_mono_null_ae (t := ∅) _ measure_empty
      filter_upwards [hm] with ω hω ⟨hi', hj'⟩
      rcases lt_or_gt_of_ne hij with h | h
      · exact (hi'.1.2.not_ge ((hω h).trans hj'.1.1)).elim
      · exact (hj'.1.2.not_ge ((hω h).trans hi'.1.1)).elim
    let I : ℝ := ∫ x in a..b, Vᶜ.indicator exp x
    have hI : 0 ≤ I := intervalIntegral.integral_nonneg hab (fun x _ ↦
      indicator_nonneg (fun y _ ↦ (exp_pos y).le) x)
    have hIi : IntervalIntegrable (Vᶜ.indicator exp) volume a b := by
      exact ⟨continuous_exp.integrableOn_Icc.mono_set Ioc_subset_Icc_self |>.indicator hV.compl,
        continuous_exp.integrableOn_Icc.mono_set Ioc_subset_Icc_self |>.indicator hV.compl⟩
    have hle : I ≤ exp b - exp a := by
      rw [← integral_exp]
      exact intervalIntegral.integral_mono_on hab hIi (continuous_exp.intervalIntegrable _ _)
        (fun x _ ↦ by by_cases h : x ∈ V <;> simp [h, (exp_pos x).le])
    have hz : exp (-b) * I < 1 := by
      rw [exp_neg, inv_mul_lt_iff₀ (exp_pos b)]; linarith [exp_pos a]
    have hgeom := (hasSum_geometric_of_lt_one (mul_nonneg (exp_pos (-b)).le hI) hz).mul_left
      (exp (a-b))
    rw [measureReal_def, measure_iUnion₀ hd hA, ENNReal.tsum_toReal_eq fun _ ↦ measure_ne_top _ _]
    convert hgeom.tsum_eq using 1
    apply tsum_congr
    intro n
    rw [show P (A V n) = _ from birth_gap_avoids hw hi a b hab hV n, ENNReal.toReal_ofReal]
    dsimp only [I] at hI
    positivity
  have hfull := hmass ∅ MeasurableSet.empty
  have h1 : P.real (⋃ n, A ∅ n) = 1 := by
    rw [hfull]; simp only [compl_empty, indicator_univ, integral_exp, exp_neg, exp_sub]
    field_simp
    ring
  have hgood : ∀ᵐ ω ∂P, ω ∈ ⋃ n, A ∅ n := by
    change (⋃ n, A ∅ n) ∈ ae P
    have hmeas (n : ℕ) : NullMeasurableSet (A ∅ n) P := by
      have he : A ∅ n = {ω | S n ω ≤ b} ∩ {ω | b < S (n+1) ω} := by ext ω; simp [A]
      rw [he]
      exact (nullMeasurableSet_le (hS n) aemeasurable_const).inter
        (nullMeasurableSet_lt aemeasurable_const (hS (n+1)))
    apply (mem_ae_iff_prob_eq_one₀ (NullMeasurableSet.iUnion hmeas)).2
    simpa only [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _), ENNReal.ofReal_one]
      using congrArg ENNReal.ofReal h1
  have heq : {ω | ∀ j, S (j+1) ω ≤ b → S (j+1) ω ∉ U} =ᵐ[P] ⋃ n, A U n := by
    filter_upwards [hm, hgood] with ω hω hω'
    obtain ⟨n, hn⟩ := mem_iUnion.mp hω'
    constructor
    · intro h; exact mem_iUnion.mpr ⟨n, hn.1, fun j hj ↦ h j ((hω hj).trans hn.1.1)⟩
    · intro h j hj
      obtain ⟨l, hl⟩ := mem_iUnion.mp h
      exact hl.2 j (by by_contra! hbad; exact hl.1.2.not_ge ((hω (by omega)).trans hj))
  rw [measureReal_congr heq, hmass U hU]
  have hUi : IntervalIntegrable (U.indicator exp) volume a b := by
    exact ⟨continuous_exp.integrableOn_Icc.mono_set Ioc_subset_Icc_self |>.indicator hU,
      continuous_exp.integrableOn_Icc.mono_set Ioc_subset_Icc_self |>.indicator hU⟩
  have hVi : IntervalIntegrable (Uᶜ.indicator exp) volume a b := by
    exact ⟨continuous_exp.integrableOn_Icc.mono_set Ioc_subset_Icc_self |>.indicator hU.compl,
      continuous_exp.integrableOn_Icc.mono_set Ioc_subset_Icc_self |>.indicator hU.compl⟩
  have hsum := intervalIntegral.integral_add hUi hVi
  have hpoint (x : ℝ) : U.indicator exp x + Uᶜ.indicator exp x = exp x := by
    by_cases hx : x ∈ U <;> simp [hx]
  simp only [hpoint, integral_exp] at hsum
  have hnon : 0 ≤ ∫ x in a..b, U.indicator exp x := intervalIntegral.integral_nonneg hab
    fun x _ ↦ indicator_nonneg (fun y _ ↦ (exp_pos y).le) x
  rw [exp_sub, exp_neg]
  generalize (∫ x in a..b, U.indicator exp x) = s at *
  generalize (∫ x in a..b, Uᶜ.indicator exp x) = t at *
  have hpos := exp_pos b
  have hpa := exp_pos a
  rw [show t = exp b - (exp a+s) by linarith only [hsum]]
  field_simp
  rw [sub_sub_cancel, div_self (by positivity)]

end Domains.Biology.PopulationGenetics.YuleImmigration
