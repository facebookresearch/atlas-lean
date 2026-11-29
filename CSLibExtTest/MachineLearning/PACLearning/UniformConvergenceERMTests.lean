/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.PACLearning.UniformConvergenceERM
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Tests for uniform convergence implies ERM learnability

Tightness and necessity probes for the nine theorems of
`CSLibExt.MachineLearning.PACLearning.UniformConvergenceERM`, using only the
public production API: the halved-accuracy bound is tight, the infimum form
needs no minimizer, ERM existence and nonnegativity cannot be dropped, and the
zero-one corollaries fire on concrete and abstract instances.
-/

namespace CSLibExtTest.MachineLearning.PACLearning

open MeasureTheory
open CSLibExt.MachineLearning.GeneralizationBounds (risk empiricalRisk
  approximationError)
open Cslib.MachineLearning.PACLearning
open scoped NNReal

/-! ### Tightness of the halved-accuracy lemma -/

open Classical in
private noncomputable def tieLoss (h : Bool) (z : ℝ) : ℝ :=
  if h then (if z = 0 then 1 else 0) else (if z = 0 then 0 else 1)

-- Risks are zero and one under the Dirac law at zero.
private theorem risk_tieLoss_false :
    risk tieLoss (Measure.dirac (0 : ℝ)) false = 0 := by
  rw [risk, integral_dirac]
  simp [tieLoss]

private theorem risk_tieLoss_true :
    risk tieLoss (Measure.dirac (0 : ℝ)) true = 1 := by
  rw [risk, integral_dirac]
  simp [tieLoss]

-- On the two-point sample both empirical risks tie at one half.
private def tieSample : Fin 2 → ℝ := ![0, 1]

private theorem emp_tieLoss_false :
    empiricalRisk tieLoss tieSample false = 1 / 2 := by
  rw [empiricalRisk, Fin.sum_univ_two]
  simp [tieLoss, tieSample]

private theorem emp_tieLoss_true :
    empiricalRisk tieLoss tieSample true = 1 / 2 := by
  rw [empiricalRisk, Fin.sum_univ_two]
  simp [tieLoss, tieSample]

-- The sample is one-half-representative: both deviations equal one half.
private theorem rep_tie :
    IsRepresentative (fun h : ↥(Set.univ : Set Bool) => tieLoss h)
      (Measure.dirac (0 : ℝ)) tieSample ((1 : ℝ) / 2) := by
  intro c
  refine ⟨integrable_dirac (by simp), ?_⟩
  obtain ⟨h, -⟩ := c
  cases h
  · show |empiricalRisk tieLoss tieSample false -
        risk tieLoss (Measure.dirac (0 : ℝ)) false| ≤ 1 / 2
    rw [emp_tieLoss_false, risk_tieLoss_false]
    norm_num
  · show |empiricalRisk tieLoss tieSample true -
        risk tieLoss (Measure.dirac (0 : ℝ)) true| ≤ 1 / 2
    rw [emp_tieLoss_true, risk_tieLoss_true]
    norm_num

-- The worse hypothesis is an ERM by the tie.
private theorem erm_tie_true :
    IsERM tieLoss Set.univ tieSample true := by
  refine ⟨Set.mem_univ _, fun h' _ => ?_⟩
  cases h'
  · rw [emp_tieLoss_true, emp_tieLoss_false]
  · rw [emp_tieLoss_true]

-- The lemma conclusion holds with equality and fails for any smaller accuracy.
example :
    risk tieLoss (Measure.dirac (0 : ℝ)) true =
      risk tieLoss (Measure.dirac (0 : ℝ)) false + 1 ∧
    ∀ ε' : ℝ, ε' < 1 →
      ¬ risk tieLoss (Measure.dirac (0 : ℝ)) true ≤
        risk tieLoss (Measure.dirac (0 : ℝ)) false + ε' := by
  have hlem := risk_le_add_of_isRepresentative_isERM tieLoss Set.univ
    (Measure.dirac (0 : ℝ)) tieSample 1 true rep_tie erm_tie_true
  have hpt := hlem false (Set.mem_univ _)
  constructor
  · exact le_antisymm hpt (by
      rw [risk_tieLoss_true, risk_tieLoss_false]
      norm_num)
  · intro ε' hε' hle
    rw [risk_tieLoss_true, risk_tieLoss_false] at hle
    linarith

/-! ### Non-attained infimum -/

open Classical in
private noncomputable def invLoss (n : ℕ) (z : ℝ) : ℝ :=
  if z = 0 then 1 / ((n : ℝ) + 1) else 0

-- Risks are one over n plus one under the Dirac law at zero.
private theorem risk_invLoss (n : ℕ) :
    risk invLoss (Measure.dirac (0 : ℝ)) n = 1 / ((n : ℝ) + 1) := by
  rw [risk, integral_dirac]
  simp [invLoss]

-- Off the Dirac point every empirical risk is zero, so zero is an ERM.
private def invSample : Fin 1 → ℝ := fun _ => 1

private theorem emp_invLoss (n : ℕ) :
    empiricalRisk invLoss invSample n = 0 := by
  rw [empiricalRisk, Fin.sum_univ_one]
  simp [invLoss, invSample]

private theorem erm_inv_zero :
    IsERM invLoss Set.univ invSample 0 := by
  refine ⟨Set.mem_univ _, fun n' _ => ?_⟩
  simp [emp_invLoss]

-- Deviations are one over n plus one, hence at most one.
private theorem rep_inv :
    IsRepresentative (fun h : ↥(Set.univ : Set ℕ) => invLoss h)
      (Measure.dirac (0 : ℝ)) invSample 1 := by
  intro c
  refine ⟨integrable_dirac (by simp), ?_⟩
  obtain ⟨n, -⟩ := c
  show |empiricalRisk invLoss invSample n -
      risk invLoss (Measure.dirac (0 : ℝ)) n| ≤ 1
  rw [emp_invLoss n, risk_invLoss n]
  have h0 : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
  have h1 : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 := by
    rw [div_le_one₀ (by positivity)]
    linarith
  rw [abs_le]
  constructor <;> linarith

-- The approximation error is zero: every positive real exceeds some risk.
private theorem approx_inv :
    approximationError invLoss (Measure.dirac (0 : ℝ)) Set.univ = 0 := by
  unfold approximationError
  have himg : risk invLoss (Measure.dirac (0 : ℝ)) '' Set.univ =
      Set.range (fun n : ℕ => 1 / ((n : ℝ) + 1)) := by
    rw [Set.image_congr (fun n _ => risk_invLoss n), Set.image_univ]
  rw [himg]
  apply csInf_eq_of_forall_ge_of_forall_gt_exists_lt
  · refine ⟨_, 0, rfl⟩
  · intro a ha
    obtain ⟨n, rfl⟩ := ha
    positivity
  · intro w hw
    obtain ⟨N, hN⟩ := exists_nat_gt w⁻¹
    have hw0 : (0 : ℝ) < w := hw
    refine ⟨1 / ((((N + 1 : ℕ)) : ℝ) + 1), ⟨N + 1, rfl⟩, ?_⟩
    have hcast : ((((N + 1 : ℕ)) : ℝ) + 1) = (N : ℝ) + 2 := by
      push_cast
      ring
    rw [hcast, div_lt_iff₀ (by positivity)]
    have hN2 : (N : ℝ) ≤ (N : ℝ) + 2 := by
      linarith
    have hN' : w⁻¹ < (N : ℝ) + 2 := lt_of_lt_of_le hN hN2
    have hmul := mul_lt_mul_of_pos_left hN' hw0
    rw [mul_inv_cancel₀ hw0.ne'] at hmul
    exact hmul

-- Approximation error zero is attained by none, and the infimum-form lemma
-- applies to the explicit ERM zero.
example :
    approximationError invLoss (Measure.dirac (0 : ℝ)) Set.univ = 0 ∧
    (∀ n : ℕ, risk invLoss (Measure.dirac (0 : ℝ)) n ≠ 0) ∧
    risk invLoss (Measure.dirac (0 : ℝ)) 0 ≤
      approximationError invLoss (Measure.dirac (0 : ℝ)) Set.univ + 2 := by
  have rep2 : IsRepresentative (fun h : ↥(Set.univ : Set ℕ) => invLoss h)
      (Measure.dirac (0 : ℝ)) invSample ((2 : ℝ) / 2) := by
    have h2 : ((2 : ℝ) / 2) = 1 := by norm_num
    rw [h2]
    exact rep_inv
  refine ⟨approx_inv, ?_, ?_⟩
  · intro n
    rw [risk_invLoss n]
    exact ne_of_gt (by positivity)
  · exact risk_le_approximationError_add_of_isRepresentative_isERM invLoss
      Set.univ (Measure.dirac (0 : ℝ)) invSample 2 0 rep2 erm_inv_zero

/-! ### ERM existence cannot be dropped -/

private noncomputable def constInvLoss (n : ℕ) (_ : ℝ) : ℝ :=
  1 / ((n : ℝ) + 1)

-- A constant loss has identical empirical and population risk.
private theorem emp_constInv {m : ℕ} [NeZero m] (n : ℕ) (S : Fin m → ℝ) :
    empiricalRisk constInvLoss S n = 1 / ((n : ℝ) + 1) := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  have hsum : ∑ _ : Fin m, (1 / ((n : ℝ) + 1)) =
      (m : ℝ) * (1 / ((n : ℝ) + 1)) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [empiricalRisk]
  simp only [constInvLoss]
  rw [hsum]
  field_simp

private theorem risk_constInv (n : ℕ) (D : Measure ℝ)
    [IsProbabilityMeasure D] :
    risk constInvLoss D n = 1 / ((n : ℝ) + 1) := by
  simp only [risk, constInvLoss, integral_const, probReal_univ, one_smul]

-- Zero deviation gives the uniform convergence property.
private theorem uc_constInv : HasUniformConvergence constInvLoss := by
  refine ⟨fun _ _ => 0, ?_⟩
  intro ε δ hε hδ D _ m _ _
  have hevent : {S : Fin m → ℝ | IsRepresentative constInvLoss D S ε} =
      Set.univ := by
    ext S
    simp only [Set.mem_ofPred_eq, Set.mem_univ, IsRepresentative, iff_true]
    intro n
    refine ⟨?_, ?_⟩
    · show Integrable (fun _ : ℝ => 1 / ((n : ℝ) + 1)) D
      exact integrable_const _
    · rw [emp_constInv, risk_constInv, sub_self, abs_zero]
      exact hε.1.le
  rw [hevent, probReal_univ]
  exact ⟨MeasurableSet.univ, by linarith [hδ.1]⟩

-- Yet no sample has an ERM: every candidate loses to its successor.
example : HasUniformConvergence constInvLoss ∧
    ∀ {m : ℕ} [NeZero m] (S : Fin m → ℝ),
      ¬∃ h, IsERM constInvLoss Set.univ S h := by
  refine ⟨uc_constInv, fun {m} _ S hmin => ?_⟩
  obtain ⟨h, -, hle⟩ := hmin
  have hlt := hle (h + 1) (Set.mem_univ _)
  rw [emp_constInv, emp_constInv] at hlt
  have hpos : (0 : ℝ) < (h : ℝ) + 1 := by positivity
  have hstep : (h : ℝ) + 1 < ((h + 1 : ℕ) : ℝ) + 1 := by
    have h1 : ((h + 1 : ℕ) : ℝ) = (h : ℝ) + 1 := by
      push_cast
      ring
    linarith [h1]
  have hcontra := one_div_lt_one_div_of_lt hpos hstep
  linarith [hlt, hcontra]

/-! ### Nonnegativity cannot be dropped -/

private noncomputable def negLoss (_ : Unit) (_ : ℝ) : ℝ := -1

private theorem emp_neg {m : ℕ} [NeZero m] (u : Unit) (S : Fin m → ℝ) :
    empiricalRisk negLoss S u = -1 := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  have hsum : ∑ _ : Fin m, (-1 : ℝ) = (m : ℝ) * (-1) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [empiricalRisk]
  simp only [negLoss]
  rw [hsum]
  field_simp

private theorem risk_neg (u : Unit) (D : Measure ℝ)
    [IsProbabilityMeasure D] :
    risk negLoss D u = -1 := by
  simp only [risk, negLoss, integral_const, probReal_univ, one_smul]

-- The constant negative loss has uniform convergence with zero deviation.
private theorem uc_neg : HasUniformConvergence negLoss := by
  refine ⟨fun _ _ => 0, ?_⟩
  intro ε δ hε hδ D _ m _ _
  have hevent : {S : Fin m → ℝ | IsRepresentative negLoss D S ε} =
      Set.univ := by
    ext S
    simp only [Set.mem_ofPred_eq, Set.mem_univ, IsRepresentative, iff_true]
    intro u
    refine ⟨?_, ?_⟩
    · show Integrable (fun _ : ℝ => (-1 : ℝ)) D
      exact integrable_const _
    · rw [emp_neg, risk_neg, sub_self, abs_zero]
      exact hε.1.le
  rw [hevent, probReal_univ]
  exact ⟨MeasurableSet.univ, by linarith [hδ.1]⟩

-- But the agnostic predicate fails: no loss is almost-everywhere nonnegative.
example : HasUniformConvergence negLoss ∧
    ∀ (m : ℕ) (ε δ : Set.Ioo (0 : ℝ≥0) 1),
      ¬ IsAgnosticPACLearnerFor negLoss m ε δ Set.univ Set.univ := by
  refine ⟨uc_neg, fun m ε δ h => ?_⟩
  obtain ⟨_, hA⟩ := h
  have hnn := (hA (Measure.dirac (0 : ℝ)) (Set.mem_univ _)).2.1 ()
    (Set.mem_univ _)
  rw [ae_iff] at hnn
  have hset : {a : ℝ | ¬ 0 ≤ negLoss () a} = Set.univ := by
    apply Set.eq_univ_of_forall
    intro _
    show ¬ (0 : ℝ) ≤ (-1 : ℝ)
    norm_num
  rw [hset, measure_univ] at hnn
  exact one_ne_zero hnn

/-! ### Nonvacuous zero-one instance: unit codomain -/

-- With unit labels every disagreement set is empty, so the loss is zero.
private theorem zeroOneLoss_unit (h : Bool → Unit) (z : Bool × Unit) :
    zeroOneLoss h z = 0 := by
  have hnot : z ∉ {p : Bool × Unit | h p.1 ≠ p.2} := by
    show ¬ h z.1 ≠ z.2
    intro hne
    exact hne (Subsingleton.elim _ _)
  unfold zeroOneLoss
  rw [Set.indicator_of_notMem hnot]

-- The subtype zero-one loss has the zero bound function.
private theorem uc_unit :
    IsUniformConvergenceBound
      (fun h : ↥(Set.univ : ConceptClass Bool Unit) =>
        zeroOneLoss (h : Bool → Unit))
      (fun _ _ => 0) := by
  intro ε δ hε hδ D _ m _ _
  have hevent : {S : Fin m → Bool × Unit |
      IsRepresentative (fun h : ↥(Set.univ : ConceptClass Bool Unit) =>
        zeroOneLoss (h : Bool → Unit)) D S ε} = Set.univ := by
    ext S
    simp only [Set.mem_ofPred_eq, Set.mem_univ, IsRepresentative, iff_true]
    intro c
    refine ⟨?_, ?_⟩
    · have hfun : zeroOneLoss (c : Bool → Unit) = fun _ => 0 :=
        funext (zeroOneLoss_unit _)
      show Integrable (zeroOneLoss (c : Bool → Unit)) D
      rw [hfun]
      exact integrable_const _
    · show |empiricalRisk zeroOneLoss S (c : Bool → Unit) -
        risk zeroOneLoss D (c : Bool → Unit)| ≤ ε
      have hemp : empiricalRisk zeroOneLoss S (c : Bool → Unit) = 0 := by
        rw [empiricalRisk]
        simp [zeroOneLoss_unit]
      have hrisk : risk zeroOneLoss D (c : Bool → Unit) = 0 := by
        have hfun : zeroOneLoss (c : Bool → Unit) = fun _ => 0 :=
          funext (zeroOneLoss_unit _)
        rw [risk, hfun]
        exact integral_zero _ _
      rw [hemp, hrisk, sub_self, abs_zero]
      exact hε.1.le
  rw [hevent, probReal_univ]
  exact ⟨MeasurableSet.univ, by linarith [hδ.1]⟩

-- The fixed-size corollary fires for the universal class.
example {m : ℕ} [NeZero m] (ε δ : Set.Ioo (0 : ℝ≥0) 1) :
    IsPACLearnerFor m ε δ (Set.univ : ConceptClass Bool Unit) Set.univ := by
  obtain ⟨A, hA⟩ := exists_isERMLearner_zeroOneLoss (m := m)
    (C := (Set.univ : ConceptClass Bool Unit)) Set.univ_nonempty
  exact isPACLearnerFor_of_isUniformConvergenceBound_zeroOneLoss (X := Bool)
    (Y := Unit) (m := m) ε δ (Set.univ : ConceptClass Bool Unit)
    (fun _ _ => 0) uc_unit (Nat.zero_le m) A hA

-- So does learnability.
example : IsPACLearnable (Set.univ : ConceptClass Bool Unit) Set.univ :=
  isPACLearnable_of_hasUniformConvergence_zeroOneLoss _ ⟨_, uc_unit⟩

-- At the zero bound function the sample complexity is at most one.
example (ε δ : Set.Ioo (0 : ℝ≥0) 1) :
    sampleComplexity IsPACLearnerFor (Set.univ : ConceptClass Bool Unit) ε δ
      Set.univ ≤ 1 := by
  have h := sampleComplexity_le_max_one_of_isUniformConvergenceBound
    (Set.univ : ConceptClass Bool Unit) ε δ (fun _ _ => 0) uc_unit
  have h2 : max 1 ((fun _ _ => 0) ((ε.val : ℝ) / 2) (δ.val : ℝ)) = 1 :=
    max_eq_left (Nat.zero_le 1)
  rw [h2] at h
  exact h

/-! ### Abstract instantiations -/

private def twoClass : ConceptClass Bool Bool :=
  {fun _ => true, fun _ => false}

-- The fixed-size corollary on a two-element class with a hypothetical bound.
example {m : ℕ} [NeZero m] (ε δ : Set.Ioo (0 : ℝ≥0) 1)
    (N : ℝ → ℝ → ℕ)
    (hN : IsUniformConvergenceBound
      (fun h : ↥twoClass => zeroOneLoss (h : Bool → Bool)) N)
    (hm : N ((ε.val : ℝ) / 2) (δ.val : ℝ) ≤ m) (A : Learner Bool Bool m)
    (hA : IsERMLearner zeroOneLoss twoClass A) :
    IsPACLearnerFor m ε δ twoClass Set.univ :=
  isPACLearnerFor_of_isUniformConvergenceBound_zeroOneLoss ε δ twoClass N hN
    hm A hA

-- ERM existence on an infinite class.
private def infSample : LabeledSample ℕ Bool 1 := fun _ => (0, true)

example : (Set.univ : ConceptClass ℕ Bool).Infinite ∧
    ∃ h, IsERM zeroOneLoss Set.univ infSample h := by
  refine ⟨Set.infinite_univ, ?_⟩
  exact exists_isERM_zeroOneLoss (X := ℕ) (Y := Bool) (m := 1)
    (C := (Set.univ : ConceptClass ℕ Bool)) Set.univ_nonempty infSample

/-! ### Axiom audit for the nine production theorems -/

#print axioms risk_le_add_of_isRepresentative_isERM
#print axioms risk_le_approximationError_add_of_isRepresentative_isERM
#print axioms measure_nonRepresentative_le_of_isUniformConvergenceBound
#print axioms erm_failure_measure_le_of_isUniformConvergenceBound_zeroOneLoss
#print axioms isPACLearnerFor_of_isUniformConvergenceBound_zeroOneLoss
#print axioms exists_isERM_zeroOneLoss
#print axioms exists_isERMLearner_zeroOneLoss
#print axioms isPACLearnable_of_hasUniformConvergence_zeroOneLoss
#print axioms sampleComplexity_le_max_one_of_isUniformConvergenceBound
#print axioms erm_failure_bound_of_isUniformConvergenceBound
#print axioms isAgnosticPACLearnerFor_of_isUniformConvergenceBound

end CSLibExtTest.MachineLearning.PACLearning
