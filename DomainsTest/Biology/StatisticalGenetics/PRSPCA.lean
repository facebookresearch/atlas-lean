/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.StatisticalGenetics.PRSPCA
import Mathlib.Tactic.FinCases
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Independence.Basic
import Mathlib.Dynamics.Ergodic.MeasurePreserving
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Constructions.Pi

/-! # Tests for principal-component aggregation of polygenic scores

Focused checks of `WantedExt.Biology.PRSPCAWanted.prsPC1_representation_and_testing`:
`rep_numeric` evaluates the affine-score representation on a two-person single-setting
instance. The remaining checks use a two-person two-setting instance whose null law is the
product of uniform laws on `[0, 1]` and whose test returns a phenotype coordinate per
column: `rep_numeric_U` evaluates the affine-score representation with weights combining
across both settings, `cal_half` pins the exact rejection probability `1 / 2` of the
nonconstant calibrated PC1 test at level `1 / 2`, `sel_quarter` pins the
selection-inflation value `3 / 4` at level `1 / 2`, and `perm_ubound` derives the
real-valued permutation bound at level `1 / 2`.

Source: B. J. Coombes, A. Ploner, S. E. Bergen et al., "A principal component approach to
improve association testing with polygenic risk scores", Genetic Epidemiology 44 (2020),
Methods, "Polygenic risk scores" and "PRS-PCA approach" (authors' preprint version),
https://doi.org/10.1002/gepi.22339, PMCID PMC7722089.
-/

namespace DomainsTest.Biology.PRSPCA

open MeasureTheory ProbabilityTheory Matrix
open WantedExt.Biology.PRSPCAWanted
open scoped BigOperators

private def TG : Matrix (Fin 2) (Fin 1) (Fin 3) := !![0; 2]

private def TβHat : Fin 1 → ℝ := ![5]

private def Tp : Fin 1 → ℝ := ![0.5]

private def Tthreshold : Fin 1 → ℝ := ![0.5]

private def Tretained : Fin 1 → Fin 1 → Bool := fun _ _ => true

private def Tβ : Matrix (Fin 1) (Fin 1) ℝ := !![5]

private def TS : Matrix (Fin 2) (Fin 1) ℝ := !![0; 10]

private def Tμ : Fin 1 → ℝ := ![5]

private noncomputable def Tσ : Fin 1 → ℝ := ![Real.sqrt 50]

private def Tchoose : Matrix (Fin 2) (Fin 1) ℝ → Fin 1 → ℝ := fun _ => ![1]

private noncomputable def Tν : Measure (Fin 2 → ℝ) := Measure.dirac (fun _ => 0)

private def Ttest : (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ := fun _ _ => 1

private theorem hThβ : ∀ j k, Tβ j k =
    if Tretained j k = true ∧ Tp j ≤ Tthreshold k then TβHat j else 0 := by
  intro j k
  fin_cases j; fin_cases k; simp [Tβ, Tretained, Tp, Tthreshold, TβHat]

private theorem hThS :
    TS = Matrix.of (fun i j => ((TG i j).val : ℝ)) * Tβ := by
  ext i k
  revert i k
  rw [Fin.forall_fin_two]
  constructor
  · rw [Fin.forall_fin_one]
    norm_num [TS, TG, Tβ, Matrix.mul_apply, Matrix.of_apply]
  · rw [Fin.forall_fin_one]
    norm_num [TS, TG, Tβ, Matrix.mul_apply, Matrix.of_apply]

private theorem hThμ : ∀ k, Tμ k = Finset.univ.expect (fun i => TS i k) := by
  rw [Fin.forall_fin_one]
  simp [Tμ, TS, Finset.expect, Fin.sum_univ_two, Finset.card_univ, Fintype.card_fin,
    Algebra.smul_def]
  norm_num

private theorem hThσ : ∀ k, Tσ k =
    Real.sqrt ((∑ i, (TS i k - Tμ k) ^ 2) / ((2 : ℝ) - 1)) := by
  rw [Fin.forall_fin_one]
  simp only [Tσ, TS, Tμ, Fin.sum_univ_two, Matrix.cons_val_zero]
  congr 1
  norm_num

private theorem hThσpos : ∀ k, 0 < Tσ k := by
  rw [Fin.forall_fin_one]
  simp only [Tσ]
  exact Real.sqrt_pos.mpr (by norm_num)

/-- For a single setting, every unit loading is a first principal component: all unit
projections have the same squared length. -/
private theorem isFirstPC_K1 (N : ℕ) (Z : Matrix (Fin N) (Fin 1) ℝ) (w : Fin 1 → ℝ)
    (hw : ∑ k, w k ^ 2 = 1) : IsFirstPC Z w := by
  constructor
  · exact hw
  · intro y hy
    simp only [Set.mem_ofPred_eq] at hy ⊢
    have hy0 : y 0 ^ 2 = 1 := by simpa [Fin.sum_univ_one] using hy
    have hw0 : w 0 ^ 2 = 1 := by simpa [Fin.sum_univ_one] using hw
    have heq : ∀ u : Fin 1 → ℝ, u 0 ^ 2 = 1 →
        (∑ i, (Z *ᵥ u) i ^ 2) = ∑ i, (Z i 0) ^ 2 := by
      intro u hu
      apply Finset.sum_congr rfl
      intro i _
      have hmul : (Z *ᵥ u) i = (Z i 0) * (u 0) := by
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one]
      rw [hmul, mul_pow, hu, mul_one]
    have e1 := heq y hy0
    have e2 := heq w hw0
    linarith

private theorem hThpc : IsFirstPC (standardizedScores TS Tμ Tσ)
    (Tchoose (standardizedScores TS Tμ Tσ)) :=
  isFirstPC_K1 2 _ _ (by simp [Tchoose])

private instance Tprob : IsProbabilityMeasure Tν := Measure.dirac.isProbabilityMeasure

private theorem hThtest : ∀ s, Measurable (Ttest s) := fun _ => measurable_const

private theorem hThcal : ∀ s α, α ∈ Set.Icc (0 : ℝ) 1 →
    Tν {y | Ttest s y ≤ α} ≤ ENNReal.ofReal α := by
  intro s α hα
  by_cases h1 : (1 : ℝ) ≤ α
  · have hset : {y : Fin 2 → ℝ | Ttest s y ≤ α} = Set.univ := by
      ext y
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      exact h1
    rw [hset]
    have hα1 : α = 1 := le_antisymm hα.2 h1
    rw [hα1]
    simp [Tν]
  · have hset : {y : Fin 2 → ℝ | Ttest s y ≤ α} = ∅ := by
      ext y
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      exact h1
    rw [hset]
    simp [Tν]

theorem rep_numeric :
    ((standardizedScores TS Tμ Tσ) *ᵥ ![1]) 0 = -(5 / Real.sqrt 50) ∧
    ((standardizedScores TS Tμ Tσ) *ᵥ ![1]) 1 = 5 / Real.sqrt 50 := by
  have hmain := prsPC1_representation_and_testing 2 1 1 (by norm_num) (by norm_num)
    TG TβHat Tp Tthreshold Tretained Tβ hThβ TS hThS Tμ Tσ hThμ hThσ hThσpos Tchoose hThpc
    Tν Ttest hThtest hThcal
  have hrep := hmain.1
  have e0 := hrep 0
  have e1 := hrep 1
  simp only [Tchoose] at e0 e1
  conv at e0 => rhs; simp [TG, Tβ, Tμ, Tσ, Fin.sum_univ_one]
  conv at e1 => rhs; simp [TG, Tβ, Tμ, Tσ, Fin.sum_univ_one]
  constructor
  · linear_combination e0
  · linear_combination e1

private def UG : Matrix (Fin 2) (Fin 2) (Fin 3) := !![0, 1; 2, 0]

private def UβHat : Fin 2 → ℝ := ![5, 7]

private def Up : Fin 2 → ℝ := ![0.5, 0.1]

private def Uthreshold : Fin 2 → ℝ := ![0.5, 0.1]

private def Uretained : Fin 2 → Fin 2 → Bool := !![true, false; false, true]

private def Uβ : Matrix (Fin 2) (Fin 2) ℝ := !![5, 0; 0, 7]

private def US : Matrix (Fin 2) (Fin 2) ℝ := !![0, 7; 10, 0]

private noncomputable def Uμ : Fin 2 → ℝ := ![5, 7 / 2]

private noncomputable def Uσ : Fin 2 → ℝ := ![Real.sqrt 50, Real.sqrt (49 / 2)]

private noncomputable def Uchoose : Matrix (Fin 2) (Fin 2) ℝ → Fin 2 → ℝ :=
  fun _ => ![(-5) / Real.sqrt 50, (7 / 2) / Real.sqrt (49 / 2)]

private theorem hUhβ : ∀ j k, Uβ j k =
    if Uretained j k = true ∧ Up j ≤ Uthreshold k then UβHat j else 0 := by
  intro j k
  fin_cases j <;> fin_cases k <;> simp [Uβ, Uretained, Up, Uthreshold, UβHat]

private theorem hUhS :
    US = Matrix.of (fun i j => ((UG i j).val : ℝ)) * Uβ := by
  ext i k
  revert i k
  rw [Fin.forall_fin_two]
  constructor
  · rw [Fin.forall_fin_two]
    constructor
    · norm_num [US, UG, Uβ, Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_two]
    · norm_num [US, UG, Uβ, Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_two]
  · rw [Fin.forall_fin_two]
    constructor
    · norm_num [US, UG, Uβ, Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_two]
    · norm_num [US, UG, Uβ, Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_two]

private theorem hUhμ : ∀ k, Uμ k = Finset.univ.expect (fun i => US i k) := by
  rw [Fin.forall_fin_two]
  constructor
  · simp [Uμ, US, Finset.expect, Fin.sum_univ_two, Finset.card_univ, Fintype.card_fin,
      Algebra.smul_def]
    norm_num
  · simp [Uμ, US, Finset.expect, Fin.sum_univ_two, Finset.card_univ, Fintype.card_fin,
      Algebra.smul_def]
    norm_num

private theorem hUhσ : ∀ k, Uσ k =
    Real.sqrt ((∑ i, (US i k - Uμ k) ^ 2) / ((2 : ℝ) - 1)) := by
  rw [Fin.forall_fin_two]
  constructor
  · simp only [Uσ, US, Uμ, Fin.sum_univ_two, Matrix.cons_val_zero]
    congr 1
    norm_num
  · simp only [Uσ, US, Uμ, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    congr 1
    norm_num

private theorem hUhσpos : ∀ k, 0 < Uσ k := by
  rw [Fin.forall_fin_two]
  constructor
  · simp only [Uσ]
    exact Real.sqrt_pos.mpr (by norm_num)
  · simp only [Uσ]
    exact Real.sqrt_pos.mpr (by norm_num)

private theorem hUw0 :
    Uchoose (standardizedScores US Uμ Uσ) 0 = (-5) / Real.sqrt 50 := by
  simp [Uchoose]

private theorem hUw1 :
    Uchoose (standardizedScores US Uμ Uσ) 1 = (7 / 2) / Real.sqrt (49 / 2) := by
  simp [Uchoose]

private theorem hUZ00 : (standardizedScores US Uμ Uσ) 0 0 =
    Uchoose (standardizedScores US Uμ Uσ) 0 := by
  rw [hUw0]
  norm_num [standardizedScores, US, Uμ, Uσ]

private theorem hUZ01 : (standardizedScores US Uμ Uσ) 0 1 =
    Uchoose (standardizedScores US Uμ Uσ) 1 := by
  rw [hUw1]
  norm_num [standardizedScores, US, Uμ, Uσ]

private theorem hUZ10 : (standardizedScores US Uμ Uσ) 1 0 =
    -Uchoose (standardizedScores US Uμ Uσ) 0 := by
  rw [hUw0]
  simp only [standardizedScores, US, Uμ, Uσ, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  ring

private theorem hUZ11 : (standardizedScores US Uμ Uσ) 1 1 =
    -Uchoose (standardizedScores US Uμ Uσ) 1 := by
  rw [hUw1]
  simp only [standardizedScores, US, Uμ, Uσ, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  ring

private theorem hUw2 : Uchoose (standardizedScores US Uμ Uσ) 0 *
      Uchoose (standardizedScores US Uμ Uσ) 0 +
      Uchoose (standardizedScores US Uμ Uσ) 1 *
        Uchoose (standardizedScores US Uμ Uσ) 1 = 1 := by
  rw [hUw0, hUw1]
  have e1 : ((-5) / Real.sqrt 50) * ((-5) / Real.sqrt 50) = 1 / 2 := by
    rw [div_mul_div_comm, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 50)]
    norm_num
  have e2 : ((7 / 2) / Real.sqrt (49 / 2)) * ((7 / 2) / Real.sqrt (49 / 2)) =
      1 / 2 := by
    rw [div_mul_div_comm, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 49 / 2)]
    norm_num
  rw [e1, e2]
  norm_num

/-- A two-row matrix whose first row is a unit vector and whose second row is its negation
has its first row as a first principal component: projections have squared length twice
the squared inner product. -/
private theorem isFirstPC_negRow (Z : Matrix (Fin 2) (Fin 2) ℝ) (w : Fin 2 → ℝ)
    (hZ00 : Z 0 0 = w 0) (hZ01 : Z 0 1 = w 1)
    (hZ10 : Z 1 0 = -w 0) (hZ11 : Z 1 1 = -w 1)
    (hw2 : w 0 * w 0 + w 1 * w 1 = 1) : IsFirstPC Z w := by
  constructor
  · simp only [Fin.sum_univ_two, pow_two]
    exact hw2
  · intro v hv
    simp only [Set.mem_ofPred_eq, Fin.sum_univ_two] at hv
    simp only [Set.mem_ofPred_eq, Fin.sum_univ_two, Matrix.mulVec, dotProduct]
    rw [hZ00, hZ01, hZ10, hZ11]
    have hv2 : v 0 * v 0 + v 1 * v 1 = 1 := by linear_combination hv
    have hid : (w 0 * v 0 + w 1 * v 1) ^ 2 + (w 0 * v 1 - w 1 * v 0) ^ 2 =
        (w 0 * w 0 + w 1 * w 1) * (v 0 * v 0 + v 1 * v 1) := by ring
    rw [hw2, hv2, mul_one] at hid
    have hL : (w 0 * v 0 + w 1 * v 1) ^ 2 + (-w 0 * v 0 + -w 1 * v 1) ^ 2 =
        2 * (w 0 * v 0 + w 1 * v 1) ^ 2 := by ring
    have hR : (w 0 * w 0 + w 1 * w 1) ^ 2 + (-w 0 * w 0 + -w 1 * w 1) ^ 2 = 2 := by
      have h1 : -w 0 * w 0 + -w 1 * w 1 = -1 := by linear_combination -hw2
      rw [hw2, h1]
      norm_num
    rw [hL, hR]
    have hnn := sq_nonneg (w 0 * v 1 - w 1 * v 0)
    linarith [hid, hnn]

private theorem hUhpc : IsFirstPC (standardizedScores US Uμ Uσ)
    (Uchoose (standardizedScores US Uμ Uσ)) :=
  isFirstPC_negRow _ _ hUZ00 hUZ01 hUZ10 hUZ11 hUw2

private noncomputable def Umarg : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)

private noncomputable def Uν : Measure (Fin 2 → ℝ) := Measure.pi (fun _ : Fin 2 => Umarg)

private instance UmargProb : IsProbabilityMeasure Umarg := by
  refine ⟨?_⟩
  show volume.restrict (Set.Icc (0 : ℝ) 1) Set.univ = 1
  rw [Measure.restrict_apply_univ, Real.volume_Icc]
  norm_num

private instance Uνprob : IsProbabilityMeasure Uν := by
  show IsProbabilityMeasure (Measure.pi (fun _ : Fin 2 => Umarg))
  infer_instance

private noncomputable def Utest : (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ :=
  fun s y => if s 0 < 0 then y 0 else y 1

private theorem hUhtest : ∀ s, Measurable (Utest s) := by
  intro s
  by_cases hs : s 0 < 0
  · unfold Utest
    simp only [ite_eq_left hs]
    exact measurable_pi_apply 0
  · unfold Utest
    simp only [ite_eq_right hs]
    exact measurable_pi_apply 1

private theorem hUZ00neg : (standardizedScores US Uμ Uσ) 0 0 < 0 := by
  rw [hUZ00, hUw0]
  exact div_neg_of_neg_of_pos (by norm_num) (Real.sqrt_pos.mpr (by norm_num))

private theorem hUZ01nneg : ¬ (standardizedScores US Uμ Uσ) 0 1 < 0 := by
  rw [hUZ01, hUw1]
  exact not_lt.mpr (le_of_lt (div_pos (by norm_num) (Real.sqrt_pos.mpr (by norm_num))))

private theorem hUT0 : Utest (fun i => (standardizedScores US Uμ Uσ) i 0) =
    (fun y : Fin 2 → ℝ => y 0) := by
  funext y
  simp only [Utest]
  rw [ite_eq_left hUZ00neg]

private theorem hUT1 : Utest (fun i => (standardizedScores US Uμ Uσ) i 1) =
    (fun y : Fin 2 → ℝ => y 1) := by
  funext y
  simp only [Utest]
  rw [ite_eq_right hUZ01nneg]

private lemma evalHasLawU (k : Fin 2) : HasLaw (fun y : Fin 2 → ℝ => y k) Umarg Uν :=
  (measurePreserving_eval (fun _ : Fin 2 => Umarg) k).hasLaw

private lemma evalIndepU : iIndepFun (fun k (y : Fin 2 → ℝ) => y k) Uν :=
  iIndepFun_pi (fun _ => Measurable.aemeasurable measurable_id)

private lemma permInvU (π : Equiv.Perm (Fin 2)) :
    MeasurePreserving (fun y : Fin 2 → ℝ => fun i => y (π i)) Uν Uν := by
  have h := MeasurePreserving.symm (MeasurableEquiv.piCongrLeft (fun _ : Fin 2 => ℝ) π)
    (measurePreserving_piCongrLeft (fun _ : Fin 2 => Umarg) π)
  exact h

private theorem hUhunif : ∀ k, HasLaw (Utest (fun i => (standardizedScores US Uμ Uσ) i k))
    Umarg Uν := by
  rw [Fin.forall_fin_two]
  constructor
  · rw [hUT0]
    exact evalHasLawU 0
  · rw [hUT1]
    exact evalHasLawU 1

private theorem hUhindep :
    iIndepFun (fun k => Utest (fun i => (standardizedScores US Uμ Uσ) i k)) Uν := by
  have hfam : (fun k => Utest (fun i => (standardizedScores US Uμ Uσ) i k)) =
      (fun k (y : Fin 2 → ℝ) => y k) := by
    funext k y
    fin_cases k
    · exact congrFun hUT0 y
    · exact congrFun hUT1 y
  rw [hfam]
  exact evalIndepU

private theorem hUhcal : ∀ s α, α ∈ Set.Icc (0 : ℝ) 1 →
    Uν {y | Utest s y ≤ α} ≤ ENNReal.ofReal α := by
  intro s α hα
  have hEq0 : Uν {y : Fin 2 → ℝ | y 0 ≤ α} = Umarg {x : ℝ | x ≤ α} :=
    (evalHasLawU 0).measure_eq measurableSet_Iic
  have hEq1 : Uν {y : Fin 2 → ℝ | y 1 ≤ α} = Umarg {x : ℝ | x ≤ α} :=
    (evalHasLawU 1).measure_eq measurableSet_Iic
  have hUnif : ∀ a : ℝ, a ∈ Set.Icc (0 : ℝ) 1 →
      Umarg {x : ℝ | x ≤ a} = ENNReal.ofReal a := by
    intro a ha
    show volume.restrict (Set.Icc (0 : ℝ) 1) {x | x ≤ a} = _
    have h3 : volume.restrict (Set.Icc (0 : ℝ) 1) {x | x ≤ a} =
        volume ({x | x ≤ a} ∩ Set.Icc (0 : ℝ) 1) :=
      Measure.restrict_apply measurableSet_Iic
    have h2 : {x : ℝ | x ≤ a} ∩ Set.Icc (0 : ℝ) 1 = Set.Icc 0 a := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Icc]
      constructor
      · rintro ⟨hx, h0, -⟩
        exact ⟨h0, hx⟩
      · rintro ⟨h0, hx⟩
        exact ⟨hx, h0, hx.trans ha.2⟩
    rw [h3, h2, Real.volume_Icc, sub_zero]
  by_cases hs : s 0 < 0
  · have hset : {y : Fin 2 → ℝ | Utest s y ≤ α} = {y : Fin 2 → ℝ | y 0 ≤ α} := by
      ext y
      simp only [Set.mem_ofPred_eq, Utest, ite_eq_left hs]
    rw [hset, hEq0, hUnif α hα]
  · have hset : {y : Fin 2 → ℝ | Utest s y ≤ α} = {y : Fin 2 → ℝ | y 1 ≤ α} := by
      ext y
      simp only [Set.mem_ofPred_eq, Utest, ite_eq_right hs]
    rw [hset, hEq1, hUnif α hα]

private theorem coordHalfU (k : Fin 2) :
    Uν.real {y : Fin 2 → ℝ | y k ≤ 1 / 2} = 1 / 2 := by
  have h1 : Uν.real {y : Fin 2 → ℝ | y k ≤ 1 / 2} =
      Umarg.real {x : ℝ | x ≤ 1 / 2} :=
    (evalHasLawU k).measureReal_eq measurableSet_Iic
  rw [h1]
  show (volume.restrict (Set.Icc (0 : ℝ) 1)).real {x : ℝ | x ≤ 1 / 2} = 1 / 2
  have h2 : {x : ℝ | x ≤ 1 / 2} ∩ Set.Icc (0 : ℝ) 1 = Set.Icc (0 : ℝ) (1 / 2) := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Icc]
    constructor
    · rintro ⟨hx, h0, -⟩
      exact ⟨h0, hx⟩
    · rintro ⟨h0, hx⟩
      exact ⟨hx.trans (by norm_num), h0, hx.trans (by norm_num)⟩
  have h3 : volume.restrict (Set.Icc (0 : ℝ) 1) {x : ℝ | x ≤ 1 / 2} =
      volume ({x : ℝ | x ≤ 1 / 2} ∩ Set.Icc (0 : ℝ) 1) :=
    Measure.restrict_apply measurableSet_Iic
  have h4 : (volume.restrict (Set.Icc (0 : ℝ) 1)).real {x : ℝ | x ≤ 1 / 2} =
      volume.real (Set.Icc (0 : ℝ) (1 / 2)) := by
    show ((volume.restrict (Set.Icc (0 : ℝ) 1)) {x : ℝ | x ≤ 1 / 2}).toReal =
      (volume (Set.Icc (0 : ℝ) (1 / 2))).toReal
    rw [h3, h2]
  rw [h4]
  simp [Real.volume_real_Icc]

private theorem hUZW0 : ((standardizedScores US Uμ Uσ) *ᵥ
    Uchoose (standardizedScores US Uμ Uσ)) 0 = 1 := by
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  rw [hUZ00, hUZ01]
  exact hUw2

private theorem hUTW : Utest ((standardizedScores US Uμ Uσ) *ᵥ
    Uchoose (standardizedScores US Uμ Uσ)) = (fun y : Fin 2 → ℝ => y 1) := by
  have hc : ¬ ((standardizedScores US Uμ Uσ) *ᵥ
      Uchoose (standardizedScores US Uμ Uσ)) 0 < 0 := by
    rw [hUZW0]
    norm_num
  funext y
  simp only [Utest]
  rw [ite_eq_right hc]

theorem rep_numeric_U :
    ((standardizedScores US Uμ Uσ) *ᵥ Uchoose (standardizedScores US Uμ Uσ)) 0 = 1 ∧
    ((standardizedScores US Uμ Uσ) *ᵥ Uchoose (standardizedScores US Uμ Uσ)) 1 = -1 := by
  have hK : 0 < 2 := by norm_num
  have hmain := prsPC1_representation_and_testing 2 2 2 (by norm_num) hK UG UβHat Up
    Uthreshold Uretained Uβ hUhβ US hUhS Uμ Uσ hUhμ hUhσ hUhσpos Uchoose hUhpc
    Uν Utest hUhtest hUhcal
  have hrep := hmain.1
  have e0 := hrep 0
  have e1 := hrep 1
  simp only [Uchoose] at e0 e1 ⊢
  conv at e0 => rhs; simp [UG, Uβ, Uμ, Uσ, Fin.sum_univ_two, Matrix.of_apply]
  conv at e1 => rhs; simp [UG, Uβ, Uμ, Uσ, Fin.sum_univ_two, Matrix.of_apply]
  have htt : (Real.sqrt 49 / Real.sqrt 2) * (Real.sqrt 49 / Real.sqrt 2) =
      49 / 2 := by
    rw [div_mul_div_comm, Real.mul_self_sqrt (show (0 : ℝ) ≤ 49 by norm_num),
      Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  have ha : -5 / Real.sqrt 50 * 5 / Real.sqrt 50 = -1 / 2 := by
    rw [div_mul_eq_mul_div, div_div,
      Real.mul_self_sqrt (show (0 : ℝ) ≤ 50 by norm_num)]
    norm_num
  have hb : 7 / 2 / (Real.sqrt 49 / Real.sqrt 2) * (7 / 2) /
      (Real.sqrt 49 / Real.sqrt 2) = 1 / 2 := by
    rw [div_mul_eq_mul_div, div_div, htt]
    norm_num
  have hc : 7 / 2 / (Real.sqrt 49 / Real.sqrt 2) * 7 /
      (Real.sqrt 49 / Real.sqrt 2) = 1 := by
    rw [div_mul_eq_mul_div, div_div, htt]
    norm_num
  rw [ha, hb, hc] at e0
  rw [ha, hb] at e1
  constructor
  · linear_combination e0
  · linear_combination e1

theorem sel_quarter :
    Uν.real {y | bestPValue (show 0 < 2 by norm_num) (standardizedScores US Uμ Uσ)
      Utest y ≤ 1 / 2} = 3 / 4 ∧
    (1 / 2 : ℝ) < Uν.real {y | bestPValue (show 0 < 2 by norm_num)
      (standardizedScores US Uμ Uσ) Utest y ≤ 1 / 2} := by
  have hK : 0 < 2 := by norm_num
  have hmain := prsPC1_representation_and_testing 2 2 2 (by norm_num) hK UG UβHat Up
    Uthreshold Uretained Uβ hUhβ US hUhS Uμ Uσ hUhμ hUhσ hUhσpos Uchoose hUhpc
    Uν Utest hUhtest hUhcal
  have hsel := hmain.2.2.1 ⟨show 1 < 2 by norm_num, hUhunif, hUhindep⟩
    (1 / 2) (Set.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩)
  constructor
  · have h := hsel.1
    norm_num at h ⊢
    exact h
  · exact hsel.2

theorem perm_ubound :
    Uν.real {y | permutationPValue (show 0 < 2 by norm_num)
      (standardizedScores US Uμ Uσ) Utest y ≤ 1 / 2} ≤ 1 / 2 := by
  have hK : 0 < 2 := by norm_num
  have hmain := prsPC1_representation_and_testing 2 2 2 (by norm_num) hK UG UβHat Up
    Uthreshold Uretained Uβ hUhβ US hUhS Uμ Uσ hUhμ hUhσ hUhσpos Uchoose hUhpc
    Uν Utest hUhtest hUhcal
  have hperm := hmain.2.2.2 permInvU (1 / 2)
    (Set.mem_Icc.mpr ⟨by norm_num, by norm_num⟩)
  exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (by norm_num)).mp hperm

theorem cal_half :
    Uν {y | Utest ((standardizedScores US Uμ Uσ) *ᵥ
      Uchoose (standardizedScores US Uμ Uσ)) y ≤ 1 / 2} ≤ ENNReal.ofReal (1 / 2) ∧
    Uν.real {y | Utest ((standardizedScores US Uμ Uσ) *ᵥ
      Uchoose (standardizedScores US Uμ Uσ)) y ≤ 1 / 2} = 1 / 2 := by
  have hK : 0 < 2 := by norm_num
  have hmain := prsPC1_representation_and_testing 2 2 2 (by norm_num) hK UG UβHat Up
    Uthreshold Uretained Uβ hUhβ US hUhS Uμ Uσ hUhμ hUhσ hUhσpos Uchoose hUhpc
    Uν Utest hUhtest hUhcal
  have hcal2 := hmain.2.1
  constructor
  · exact hcal2 (1 / 2) (Set.mem_Icc.mpr ⟨by norm_num, by norm_num⟩)
  · have hset : {y : Fin 2 → ℝ | Utest ((standardizedScores US Uμ Uσ) *ᵥ
        Uchoose (standardizedScores US Uμ Uσ)) y ≤ 1 / 2} = {y | y 1 ≤ 1 / 2} := by
      ext y
      simp only [Set.mem_ofPred_eq, hUTW]
    rw [hset]
    exact coordHalfU 1

end DomainsTest.Biology.PRSPCA
