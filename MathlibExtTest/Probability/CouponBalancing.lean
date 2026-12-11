/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.CouponBalancing
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Tactic

/-! # Coupon collection with three collectible types and two ignored types -/

noncomputable section
open MeasureTheory ProbabilityTheory.CouponCollector Finset
open scoped ENNReal NNReal
namespace MathlibExtTest.Probability.CouponBalancing

private abbrev W := Fin 5 → ℕ
private abbrev even : W := ![4, 4, 4, 4, 0]
private abbrev skew : W := ![2, 4, 6, 1, 3]
private abbrev corner : W := ![2, 2, 8, 0, 4]
private abbrev A : Finset (Fin 5) := {0, 1, 2}
private def law (w : W) (hw : ∑ i, w i = 16) : Measure (Fin 5) :=
  (PMF.ofFintype (fun i ↦ (↑((w i : ℝ≥0) / 16) : ℝ≥0∞)) (by
    rw [← ENNReal.ofNNReal_finsetSum, ← Finset.sum_div, ← Nat.cast_sum, hw]; norm_num)).toMeasure
private instance (w : W) (hw : ∑ i, w i = 16) : IsProbabilityMeasure (law w hw) :=
  PMF.toMeasure.isProbabilityMeasure _
private lemma atom (w : W) (hw : ∑ i, w i = 16) (i : Fin 5) :
    (law w hw).real {i} = (w i : ℝ) / 16 := by
  rw [law, measureReal_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    PMF.ofFintype_apply]
  simp
private abbrev E := law even (by decide)
private abbrev P := law skew (by decide)
private abbrev Q := law corner (by decide)
private lemma eqMass (w : W) (hw : ∑ i, w i = 16) :
    (law w hw).real (A : Set (Fin 5)) = ((w 0 : ℝ) + w 1 + w 2) / 16 := by
  rw [← sum_measureReal_singleton]; norm_num [A, atom]; ring

-- Changing the split between null labels is permitted. One distribution has a zero-probability
-- null label. All comparisons hold simultaneously for partial as well as full collection.
example (c n : ℕ) : partialCollectionTail E A c n ≤ partialCollectionTail P A c n ∧
    partialCollectionTail P A c n ≤ partialCollectionTail Q A c n := by
  constructor
  · apply partialCollectionTail_uniform_min P E A (by rw [eqMass, eqMass]; norm_num [even, skew])
      (v := 4 / 16) _ c n
    intro j hj; fin_cases j <;> norm_num [A, E, atom] at *
  · apply partialCollectionTail_concentrated_max P Q A
      (by rw [eqMass, eqMass]; norm_num [skew, corner])
      (z := 2) (by decide) (v := 2 / 16) (by norm_num) _ _ c n
    · intro j hj; fin_cases j <;> norm_num [A, P, atom] at *
    · intro j hj hj'; fin_cases j <;> norm_num [A, Q, atom] at *

-- Exact two-draw probabilities: a strict comparison, not just a bound by 0 or 1.
private lemma two (w : W) (hw : ∑ i, w i = 16) :
    partialCollectionTail (law w hw) A 2 2 =
      ∑ i, ∑ j, if i ∈ A ∧ j ∈ A ∧ i ≠ j then 0 else (w i : ℝ) * w j / 256 := by
  classical
  let p := law w hw
  let B := (univ : Finset (Fin 2 → Fin 5)).filter fun f ↦ (univ.image f ∩ A).card < 2
  have hb : {f : Fin 2 → Fin 5 | (univ.image f ∩ A).card < 2} = ↑B := by ext; simp [B]
  rw [partialCollectionTail, hb, ← sum_measureReal_singleton]; unfold B; rw [sum_filter]
  rw [← (finTwoArrowEquiv (Fin 5)).symm.sum_comp, Fintype.sum_prod_type]
  apply sum_congr rfl; intro i _; apply sum_congr rfl; intro j _
  have hcard : (univ.image (![i, j] : Fin 2 → Fin 5) ∩ A).card < 2 ↔ ¬ (i ∈ A ∧ j ∈ A ∧ i ≠ j) := by
    rw [Finset.univ_fin2]
    simp only [image_insert, image_singleton, Matrix.cons_val_zero, Matrix.cons_val_one]
    by_cases hij : i = j <;> by_cases hi : i ∈ A <;> by_cases hj : j ∈ A <;>
      simp_all [insert_inter_of_mem, insert_inter_of_notMem, card_insert_of_notMem]
  simp only [finTwoArrowEquiv_symm_apply, hcard, measureReal_def, Measure.pi_singleton,
    Fin.prod_univ_succ]
  by_cases h : i ∈ A ∧ j ∈ A ∧ i ≠ j
  · simp [h.1, h.2.1, h.2.2]
  · simp only [h, not_false_eq_true, ite_true, ite_false]
    simp [← measureReal_def, atom]; ring

example : partialCollectionTail E A 2 2 = 5 / 8 ∧ partialCollectionTail P A 2 2 = 21 / 32 ∧
    partialCollectionTail Q A 2 2 = 23 / 32 := by
  norm_num [E, P, Q, two, Fin.sum_univ_succ, A]

end MathlibExtTest.Probability.CouponBalancing
