/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.CoalescingBrownianRegularity
import MathlibExt.Probability.BrownianMotionExistence
import MathlibExt.Probability.OrnsteinUhlenbeck
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! # Proper branch lengths on a product Brownian space and on explicit paths

Two continuous real lifts move apart forever, but on the circle their projections meet
after half a turn. Compute the actual occupation length in the two geometries. The fixtures
use deterministic paths only to test the collision/occupation definitions. Separately,
instantiate both conclusions on three independent Brownian drivers.
-/

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace MathlibExtTest.Probability.CoalescingBrownianRegularity

open ProbabilityTheory.CoalescingBrownian

private noncomputable def free (g : Geometry) (i : Fin 2) (t : ℝ≥0) : g.Space :=
  g.project (if i = 0 then (1 / 2 : ℝ) else 1 + (t : ℝ))

private lemma pair_fold {E : Type*} (x : Fin 2 → ℝ≥0 → E) : coalesce x = attachPath x 1 := by
  have zero : attachPath x 0 = x := attachPath_of_no_contact _ _ (by simp)
  change List.foldl attachPath x (List.finRange 2) = _
  rw [show List.finRange 2 = [0, 1] by decide]; simp [zero]

private lemma singleton_block {E : Type*} (x : Fin 2 → E) : IsBlock x {0} ↔ x 1 ≠ x 0 := by
  constructor
  · rintro ⟨i, hi, h⟩; have : i = 0 := Finset.mem_singleton.mp hi; subst i
    intro e; exact (by decide : (1 : Fin 2) ∉ ({0} : Finset (Fin 2))) ((h 1).mp e)
  · intro h; refine ⟨0, by simp, ?_⟩; intro j; fin_cases j <;> simp_all

private lemma line_ne (t : ℝ≥0) : free .line 1 t ≠ free .line 0 t := by
  change (if (1 : Fin 2) = 0 then 1 / 2 else 1 + (t : ℝ)) ≠ _
  simp [free, Geometry.project]; linarith [t.coe_nonneg]

example : occupation (coalesce (free .line)) {0} = ∞ := by
  have no : ∀ t, ¬ ∃ j < (1 : Fin 2), free .line 1 t = free .line j t := by
    rintro t ⟨j, hj, e⟩; have h : j = 0 := by fin_cases j <;> simp_all
    subst j; exact line_ne t e
  rw [pair_fold, attachPath_of_no_contact _ _ no]; unfold occupation
  have eq : {t : ℝ | 0 ≤ t ∧ IsBlock (fun j ↦ free .line j t.toNNReal) {0}} = Ici 0 := by
    ext t; change (0 ≤ t ∧ IsBlock _ _) ↔ 0 ≤ t
    rw [singleton_block]; exact and_iff_left (line_ne t.toNNReal)
  rw [eq, Real.volume_Ici]

private lemma circle_first : IsLeast {t : ℝ≥0 | ∃ j < (1 : Fin 2),
    free .circle 1 t = free .circle j t} (1 / 2) := by
  have eq (t : ℝ≥0) : free .circle 1 t = ((t : ℝ) : AddCircle (1 : ℝ)) := by
    simp [free, Geometry.project, add_comm (1 : ℝ)]
  have eq0 (t : ℝ≥0) : free .circle 0 t = ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) := by simp [free,
    Geometry.project]
  constructor
  · exact ⟨0, by decide, by rw [eq, eq0]; norm_num⟩
  · rintro t ⟨j, hj, e⟩; have j0 : j = 0 := by fin_cases j <;> omega
    subst j; by_contra! lt
    have ht : (t : ℝ) < 1 / 2 := by exact_mod_cast lt
    rw [eq, eq0, AddCircle.coe_eq_coe_iff_of_mem_Ico (a := 0) (p := (1 : ℝ)) (x := (t : ℝ)) (y :=
      1 / 2) ⟨t.2, by linarith⟩ (by norm_num)] at e
    linarith

private lemma circle_pair (t : ℝ≥0) : IsBlock (fun i ↦ coalesce (free .circle) i t)
    {0} ↔ t < 1 / 2 := by
  classical
  rw [pair_fold, singleton_block]
  have zero : attachPath (free .circle) 1 0 = free .circle 0 := by simp [attachPath]
  rw [zero]
  by_cases early : t < 1 / 2
  · refine iff_of_true ?_ early
    have keep : attachPath (free .circle) 1 1 t = free .circle 1 t := by
      simp only [attachPath, Function.update_self, circle_first.csInf_eq]
      split_ifs <;> first | rfl | exact (early.not_ge ‹_›).elim
    rw [keep]; intro eq; exact early.not_ge (circle_first.2 ⟨0, by decide, eq⟩)
  · have partner : IsLeast {j : Fin 2 | j < 1 ∧ free .circle 1 (1 / 2) =
      free .circle j (1 / 2)} 0 := by
      obtain ⟨j, hj, he⟩ := circle_first.1; have : j = 0 := by fin_cases j <;> omega
      subst j; exact ⟨⟨by decide, he⟩, fun _ _ ↦ Fin.zero_le _⟩
    exact iff_of_false (fun h ↦ h (attachPath_after _ circle_first partner (le_of_not_gt early)))
      early

example : occupation (coalesce (free .circle)) {0} = ENNReal.ofReal (1 / 2) := by
  unfold occupation
  have eq : {t : ℝ | 0 ≤ t ∧ IsBlock (fun i ↦ coalesce (free .circle) i t.toNNReal) {0}} =
    Ico 0 (1 / 2) := by
    ext t; change (0 ≤ t ∧ IsBlock _ _) ↔ 0 ≤ t ∧ t < 1 / 2
    rw [circle_pair]; constructor
    · rintro ⟨ht, h⟩
      exact ⟨ht, by simpa using (Real.toNNReal_lt_iff_lt_coe (p := (1 / 2 : ℝ≥0)) ht).mp h⟩
    · rintro ⟨ht, h⟩
      exact ⟨ht, (Real.toNNReal_lt_iff_lt_coe (p := (1 / 2 : ℝ≥0)) ht).mpr (by simpa using h)⟩
  rw [eq, Real.volume_Ico, sub_zero]

example : run .circle 3 2 2 = ({2, 0} : Finset (Fin 3)) ∧ run .line 3 2 2 = ∅ := by decide

-- Label 2 first meets label 1 at time 1, not label 0. At 3/2 its *free* path is zero,
-- but its spliced path is still following label 1 and has value 1/2.
private def three (i : Fin 3) (t : ℝ≥0) : ℝ :=
  if i = 0 then 0 else if i = 1 then 2 - t else 3 - 2 * t

private lemma first_one : IsLeast {t : ℝ≥0 | ∃ j < (1 : Fin 3), three 1 t = three j t} 2 := by
  refine ⟨⟨0, by decide, by norm_num [three]⟩, ?_⟩
  rintro t ⟨j, hj, e⟩; have j0 : j = 0 := by fin_cases j <;> simp_all
  subst j; norm_num [three] at e; exact_mod_cast (show (2 : ℝ) ≤ t by linarith)

private lemma before_two {t : ℝ≥0} (ht : t < 2) : attachPath three 1 1 t = three 1 t := by
  classical
  simp only [attachPath, Function.update_self, first_one.csInf_eq]
  split_ifs <;> first | rfl | exact (ht.not_ge ‹_›).elim

example : (coalesce three 2 (3 / 2) : ℝ) = 1 / 2 ∧ three 2 (3 / 2) = 0 := by
  let y := attachPath three 1
  have yz (t : ℝ≥0) : y 0 t = 0 := by simp [y, attachPath, three]
  have yt (t : ℝ≥0) : y 2 t = 3 - 2 * t := by norm_num [y, attachPath, three]
  have hy : IsLeast {t : ℝ≥0 | ∃ j < (2 : Fin 3), y 2 t = y j t} 1 := by
    refine ⟨⟨1, by decide, ?_⟩, ?_⟩
    · rw [yt, show y 1 1 = three 1 1 from before_two (by norm_num)]; norm_num [three]
    · rintro t ⟨j, hj, e⟩; by_contra! small
      have tr : (t : ℝ) < 1 := by exact_mod_cast small
      have mid : y 1 t = three 1 t := before_two (small.trans (by norm_num))
      fin_cases j <;> norm_num [yt, yz, mid, three] at e hj <;> linarith
  have low : IsLeast {j : Fin 3 | j < 2 ∧ y 2 1 = y j 1} 1 := by
    refine ⟨⟨by decide, ?_⟩, ?_⟩
    · rw [yt, show y 1 1 = three 1 1 from before_two (by norm_num)]; norm_num [three]
    · rintro j ⟨hj, e⟩; fin_cases j
      · norm_num [yz, yt] at e
      · decide
      · decide
  have z : attachPath three 0 = three := attachPath_of_no_contact _ _ (by simp)
  have fold : coalesce three = attachPath y 2 := by
    unfold coalesce; rw [show List.finRange 3 = [0, 1, 2] by decide]; simp [z, y]
  rw [fold, attachPath_after y hy low (by exact_mod_cast (show (1 : ℝ) ≤ 3 / 2 by norm_num) : (1 :
    ℝ≥0) ≤ 3 / 2),
    show y 1 (3 / 2) = three 1 (3 / 2) from before_two (by norm_num)]
  norm_num [three]

private abbrev W := ℝ≥0 → ℝ

example : ∃ (P : Measure (Fin 3 → W)) (D : Drivers 3 P), IsProbabilityMeasure P ∧
    (∀ g, AEMeasurable (D.branchLength g 2 2) P) ∧
    ∀ᵐ ω ∂P, D.totalLength .line 2 ω ≠ ∞ ∧ D.totalLength .circle 2 ω ≠ ∞ := by
  obtain ⟨μ, pre⟩ := exists_isPreBrownianReal_eval
  let := pre.isGaussianProcess.isProbabilityMeasure
  obtain ⟨B, hm, _, _, hB⟩ := pre.exists_isBrownianReal_modification fun t ↦ measurable_pi_apply t
  let D := Drivers.ofProduct hB hm 3
  have regular (g : Geometry) := properLength_regular D g (m := 2) (by decide) (by decide)
  exact ⟨_, D, inferInstance, fun g ↦ (regular g).1 2, (regular .line).2.and (regular .circle).2⟩

end MathlibExtTest.Probability.CoalescingBrownianRegularity
