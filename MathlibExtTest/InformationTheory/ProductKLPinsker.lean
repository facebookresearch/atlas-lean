/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.ProductKLPinsker
import MathlibExt.InformationTheory.MeasurePinsker
import MathlibExt.MeasureTheory.Measure.PiWithDensity
import Mathlib.MeasureTheory.Measure.Decomposition.Hahn

/-! # Tests for KL tensorization and product Pinsker bounds -/

open InformationTheory MeasureTheory
open MathlibExt.Probability.TotalVariationDistance
open MathlibExt.InformationTheory.MeasurePinsker (totalVariationDist_eq_of_isHahnDecomposition)
open scoped ENNReal

noncomputable section

private def threePoint (r : ℝ) (h₀ : 0 ≤ r) (h₁ : r ≤ 1) : PMF (Fin 3) :=
  PMF.ofFintype ![ENNReal.ofReal r, ENNReal.ofReal (1 - r), 0] (by
    simp [Fin.sum_univ_three, ← ENNReal.ofReal_add h₀ (sub_nonneg.mpr h₁)])

private def point : PMF (Fin 3) := PMF.pure 0

private def mixed (i : Fin 2) : PMF (Fin 3) :=
  if i = 0 then threePoint (3 / 4) (by norm_num) (by norm_num)
  else threePoint (2 / 3) (by norm_num) (by norm_num)

private def repeated : PMF (Fin 3) := threePoint (3 / 4) (by norm_num) (by norm_num)

private lemma threePoint_zero (r : ℝ) (h₀ : 0 ≤ r) (h₁ : r ≤ 1) :
    (threePoint r h₀ h₁).toMeasure.real {0} = r := by
  rw [toMeasure_real_singleton]
  simp [threePoint, ENNReal.toReal_ofReal h₀]

private lemma mixed_real_zero (i : Fin 2) :
    (mixed i).toMeasure.real {0} = if i = 0 then 3 / 4 else 2 / 3 := by
  by_cases hi : i = 0 <;> simp [mixed, hi, threePoint_zero]

-- Compute the relevant product atom directly from the coordinate masses.
private lemma pi_real_singleton {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]
    (x : ∀ i, X i) : (Measure.pi μ).real {x} = ∏ i, (μ i).real {x i} := by
  simp only [measureReal_def, Measure.pi_singleton, ENNReal.toReal_prod]

private lemma point_pi (n : ℕ) :
    Measure.pi (fun _ : Fin n ↦ point.toMeasure) = Measure.dirac (fun _ : Fin n ↦ (0 : Fin 3)) := by
  classical
  simp only [point, PMF.toMeasure_pure]
  apply Measure.ext_of_singleton
  intro x
  by_cases hx : x = fun _ ↦ 0
  · subst x
    simp
  · obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by simpa [funext_iff] using hx
    rw [Measure.pi_singleton, Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])]
    exact ((dirac_eq_zero_iff_notMem (measurableSet_singleton x)).2
      (by simpa [eq_comm] using hx)).symm

-- For a point mass, sum the KL terms directly, and compute TV at the Hahn set {x}.
private lemma point_computations {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (x : α) (Q : Measure α) [IsProbabilityMeasure Q]
    (hx : Q.real {x} ≠ 0) :
    (klDiv (Measure.dirac x) Q).toReal = Real.log (1 / Q.real {x}) ∧
      totalVariationDist (Measure.dirac x) Q = 1 - Q.real {x} := by
  classical
  have hQ : Q {x} ≠ 0 := fun h ↦ hx (by simp [measureReal_def, h])
  have hac : Measure.dirac x ≪ Q := by
    refine Measure.AbsolutelyContinuous.mk fun s hs hs₀ ↦ (dirac_eq_zero_iff_notMem hs).2 ?_
    exact fun hxs ↦ hQ (measure_mono_null (Set.singleton_subset_iff.mpr hxs) hs₀)
  constructor
  · rw [toReal_klDiv_eq_sum hac (by simp), Finset.sum_eq_single x]
    · simp [measureReal_def]
    · intro y _ hy
      simp [measureReal_def, Set.indicator_of_notMem, Ne.symm hy]
    · simp
  · have hHahn : IsHahnDecomposition Q (Measure.dirac x) {x} := by
      refine ⟨measurableSet_singleton x, ?_, ?_⟩
      · rw [Measure.restrict_singleton, Measure.restrict_singleton]
        simp only [Measure.dirac_apply_of_mem (Set.mem_singleton x), one_smul]
        exact Measure.le_iff'.2 fun s ↦ by
          rw [smul_apply, smul_eq_mul]
          exact mul_le_of_le_one_left' prob_le_one
      · rw [restrict_dirac, ite_eq_right (by simp)]
        exact Measure.le_iff'.2 fun s ↦ by simp
    rw [totalVariationDist_comm, totalVariationDist_eq_of_isHahnDecomposition hHahn]
    simp [measureReal_def]

-- An empty product is the point mass on the empty tuple; both quantities vanish.
example (p q : Fin 0 → PMF (Fin 3)) :
    let P := Measure.pi (fun i ↦ (p i).toMeasure)
    let Q := Measure.pi (fun i ↦ (q i).toMeasure)
    (klDiv P Q).toReal = 0 ∧ totalVariationDist P Q = 0 := by
  dsimp only
  have hp := Measure.pi_of_empty (fun i ↦ (p i).toMeasure) (fun _ ↦ (0 : Fin 3))
  have hq := Measure.pi_of_empty (fun i ↦ (q i).toMeasure) (fun _ ↦ (0 : Fin 3))
  simp only [hp, hq, klDiv_self, ENNReal.toReal_zero, totalVariationDist_self, and_self]

-- An atom with coordinate 1 equal to 2 is charged by neither product.
example (x : Fin 2 → Fin 3) (hx : x 1 = 2) :
    Measure.pi (fun _ : Fin 2 ↦ point.toMeasure) {x} = 0 ∧
      Measure.pi (fun i ↦ (mixed i).toMeasure) {x} = 0 := by
  constructor <;> rw [Measure.pi_singleton]
  · apply Finset.prod_eq_zero (Finset.mem_univ (1 : Fin 2))
    simp [point, hx, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  · apply Finset.prod_eq_zero (Finset.mem_univ (1 : Fin 2))
    simp [mixed, threePoint, hx, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]

-- Two different coordinate laws, with a shared zero at 2 in each coordinate.
-- The Q mass at the P atom is (3/4)(2/3) = 1/2, so the exact KL and TV are log 2 and 1/2.
example :
    let P := Measure.pi (fun _ : Fin 2 ↦ point.toMeasure)
    let Q := Measure.pi (fun i ↦ (mixed i).toMeasure)
    (klDiv P Q).toReal = ∑ i : Fin 2, (klDiv point.toMeasure (mixed i).toMeasure).toReal ∧
      totalVariationDist P Q = 1 / 2 ∧
      totalVariationDist P Q ≤
        Real.sqrt ((∑ i : Fin 2, (klDiv point.toMeasure (mixed i).toMeasure).toReal) / 2) := by
  dsimp only
  have hmass : (Measure.pi (fun i ↦ (mixed i).toMeasure)).real {fun _ ↦ 0} = 1 / 2 := by
    rw [pi_real_singleton, Fin.prod_univ_two]
    norm_num [mixed_real_zero]
  have hjoint := point_computations (fun _ ↦ (0 : Fin 3))
    (Measure.pi (fun i ↦ (mixed i).toMeasure)) (hmass ▸ by norm_num)
  rw [hmass] at hjoint
  have hCoord (i : Fin 2) : (klDiv point.toMeasure (mixed i).toMeasure).toReal =
      if i = 0 then Real.log (4 / 3) else Real.log (3 / 2) := by
    rw [point, PMF.toMeasure_pure]
    have h := (point_computations 0 (mixed i).toMeasure
      (by rw [mixed_real_zero]; split <;> norm_num)).1
    by_cases hi : i = 0 <;> simpa [mixed_real_zero, hi] using h
  have hsum : (∑ i : Fin 2, (klDiv point.toMeasure (mixed i).toMeasure).toReal) = Real.log 2 := by
    rw [Fin.sum_univ_two, hCoord, hCoord]
    norm_num
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  simp only [point_pi, hjoint.1, hjoint.2, hsum]
  refine ⟨by norm_num, by norm_num, Real.le_sqrt_of_sq_le ?_⟩
  have h := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)
  norm_num at h ⊢
  linarith

-- For two identical factors, Q has mass 9/16 at the P atom. Check the power formula
-- and the distance bound from the exact masses rather than from tensorization.
example :
    let P := Measure.pi (fun _ : Fin 2 ↦ point.toMeasure)
    let Q := Measure.pi (fun _ : Fin 2 ↦ repeated.toMeasure)
    (klDiv P Q).toReal = 2 * (klDiv point.toMeasure repeated.toMeasure).toReal ∧
      totalVariationDist P Q = 7 / 16 ∧
      totalVariationDist P Q ≤
        Real.sqrt (2 * (klDiv point.toMeasure repeated.toMeasure).toReal / 2) := by
  dsimp only
  have hsingle : repeated.toMeasure.real {0} = 3 / 4 := by simp [repeated, threePoint_zero]
  have hmass : (Measure.pi (fun _ : Fin 2 ↦ repeated.toMeasure)).real {fun _ ↦ 0} = 9 / 16 := by
    rw [pi_real_singleton, Fin.prod_univ_two, hsingle]
    norm_num
  have hjoint := point_computations (fun _ ↦ (0 : Fin 3))
    (Measure.pi (fun _ : Fin 2 ↦ repeated.toMeasure)) (hmass ▸ by norm_num)
  have hbase := (point_computations (0 : Fin 3) repeated.toMeasure (hsingle ▸ by norm_num)).1
  rw [hmass] at hjoint
  rw [hsingle] at hbase
  have hbase' : (klDiv point.toMeasure repeated.toMeasure).toReal = Real.log (1 / (3 / 4)) := by
    simpa only [point, PMF.toMeasure_pure] using hbase
  simp only [point_pi, hjoint.1, hjoint.2, hbase']
  refine ⟨?_, by norm_num, Real.le_sqrt_of_sq_le ?_⟩
  · rw [two_mul, ← Real.log_mul (by positivity) (by positivity)]
    norm_num
  · have h := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 4 / 3 by norm_num)
    norm_num at h ⊢
    linarith

-- The API also applies to the nonidentical families above, including shared zeros.
example :
    let P := Measure.pi (fun _ : Fin 2 ↦ point.toMeasure)
    let Q := Measure.pi (fun i ↦ (mixed i).toMeasure)
    totalVariationDist P Q ≤
      Real.sqrt ((∑ i : Fin 2, (klDiv point.toMeasure (mixed i).toMeasure).toReal) / 2) := by
  refine (klDiv_pi_eq_sum_and_tv_le.1 (fun _ : Fin 2 ↦ point) mixed fun i ↦ ?_).2
  intro a ha
  have ha₀ : a = 0 := (PMF.mem_support_pure_iff _ _).1 ha
  subst a
  refine (PMF.mem_support_iff _ _).2 ?_
  by_cases hi : i = 0 <;> simp [mixed, hi, threePoint]

-- Both factors of P are fair on {0, 1}. Q biases only the first factor. The four
-- nonzero P atoms have mass 1/4, with Q masses 3/8, 3/8, 1/8, and 1/8.
example :
    let fair := threePoint (1 / 2) (by norm_num) (by norm_num)
    let p : Fin 2 → PMF (Fin 3) := fun _ ↦ fair
    let q : Fin 2 → PMF (Fin 3) := fun i ↦ if i = 0 then repeated else fair
    let P := Measure.pi (fun i ↦ (p i).toMeasure)
    let Q := Measure.pi (fun i ↦ (q i).toMeasure)
    (klDiv P Q).toReal = (1 / 2 : ℝ) * Real.log (4 / 3) ∧
      (∑ i, (klDiv (p i).toMeasure (q i).toMeasure).toReal) =
        (1 / 2 : ℝ) * Real.log (4 / 3) := by
  classical
  intro fair p q P Q
  have hzero (i : Fin 2) (a : Fin 3) : q i a = 0 → p i a = 0 := by
    by_cases hi : i = 0
    · fin_cases a <;> norm_num [p, q, hi, fair, repeated, threePoint, ENNReal.ofReal_eq_zero]
    · simp [p, q, hi]
  have hac : P ≪ Q := pi_absolutelyContinuous_fintype _ _
    (fun i ↦ toMeasure_absolutelyContinuous (hzero i))
  have hjoint : (klDiv P Q).toReal = (1 / 2 : ℝ) * Real.log (4 / 3) := by
    rw [toReal_klDiv_eq_sum hac (by simp)]
    let w (x : Fin 2 → Fin 3) := P.real {x} * Real.log (P.real {x} / Q.real {x})
    change (∑ x, w x) = _
    have hmass (r : Fin 2 → PMF (Fin 3)) (a b : Fin 3) :
        (Measure.pi (fun i ↦ (r i).toMeasure)).real {![a, b]} =
          (r 0).toMeasure.real {a} * (r 1).toMeasure.real {b} := by
      rw [pi_real_singleton, Fin.prod_univ_two]
      rfl
    calc
      ∑ x, w x = ∑ a : Fin 3, ∑ b : Fin 3, w ![a, b] := by
        rw [← (piFinTwoEquiv (fun _ ↦ Fin 3)).symm.sum_comp w, Fintype.sum_prod_type]
        rfl
      _ = (1 / 4 : ℝ) * Real.log (2 / 3) + 1 / 4 * Real.log (2 / 3) +
          (1 / 4 * Real.log 2 + 1 / 4 * Real.log 2) := by
        simp only [w, P, Q, hmass, toMeasure_real_singleton]
        norm_num [Fin.sum_univ_three, p, q, fair, repeated, threePoint, ENNReal.toReal_ofReal]
      _ = (1 / 2 : ℝ) * Real.log (4 / 3) := by
        have hlog : Real.log (2 / 3) + Real.log 2 = Real.log (4 / 3) := by
          rw [← Real.log_mul (by norm_num) (by norm_num)]
          norm_num
        rw [← hlog]
        ring
  have hs (i : Fin 2) : (p i).support ⊆ (q i).support := by
    intro a ha
    rw [PMF.mem_support_iff] at ha ⊢
    exact mt (hzero i a) ha
  exact ⟨hjoint, (klDiv_pi_eq_sum_and_tv_le.1 p q hs).1.symm.trans hjoint⟩
