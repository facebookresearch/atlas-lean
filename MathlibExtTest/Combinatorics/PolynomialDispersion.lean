/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.PolynomialDispersion

open Polynomial MathlibExt.Combinatorics.PolynomialDispersion

private lemma one_dispersionShifts (b : Polynomial ℚ) : dispersionShifts 1 b = ∅ := by
  ext h
  simp [dispersionShifts, EuclideanDomain.gcd_one_left]

example (b : Polynomial ℚ) : dispersion 1 b = ⊥ := by
  simp [dispersion, one_dispersionShifts]

private lemma linear_dispersionShifts :
    dispersionShifts (X : Polynomial ℚ) (X - C 1) = {1} := by
  let : DecidableEq ℚ := fun a b => Classical.propDecidable (a = b)
  ext h
  have translated : taylor (h : ℚ) (X - C 1) = X + C ((h : ℚ) - 1) := by
    rw [map_sub, taylor_X, taylor_C, add_sub_assoc, ← map_sub]
  simp only [dispersionShifts, Set.mem_ofPred_eq, translated, Set.mem_singleton_iff]
  constructor
  · intro positive
    by_contra ne
    have hne : (h : ℚ) ≠ 1 := by exact_mod_cast ne
    have hd := dvd_sub (EuclideanDomain.gcd_dvd_right (X : Polynomial ℚ) (X + C ((h : ℚ) - 1)))
      (EuclideanDomain.gcd_dvd_left X (X + C ((h : ℚ) - 1)))
    have cancel : X + C ((h : ℚ) - 1) - X = C ((h : ℚ) - 1) := by abel
    rw [cancel] at hd
    have upper := natDegree_le_of_dvd hd (C_ne_zero.mpr (sub_ne_zero.mpr hne))
    rw [natDegree_C] at upper
    exact (by decide : ¬ 1 ≤ (0 : ℕ)) (positive.trans upper)
  · rintro rfl
    simp [EuclideanDomain.gcd_self]

example : dispersion (X : Polynomial ℚ) (X - C 1) = 1 := by
  rw [dispersion, linear_dispersionShifts, Set.image_singleton, csSup_singleton]
  rfl

example : shiftResultant (C 2 : Polynomial ℚ) X = C 2 := by
  simp [shiftResultant]

example : shiftResultant (X : Polynomial ℚ) (X - C 1) = X - C 1 := by
  rw [shiftResultant, Polynomial.map_X, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
    natDegree_sub_C, natDegree_X]
  let g : Polynomial (Polynomial ℚ) := taylor X (X - C (C 1))
  have hg : g.natDegree ≤ 1 := by
    dsimp only [g]
    rw [natDegree_taylor, natDegree_sub_C, natDegree_X]
  have evaluate := resultant_X_sub_C_left (g := g) (n := 1) (0 : Polynomial ℚ) hg
  rw [map_zero, sub_zero] at evaluate
  simpa only [g, taylor_eval, zero_add, eval_sub, eval_X, eval_C] using evaluate
