/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.FirstOrder.MetricExistsForall
import Mathlib.NumberTheory.Real.Irrational

open Cslib.Logic.MetricExistsForall

-- One point must be chosen *before* the universally quantified point.
private abbrev singletonTest : Sentence := ⟨0, 1, 0, 1, .pointEq 0 1⟩

private theorem singletonTest_iff (X : Type*) [MetricSpace X] :
    singletonTest.Holds X ↔ ∃ x : X, ∀ y : X, x = y := by
  constructor
  · rintro ⟨_, w, h⟩
    refine ⟨w 0, fun y ↦ ?_⟩
    exact h Fin.elim0 (fun _ ↦ y)
  · rintro ⟨x, h⟩
    exact ⟨Fin.elim0, fun _ ↦ x, fun _ v ↦ h (v 0)⟩

example : ¬ singletonTest.Holds ℤ := by
  rintro h
  obtain ⟨x, hx⟩ := (singletonTest_iff ℤ).mp h
  exact Int.zero_ne_one ((hx 0).symm.trans (hx 1))

example (K : Set Space) (hK : integerLine ∈ K) : singletonTest.code ∉ ValidCodes K := by
  intro h
  have hz := (code_mem_validCodes _).mp h integerLine hK
  obtain ⟨x, hx⟩ := (singletonTest_iff ℤ).mp hz
  exact Int.zero_ne_one ((hx 0).symm.trans (hx 1))

-- The universal block ranges over real scalars, not only rationals or integers. The witnesses
-- need not vary with the scalar: a fixed point's self-distance vanishes identically.
private def zeroDistance : Sentence :=
  ⟨0, 1, 1, 0, .scalarEq (.plus (.distance 0 0) (.scalar 0)) (.scalar 0)⟩

example (M : Space) : zeroDistance.Holds M.carrier := by
  refine ⟨Fin.elim0, fun _ ↦ Classical.choice M.nonempty, ?_⟩
  intro u v
  simp [zeroDistance, QF.Realize, Term.eval]

-- A real scalar witness for x² = 2 exists regardless of the point carrier. The analogous
-- rational field sentence fails: replacing the scalar sort by rationals changes truth.
private abbrev squareTwo : Sentence :=
  ⟨1, 0, 0, 0, .scalarEq (.times (.scalar 0) (.scalar 0)) (.rat 2)⟩

example (M : Space) : squareTwo.Holds M.carrier := by
  refine ⟨fun _ ↦ Real.sqrt 2, Fin.elim0, fun _ _ ↦ ?_⟩
  change Real.sqrt 2 * Real.sqrt 2 = ((2 : ℚ) : ℝ)
  norm_num [← pow_two, Real.sq_sqrt]

example : ¬ ∃ q : ℚ, q * q = 2 := by
  rintro ⟨q, hq⟩
  have h : (q : ℝ) ^ 2 = 2 := by exact_mod_cast (show q ^ 2 = 2 by simpa [pow_two] using hq)
  have hh : Real.sqrt 2 = |(q : ℝ)| := by rw [← h, Real.sqrt_sq_eq_abs]
  exact irrational_sqrt_two ⟨|q|, by simpa using hh.symm⟩

-- A discrete metric would give 1 here, so this checks the actual metric of the bundled line.
example : @dist integerLine.carrier integerLine.metric.toDist (0 : ℤ) (2 : ℤ) = 2 := by
  change dist (0 : ℤ) 2 = 2
  norm_num [Int.dist_eq]

-- The scalar field and metric operations may occur together with rational coefficients.
example (X : Type*) [MetricSpace X] (v : Fin 1 → ℝ) (w : Fin 2 → X) :
    (Term.times (.rat (1/2)) (.distance 0 1) : Term 1 2).eval v w =
      (1 / 2 : ℝ) * dist (w 0) (w 1) := by simp [Term.eval]

example : (⟨0, 0, 1, 0, .bot⟩ : Sentence).code ≠ (⟨1, 0, 0, 0, .bot⟩ : Sentence).code :=
  fun h ↦ by cases Sentence.code_injective h
