/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.FirstOrder.MetricExistsForall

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

-- The scalar field and metric operations may occur together with rational coefficients.
example (X : Type*) [MetricSpace X] (v : Fin 1 → ℝ) (w : Fin 2 → X) :
    (Term.times (.rat (1/2)) (.distance 0 1) : Term 1 2).eval v w =
      (1 / 2 : ℝ) * dist (w 0) (w 1) := by simp [Term.eval]

example : (⟨0, 0, 1, 0, .bot⟩ : Sentence).code ≠ (⟨1, 0, 0, 0, .bot⟩ : Sentence).code :=
  fun h ↦ by cases Sentence.code_injective h
