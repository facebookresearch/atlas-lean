/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.PatternRegularity

/-! ## Two-by-two controls for regularity under supported perturbations -/

open Matrix

universe u

private abbrev identity : Matrix (Fin 2) (Fin 2) ℝ := 1

private def upper : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j => if i = 0 ∧ j = 1 then -1 else 0

private def full {n : Type*} : Matrix n n ℝ := Matrix.of fun _ _ => 1

-- Row 1 is a zero row. Its equation sets x 1 to zero, so row 0 joins in the next step.
private theorem upperClosure : regularityClosure identity upper = Finset.univ := by
  have hleast := regularityClosure_isLeast identity upper
  have h1 : (1 : Fin 2) ∈ regularityClosure identity upper :=
    hleast.1.1 1 (by simp [upper])
  have h0 : (0 : Fin 2) ∈ regularityClosure identity upper := by
    apply hleast.1.2
    apply (mem_regularityClosureStep identity upper _ 0).2
    right
    intro x hx j hj
    have hj1 : j = 1 := by
      by_contra h
      simp [upper, h] at hj
    subst j
    simpa [identity] using hx 1 h1
  exact Finset.eq_univ_of_forall fun i => by fin_cases i <;> assumption

-- The nonzero upper pattern preserves nonsingularity and the characterization yields full closure.
private theorem upperCriterion :
    IsUnit identity.det ∧ regularityClosure identity upper = Finset.univ := by
  apply (patternRegular_iff identity upper).1
  intro E hE
  have h00 := hE 0 0 (by simp [upper])
  have h10 := hE 1 0 (by simp [upper])
  have h11 := hE 1 1 (by simp [upper])
  rw [Matrix.det_fin_two]
  simp [identity, h00, h10, h11]

-- The empty row set is closed for the full pattern, since the all-ones vector is unrestricted.
private theorem fullClosure : regularityClosure identity full = ∅ := by
  apply le_antisymm _ (Finset.empty_subset _)
  refine (regularityClosure_isLeast identity full).2 ?_
  refine ⟨?_, ?_⟩
  · intro i hi
    have : (1 : ℝ) = 0 := hi 0
    exact (one_ne_zero this).elim
  · intro i hi
    rcases (mem_regularityClosureStep identity full ∅ i).1 hi with hi | hi
    · exact hi
    · have : (1 : ℝ) = 0 := hi (fun _ => 1) (by simp) 0 (by simp [full])
      exact (one_ne_zero this).elim

private theorem fullNotRegular :
    ¬ ∀ E : Matrix (Fin 2) (Fin 2) ℝ,
      (∀ i j, full i j = 0 → E i j = 0) → IsUnit (identity + E).det := by
  intro h
  have hclosed := ((patternRegular_iff identity full).1 h).2
  rw [fullClosure] at hclosed
  have hzero : (0 : Fin 2) ∈ (Finset.univ : Finset (Fin 2)) := Finset.mem_univ _
  rw [← hclosed] at hzero
  simp at hzero

-- The reverse implication also accepts a two-element index in any higher universe.
private theorem fullClosure_ne_univ :
    regularityClosure (1 : Matrix (ULift.{u} (Fin 2)) (ULift.{u} (Fin 2)) ℝ) full ≠
      Finset.univ := by
  let A : Matrix (ULift.{u} (Fin 2)) (ULift.{u} (Fin 2)) ℝ := 1
  intro hclosed
  have h := (patternRegular_iff A full).2 ⟨by simp [A], hclosed⟩
  have hsingular := h (-A) (by simp [full])
  simp at hsingular
