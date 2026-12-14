/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.ExponentSystemRenaming
import Mathlib.Algebra.Group.Basic

open GroupKnapsack

private def oneVariable {G : Type*} [Group G] (g : G) : List (List (ExponentFactor G Bool)) :=
  [[.pow g false, .const g⁻¹]]

-- Identifying an unused name with the only used name does not affect solvability.
example {G : Type*} [Group G] (g : G) :
    ExponentSystemSolvable (renameExponentSystem (fun _ => ()) (oneVariable g)) ↔
      ExponentSystemSolvable (oneVariable g) := by
  have used_is_false (b : Bool) (h : ExponentSystemUses (oneVariable g) b) : b = false := by
    obtain ⟨equation, he, a, ha⟩ := h
    have heq : equation = [.pow g false, .const g⁻¹] := List.mem_singleton.mp he
    rw [heq] at ha
    have hh : a = g ∧ b = false := by simpa using ha
    exact hh.2
  exact exponentSystemSolvable_rename_iff_of_injectiveOn _ _
    (fun ⦃_ _⦄ hi hj _ => (used_is_false _ hi).trans (used_is_false _ hj).symm)

private def incompatible {G : Type*} [Group G] (g : G) : List (List (ExponentFactor G Bool)) :=
  [[.pow g false], [.pow g true, .const g⁻¹]]

-- Merging two actually used names can impose incompatible exponent constraints.
example {G : Type*} [Group G] (g : G) (hg : g ≠ 1) :
    ExponentSystemSolvable (incompatible g) ∧
      ¬ ExponentSystemSolvable (renameExponentSystem (fun _ => ()) (incompatible g)) := by
  constructor
  · refine ⟨fun b => if b then 1 else 0, ?_⟩
    simp [incompatible, ExponentFactor.eval]
  · rintro ⟨y, hy⟩
    have h₁ : g ^ y () = 1 := by
      simpa [ExponentFactor.eval] using hy [.pow g ()]
        (by simp [renameExponentSystem, incompatible, ExponentFactor.rename])
    have h₂ : g ^ y () * g⁻¹ = 1 := by
      simpa [ExponentFactor.eval] using hy [.pow g (), .const g⁻¹]
        (by simp [renameExponentSystem, incompatible, ExponentFactor.rename])
    rw [h₁, one_mul] at h₂
    exact hg (inv_eq_one.mp h₂)
