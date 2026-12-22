/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.ExponentSystemGluing
import Mathlib.Algebra.Group.Basic

open GroupKnapsack

-- Constants contribute no name; repetitions and order survive across equations.
example : exponentSystemNames
    ([[.const 0, .pow 1 true], [.pow 2 false, .pow 3 true]] :
      List (List (ExponentFactor ℕ Bool))) = [true, false, true] := rfl

private def zeroPower {G : Type*} (g : G) (i : Bool) : List (List (ExponentFactor G Bool)) :=
  [[.pow g i]]

private def basePower {G : Type*} [Group G] (g : G) (i : Bool) :
    List (List (ExponentFactor G Bool)) := [[.pow g i, .const g⁻¹]]

private theorem zeroPowerWitness {G : Type*} [Group G] (g : G) (i : Bool) :
    IsExponentSystemWitness (zeroPower g i) (fun _ => 0) := by
  intro e he
  obtain rfl := List.mem_singleton.mp he
  simp [ExponentFactor.eval]

private theorem basePowerWitness {G : Type*} [Group G] (g : G) (i : Bool) :
    IsExponentSystemWitness (basePower g i) (fun _ => 1) := by
  intro e he
  obtain rfl := List.mem_singleton.mp he
  simp [ExponentFactor.eval]

-- The assignments disagree everywhere, but their respective used names are disjoint.
example {G : Type*} [Group G] (g : G) :
    ExponentSystemSolvable (zeroPower g false ++ basePower g true) := by
  apply (exponentSystemSolvable_append_iff_of_disjoint _ _ ?_).mpr
  · exact ⟨⟨_, zeroPowerWitness g false⟩, ⟨_, basePowerWitness g true⟩⟩
  · intro i hl hr
    have hfalse : i = false := by simpa [mem_exponentSystemNames_iff, zeroPower] using hl
    have htrue : i = true := by simpa [mem_exponentSystemNames_iff, basePower] using hr
    exact Bool.noConfusion (hfalse.symm.trans htrue)

-- Two individually solvable systems can impose incompatible values on their shared name.
example {G : Type*} [Group G] (g : G) (hg : g ≠ 1) :
    ¬ ExponentSystemSolvable (zeroPower g false ++ basePower g false) := by
  intro h
  obtain ⟨x, y, hx, hy, agree⟩ := (exponentSystemSolvable_append_iff _ _).mp h
  have he : x false = y false := agree false
    ((mem_exponentSystemNames_iff _ _).mpr ⟨_, List.mem_singleton_self _, g, by simp⟩)
    ((mem_exponentSystemNames_iff _ _).mpr ⟨_, List.mem_singleton_self _, g, by simp⟩)
  have h₁ : g ^ x false = 1 := by
    simpa [ExponentFactor.eval] using hx [.pow g false] (by simp [zeroPower])
  have h₂ : g ^ y false * g⁻¹ = 1 := by
    simpa [ExponentFactor.eval] using hy [.pow g false, .const g⁻¹] (by simp [basePower])
  rw [← he, h₁, one_mul, inv_eq_one] at h₂
  exact hg h₂
