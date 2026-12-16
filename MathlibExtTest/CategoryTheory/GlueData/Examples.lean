/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.CategoryTheory.GlueData

/-!
Ordinary gluing data for two two-point charts meeting in one point, and for the empty family.
Only chart/overlap maps and their ordinary cocycle conditions are supplied.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace MathlibExtTest.CategoryTheory.GlueData.Examples

universe w

/-- Three pairwise distinct indices cannot occur in the two-chart family. -/
theorem noThreeDistinct (i j k : ULift.{w} Bool)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) : False := by
  rcases i with ⟨i⟩
  rcases j with ⟨j⟩
  rcases k with ⟨k⟩
  cases i <;> cases j <;> cases k <;> contradiction

/-- Two two-point charts with a single proper overlap. -/
def twoChartsCore : GlueData' (Type w) where
  J := ULift.{w} Bool
  U _ := ULift.{w} (Fin 2)
  V _ _ _ := ULift.{w} PUnit
  f i _ _ := TypeCat.ofHom (fun _ ↦ ULift.up (if i.down then (0 : Fin 2) else 1))
  f_mono := by
    intro i j hij
    rw [mono_iff_injective]
    intro x y h
    exact Subsingleton.elim _ _
  t _ _ _ := 𝟙 _
  t_inv := by intro i j hij; simp
  t' := by
    intro i j k hij hik hjk
    exact (noThreeDistinct i j k hij hik hjk).elim
  t_fac := by
    intro i j k hij hik hjk
    exact (noThreeDistinct i j k hij hik hjk).elim
  cocycle := by
    intro i j k hij hik hjk
    exact (noThreeDistinct i j k hij hik hjk).elim

/-- Mathlib fills the diagonal pieces and constructs the full ordinary gluing datum. -/
def twoCharts : GlueData (Type w) := GlueData.ofGlueData' twoChartsCore

/-- The left chart index. -/
def left : twoCharts.{w}.J := ULift.up false

/-- The right chart index. -/
def right : twoCharts.{w}.J := ULift.up true

/-- A gluing datum with no chart or overlap objects. -/
def emptyCharts : GlueData (Type w) where
  J := PEmpty.{w + 1}
  U i := i.elim
  V ij := ij.1.elim
  f i _ := i.elim
  f_mono := by intro i; exact i.elim
  f_hasPullback := by intro i; exact i.elim
  f_id := by intro i; exact i.elim
  t i _ := i.elim
  t_id := by intro i; exact i.elim
  t' i _ _ := i.elim
  t_fac := by intro i; exact i.elim
  cocycle := by intro i; exact i.elim

end MathlibExtTest.CategoryTheory.GlueData.Examples
