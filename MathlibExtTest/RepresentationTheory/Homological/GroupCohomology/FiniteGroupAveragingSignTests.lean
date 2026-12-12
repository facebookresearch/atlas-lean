/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RepresentationTheory.Homological.GroupCohomology.FiniteGroupAveragingH23
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.Data.ZMod.Basic
meta import Mathlib.Tactic.NormNum
meta import Mathlib.Tactic.FinCases

/-!
# Invertible group order and the visible degree-three averaging sign

C₂ has invertible order over ZMod 3, and its second and third cohomology vanish by averaging.
For b(g,h)=[g=s], the literal three-coboundary z=δb is nonzero. Its last-coordinate sum has
differential -2z, so the negative averaging sign recovers z; the unsigned average gives -z.
-/

open CategoryTheory groupCohomology
noncomputable section
set_option autoImplicit false

namespace FiniteGroupAveragingSignTests

private abbrev C := Multiplicative (ZMod 2)
private abbrev R := ZMod 3
private abbrev A : Rep R C := Rep.trivial R C R
private def s : C := Multiplicative.ofAdd (1 : ZMod 2)
private lemma card_two : Fintype.card C = 2 := by decide

private def orderUnit : Rˣ := ⟨2, 2, by decide, by decide⟩
private lemma card_unit : IsUnit (Fintype.card C : R) := by
  rw [card_two]
  exact ⟨orderUnit, rfl⟩

private def b : C × C → A := fun p => if p.1 = s then 1 else 0
private def z : cocycles₃ A := ⟨d₂₃ A b, d₂₃_apply_mem_cocycles₃ (A := A) b⟩

private lemma z_sss : z (s, s, s) = (1 : R) := by decide
private lemma z_one_ss : z (1, s, s) = (0 : R) := by decide
private lemma z_nonzero : (z : C × C × C → A) ≠ 0 := by
  intro h
  have he := congrFun h (s, s, s)
  rw [z_sss] at he
  exact one_ne_zero he

private def z₂ : cocycles₂ A :=
  ⟨fun _ => 1, (mem_cocycles₂_def _).mpr (fun g h i => by
    change (1 : R) - 1 + 1 - 1 = 0
    simp)⟩

example : (d₁₂ A).hom (averageLastCochainTwo A card_unit z₂) (s, s) = (1 : R) := by
  have h := congrFun (d₁₂_averageLastCochainTwo A card_unit z₂) (s, s)
  exact h

private def lastSum : C × C → A := fun p => ∑ t : C, z (p.1, p.2, t)
private lemma lastSum_d : d₂₃ A lastSum = -((2 : ℕ) • (z : C × C × C → A)) := by
  funext p
  rcases p with ⟨g, h, i⟩
  fin_cases g <;> fin_cases h <;> fin_cases i <;> decide

private def recovered : C × C → A := averageLastCochainThree A card_unit z
private def unsigned : C × C → A := -recovered

private lemma recovered_d : d₂₃ A recovered = (z : C × C × C → A) :=
  d₂₃_averageLastCochainThree A card_unit z

example : Subsingleton (H2 A) := H2_subsingleton_of_card_isUnit A card_unit
example : Subsingleton (H3 A) := H3_subsingleton_of_card_isUnit A card_unit
example : z (s, s, s) = (1 : R) := z_sss
example : (z : C × C × C → A) ≠ 0 := z_nonzero
example : d₂₃ A lastSum = -((2 : ℕ) • (z : C × C × C → A)) := lastSum_d
example : d₂₃ A recovered = (z : C × C × C → A) := recovered_d

example : d₂₃ A unsigned (s, s, s) = (2 : R) := by
  have h := congrFun recovered_d (s, s, s)
  change (d₂₃ A).hom (-recovered) (s, s, s) = 2
  rw [map_neg]
  change -(d₂₃ A recovered (s, s, s)) = 2
  rw [h, z_sss]
  decide

example : d₂₃ A unsigned ≠ (z : C × C × C → A) := by
  intro h
  have he := congrFun h (s, s, s)
  have hu : d₂₃ A unsigned (s, s, s) = (2 : R) := by
    have hr := congrFun recovered_d (s, s, s)
    change (d₂₃ A).hom (-recovered) (s, s, s) = 2
    rw [map_neg]
    change -(d₂₃ A recovered (s, s, s)) = 2
    rw [hr, z_sss]
    decide
  rw [hu, z_sss] at he
  exact (by decide : (2 : R) ≠ 1) he

end FiniteGroupAveragingSignTests
