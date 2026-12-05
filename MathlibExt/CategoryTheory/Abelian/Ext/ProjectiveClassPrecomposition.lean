/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughProjectives
import Mathlib.Algebra.Group.Action.Basic
import Lean.Elab.Tactic.Omega

/-!
# Bijective precomposition with extension classes

Native exactness and vanishing for a projective middle object prove surjectivity of
extension-class precomposition in every degree and injectivity in positive degrees.
In degree zero, an ordinary morphism condition supplies the missing injectivity.
The native signed connecting homomorphism is obtained from this class precomposition
by the unit recorded in ExactSequences; the maps here use native Ext composition itself.

No enough-projectives hypothesis or prescribed Ext value is needed. In a self extension,
these maps are right multiplication by the homogeneous extension class in native End
ring order.
-/

noncomputable section

universe u v w

open CategoryTheory

namespace CategoryTheory.Abelian.Ext

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
variable {S : ShortComplex C} (hS : S.ShortExact) (Y : C) [Projective S.X₂]

/-- Precomposition with the actual extension class is surjective in every degree
when the native short exact complex has a projective middle object. -/
theorem extClass_precomp_surjective_of_projective_middle (n : ℕ) :
    Function.Surjective (hS.extClass.precomp Y (add_comm 1 n)) := by
  intro y
  obtain ⟨x, hx⟩ := contravariant_sequence_exact₃ hS Y y
    (eq_zero_of_projective _) (add_comm 1 n)
  exact ⟨x, hx⟩

/-- Extension-class precomposition is bijective in positive degrees when the
native middle object is projective. No degree-zero morphism condition is required. -/
theorem extClass_precomp_bijective_of_projective_middle_pos (n : ℕ) :
    Function.Bijective (hS.extClass.precomp Y (add_comm 1 (n + 1))) := by
  refine ⟨?_, extClass_precomp_surjective_of_projective_middle hS Y (n + 1)⟩
  intro x y hxy
  have hx : hS.extClass.comp (x - y) (add_comm 1 (n + 1)) = 0 := by
    change (hS.extClass.precomp Y (add_comm 1 (n + 1))) (x - y) = 0
    rw [map_sub, hxy, sub_self]
  obtain ⟨z, hz⟩ := contravariant_sequence_exact₁ hS Y (x - y)
    (add_comm 1 (n + 1)) hx
  rw [eq_zero_of_projective z] at hz
  have hdiff : x - y = 0 := by
    simpa only [comp_zero] using hz.symm
  exact sub_eq_zero.mp hdiff

/-- Extension-class precomposition is bijective in every degree when the middle
object is projective and all actual ordinary maps from that middle object to the
target kill the left arrow. The extra condition is used only in degree zero. -/
theorem extClass_precomp_bijective_of_projective_middle
    (hf : ∀ f : S.X₂ ⟶ Y, S.f ≫ f = 0) (n : ℕ) :
    Function.Bijective (hS.extClass.precomp Y (add_comm 1 n)) := by
  cases n with
  | succ n => exact extClass_precomp_bijective_of_projective_middle_pos hS Y n
  | zero =>
    refine ⟨?_, extClass_precomp_surjective_of_projective_middle hS Y 0⟩
    intro x y hxy
    have hx : hS.extClass.comp (x - y) (add_comm 1 0) = 0 := by
      change (hS.extClass.precomp Y (add_comm 1 0)) (x - y) = 0
      rw [map_sub, hxy, sub_self]
    obtain ⟨z, hz⟩ := contravariant_sequence_exact₁ hS Y (x - y) (add_comm 1 0) hx
    obtain ⟨f, rfl⟩ := addEquiv₀.symm.surjective z
    rw [addEquiv₀_symm_apply, mk₀_comp_mk₀, hf f, mk₀_zero] at hz
    exact sub_eq_zero.mp hz.symm

/-- The native signed connecting map is bijective in positive degrees when the
middle object is projective. Its sign is an actual integer-unit action. -/
theorem δ_bijective_of_projective_middle_pos (n : ℕ) :
    Function.Bijective (Ext.δ (Y := Y) hS (n + 1) (n + 2) rfl) := by
  let e : Equiv.Perm (Ext.{w} S.X₃ Y (n + 2)) :=
    MulAction.toPerm (Int.negOnePow (n + 2))
  change Function.Bijective
    (fun x => e ((hS.extClass.precomp Y (add_comm 1 (n + 1))) x))
  exact e.bijective.comp (extClass_precomp_bijective_of_projective_middle_pos hS Y n)

/-- The ordinary map-killing condition also makes the native signed connecting
map bijective in degree zero, for every actual target and Ext carrier universe. -/
theorem δ_bijective_of_projective_middle
    (hf : ∀ f : S.X₂ ⟶ Y, S.f ≫ f = 0) (n : ℕ) :
    Function.Bijective (Ext.δ (Y := Y) hS n (n + 1) rfl) := by
  let e : Equiv.Perm (Ext.{w} S.X₃ Y (n + 1)) :=
    MulAction.toPerm (Int.negOnePow (n + 1))
  change Function.Bijective
    (fun x => e ((hS.extClass.precomp Y (add_comm 1 n)) x))
  exact e.bijective.comp (extClass_precomp_bijective_of_projective_middle hS Y hf n)

end CategoryTheory.Abelian.Ext
