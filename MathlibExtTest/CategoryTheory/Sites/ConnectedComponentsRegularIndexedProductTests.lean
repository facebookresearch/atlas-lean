/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Sites.ConnectedComponentsRegularIndexedProduct
import Mathlib.GroupTheory.Perm.Basic

/-! Relative coordinates for three copies of the regular permutation sheaf. -/

open CategoryTheory Limits Opposite CategoryTheory.Sheaf.RegularIndexedProduct

noncomputable section

private abbrev G := Equiv.Perm (Fin 3)
private abbrev I := Fin 3
private abbrev star := op (SingleObj.star G)
private abbrev Q := (familySheaf G I).obj

private def a : G := Equiv.swap 0 1
private def b : G := Equiv.swap 1 2

private def input (i : I) : G := if i = 0 then a else if i = 1 then b else 1

-- These independently specified sections are obtained by translating on the right by `b`.
private def translated (i : I) : G := if i = 0 then a * b else if i = 1 then 1 else b

private lemma a_inv : a⁻¹ = a := Equiv.symm_swap _ _

private lemma bb : b * b = 1 := by
  have hb : b⁻¹ = b := Equiv.symm_swap _ _
  exact hb ▸ mul_inv_cancel b

private lemma order_matters : b * a ≠ a * b := by
  intro h
  have h₀ := congrArg (fun σ : G ↦ σ 0) h
  change (2 : Fin 3) = 1 at h₀
  exact (by decide : (2 : Fin 3) ≠ 1) h₀

private lemma translate_class : colimit.ι Q star translated = colimit.ι Q star input := by
  let f : star ⟶ star := (show SingleObj.star G ⟶ SingleObj.star G from b).op
  have h := ConcreteCategory.congr_hom (colimit.w Q f) input
  change colimit.ι Q star (fun i ↦ input i * b) = colimit.ι Q star input at h
  have he : (fun i ↦ input i * b) = translated := by
    funext i
    by_cases h₀ : i = 0
    · simp [input, translated, h₀]
    · by_cases h₁ : i = 1 <;> simp [input, translated, h₀, h₁, bb]
  exact (congrArg (fun x : I → G ↦ colimit.ι Q star x) he.symm).trans h

private abbrev relative (x : I → G) := componentsEquiv G (0 : I) (colimit.ι Q star x)

example : (relative input).val 0 = 1 ∧ (relative input).val 1 = b * a ∧
    (relative input).val 2 = a := by
  have h := componentsEquiv_ι G (0 : I) input
  refine ⟨(relative input).property, ?_, ?_⟩
  · exact (congrArg (fun x : Normalized G (0 : I) ↦ x.val 1) h).trans
      (show input 1 * (input 0)⁻¹ = b * a by simp [input, a_inv])
  · exact (congrArg (fun x : Normalized G (0 : I) ↦ x.val 2) h).trans
      (show input 2 * (input 0)⁻¹ = a by simp [input, a_inv])

example : (relative input).val 1 ≠ a * b := by
  have h := congrArg (fun x : Normalized G (0 : I) ↦ x.val 1)
    (componentsEquiv_ι G (0 : I) input)
  change (relative input).val 1 = input 1 * (input 0)⁻¹ at h
  rw [h]
  simpa [input, a_inv] using order_matters

example : relative translated = relative input :=
  congrArg (componentsEquiv G (0 : I)) translate_class

private def normalized : Normalized G (0 : I) :=
  ⟨fun i ↦ if i = 0 then 1 else if i = 1 then b * a else a, rfl⟩

example : (componentsEquiv G (0 : I)).symm normalized = colimit.ι Q star normalized.val := rfl

-- The same sections lie in a genuine limiting fan, with all three native projections.
private abbrev fan : Fan (fun _ : I ↦ CategoryTheory.Sheaf.RegularSquare.regular G) :=
  Fan.mk (familySheaf G I) (projection G)

example : IsLimit fan := familyIsProduct G

example : (fan.proj 0).hom.app star input = a ∧
    (fan.proj 1).hom.app star input = b ∧ (fan.proj 2).hom.app star input = (1 : G) :=
  ⟨rfl, rfl, rfl⟩

private abbrev regular := CategoryTheory.Sheaf.RegularSquare.regular G

private def legs (i : I) : regular ⟶ regular :=
  ⟨yoneda.map (SingleObj.toEnd G (input i)).asHom⟩

-- The native fan lift assembles the independently given translations of the identity section.
example : ((Fan.IsLimit.lift (familyIsProduct G) legs).hom.app star) (1 : G) = input := by
  funext i
  change input i * (1 : G) = input i
  exact mul_one _

-- Read each relative coordinate directly on the translated generator `(a * b, 1, b)`.
example : (relative translated).val 0 = 1 ∧ (relative translated).val 1 = b * a ∧
    (relative translated).val 2 = a := by
  have h := componentsEquiv_ι G (0 : I) translated
  have b_inv : b⁻¹ = b := Equiv.symm_swap _ _
  refine ⟨?_, ?_, ?_⟩
  · refine (congrArg (fun x : Normalized G (0 : I) ↦ x.val 0) h).trans ?_
    change (a * b) * (a * b)⁻¹ = 1
    exact mul_inv_cancel _
  · refine (congrArg (fun x : Normalized G (0 : I) ↦ x.val 1) h).trans ?_
    change (1 : G) * (a * b)⁻¹ = b * a
    rw [one_mul, mul_inv_rev, b_inv, a_inv]
  · refine (congrArg (fun x : Normalized G (0 : I) ↦ x.val 2) h).trans ?_
    change b * (a * b)⁻¹ = a
    rw [mul_inv_rev, b_inv, a_inv, ← mul_assoc, bb, one_mul]
