/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Sites.ConnectedComponentsRegularReindexing
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Tactic.FinCases

/-! Reindex four factors onto three labels, moving the anchor in a noncommutative example. -/

open CategoryTheory Limits Opposite CategoryTheory.Sheaf.RegularIndexedProduct

noncomputable section

private abbrev G := Equiv.Perm (Fin 3)
private abbrev I := Fin 3
private abbrev K := Fin 4
private abbrev star := op (SingleObj.star G)
private abbrev Q := (familySheaf G I).obj
private abbrev T := (familySheaf G K).obj
private abbrev components := CategoryTheory.Sheaf.colimUnderlyingPresheaf.{0, 0, 0}
  (⊥ : GrothendieckTopology (SingleObj G))

private def a : G := Equiv.swap 0 1
private def b : G := Equiv.swap 1 2
private lemma a_inv : a⁻¹ = a := Equiv.symm_swap _ _
private lemma b_inv : b⁻¹ = b := Equiv.symm_swap _ _

private def labels (j : K) : I := if j = 0 then 1 else if j = 2 then 2 else 0

example : ¬ Function.Injective labels := by
  intro h
  exact (by decide : (1 : K) ≠ 3) (h (show labels 1 = labels 3 by rfl))

example : labels 0 ≠ (0 : I) := by decide

private def input (i : I) : G := if i = 0 then a else if i = 1 then b else 1
private def pulled (j : K) : G := if j = 0 then b else if j = 2 then 1 else a

private def sourceCoordinates : Normalized G (0 : I) :=
  ⟨fun i ↦ if i = 0 then 1 else if i = 1 then b * a else a, rfl⟩

private def expected : Normalized G (0 : K) :=
  ⟨fun j ↦ if j = 0 then 1 else if j = 2 then b else a * b, rfl⟩

private abbrev inputClass := colimit.ι Q star input
private abbrev viaSheaf := componentsEquiv G (0 : K)
  (components.map (reindex G labels) inputClass)
private abbrev viaCoordinates :=
  reindexNormalized G labels (0 : I) (0 : K) (componentsEquiv G (0 : I) inputClass)

-- Read the actual fan lift before passing to components.
private lemma lift_value : (reindex G labels).hom.app star input = pulled := by
  funext j
  fin_cases j <;> rfl

-- Read the native colimit map on the independently supplied input class.
private lemma colimit_map_value :
    components.map (reindex G labels) inputClass = colimit.ι T star pulled :=
  (ConcreteCategory.congr_hom (ι_colimMap (reindex G labels).hom star) input).trans
    (congrArg (fun x : K → G ↦ colimit.ι T star x) lift_value)

example : viaSheaf = expected := by
  refine (congrArg (componentsEquiv G (0 : K)) colimit_map_value).trans
    ((componentsEquiv_ι G (0 : K) pulled).trans ?_)
  apply Subtype.ext
  funext j
  fin_cases j
  · exact mul_inv_cancel b
  · change a * b⁻¹ = a * b
    rw [b_inv]
  · change (1 : G) * b⁻¹ = b
    rw [one_mul, b_inv]
  · change a * b⁻¹ = a * b
    rw [b_inv]

private lemma source_coordinates : componentsEquiv G (0 : I) inputClass = sourceCoordinates := by
  refine (componentsEquiv_ι G (0 : I) input).trans ?_
  apply Subtype.ext
  funext i
  fin_cases i
  · exact mul_inv_cancel a
  · change b * a⁻¹ = b * a
    rw [a_inv]
  · change (1 : G) * a⁻¹ = a
    rw [one_mul, a_inv]

-- Compute the other path using the source coordinates and the moved anchor `labels 0 = 1`.
example : viaCoordinates = expected := by
  refine (congrArg (reindexNormalized G labels (0 : I) (0 : K)) source_coordinates).trans ?_
  apply Subtype.ext
  funext j
  fin_cases j
  · exact mul_inv_cancel (b * a)
  · change (1 : G) * (b * a)⁻¹ = a * b
    rw [one_mul, mul_inv_rev, a_inv, b_inv]
  · change a * (b * a)⁻¹ = b
    rw [mul_inv_rev, ← mul_assoc, mul_inv_cancel, one_mul, b_inv]
  · change (1 : G) * (b * a)⁻¹ = a * b
    rw [one_mul, mul_inv_rev, a_inv, b_inv]

example : expected.val 1 ≠ b * a := by
  intro h
  have hv := congrArg (fun σ : G ↦ σ 0) h
  change (1 : Fin 3) = 2 at hv
  exact (by decide : (1 : Fin 3) ≠ 2) hv

example : viaSheaf = viaCoordinates := componentsEquiv_reindex G labels 0 0 inputClass
