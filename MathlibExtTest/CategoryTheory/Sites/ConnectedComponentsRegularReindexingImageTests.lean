/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Sites.ConnectedComponentsRegularReindexingImage
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Tactic.FinCases

/-! Missed and repeated labels among products of the regular `S₃` sheaf. -/

open CategoryTheory Limits Opposite CategoryTheory.Sheaf.RegularIndexedProduct

noncomputable section

private abbrev G := Equiv.Perm (Fin 3)
private abbrev I := Fin 3
private abbrev star := op (SingleObj.star G)
private abbrev components := CategoryTheory.Sheaf.colimUnderlyingPresheaf.{0, 0, 0}
  (⊥ : GrothendieckTopology (SingleObj G))

private def a : G := Equiv.swap 0 1
private def b : G := Equiv.swap 1 2

private lemma bb : b * b = 1 := by
  have hb : b⁻¹ = b := Equiv.symm_swap _ _
  exact hb ▸ mul_inv_cancel b

private lemma b_ne_one : b ≠ 1 := by
  intro h
  have hv := congrArg (fun g : G ↦ g 1) h
  change (2 : Fin 3) = 1 at hv
  exact (by decide : (2 : Fin 3) ≠ 1) hv

private lemma order_matters : a * b ≠ b * a := by
  intro h
  have hv := congrArg (fun g : G ↦ g 0) h
  change (1 : Fin 3) = 2 at hv
  exact (by decide : (1 : Fin 3) ≠ 2) hv

private abbrev generator {L : Type} (x : L → G) := colimit.ι (familySheaf G L).obj star x
private abbrev classMap {L : Type} (labels : L → I) := components.map (reindex G labels)

private lemma native_map {L : Type} (labels : L → I) (x : I → G) :
    classMap labels (generator x) = generator (x ∘ labels) :=
  ConcreteCategory.congr_hom (ι_colimMap (reindex G labels).hom star) x

private def input (tail : G) (i : I) : G := if i = 0 then a else if i = 1 then b else tail
private def dropLast (j : Fin 2) : I := if j = 0 then 1 else 0
private def repeatLabel (j : I) : I := if j = 0 then 1 else 0
private def small (j : Fin 2) : G := if j = 0 then 1 else a * b
private def bad (j : I) : G := if j = 0 then 1 else if j = 1 then a * b else b * a

-- The normalized family `(1, a * b)` has the native preimage represented by `(a, b, 1)`.
example : classMap dropLast (generator (input 1)) = generator small := by
  let f : star ⟶ star := (show SingleObj.star G ⟶ SingleObj.star G from b).op
  have h := ConcreteCategory.congr_hom (colimit.w (familySheaf G (Fin 2)).obj f)
    (input (1 : G) ∘ dropLast)
  change generator (fun j ↦ input (1 : G) (dropLast j) * b) = generator (input 1 ∘ dropLast) at h
  have hFamily : (fun j ↦ input (1 : G) (dropLast j) * b) = small := by
    funext j
    fin_cases j
    · exact bb
    · rfl
  exact (native_map dropLast (input 1)).trans (h.symm.trans (congrArg generator hFamily))

-- The missed label changes a relative coordinate without changing the native image.
example : generator (input 1) ≠ generator (input b) ∧
    classMap dropLast (generator (input 1)) = classMap dropLast (generator (input b)) := by
  constructor
  · intro h
    have hn : normalize G (0 : I) (input 1) = normalize G (0 : I) (input b) :=
      (componentsEquiv_ι G (0 : I) (input 1)).symm.trans
        ((congrArg (componentsEquiv G (0 : I)) h).trans (componentsEquiv_ι G (0 : I) (input b)))
    have hv := congrArg (fun r : Normalized G (0 : I) ↦ r.val 2) hn
    change (1 : G) * a⁻¹ = b * a⁻¹ at hv
    exact b_ne_one (mul_right_cancel hv).symm
  · have hFamily : input 1 ∘ dropLast = input b ∘ dropLast := by
      funext j
      fin_cases j <;> rfl
    exact (native_map dropLast (input 1)).trans
      ((congrArg generator hFamily).trans (native_map dropLast (input b)).symm)

-- The repeated label forces equal relative coordinates at positions `1` and `2`.
example : ¬ ∃ c, classMap repeatLabel c = generator bad := by
  rintro ⟨c, hc⟩
  obtain ⟨X, x, rfl⟩ := Types.jointly_surjective' (F := (familySheaf G I).obj) c
  have hX : X = star := Subsingleton.elim _ _
  subst X
  change I → G at x
  have hgen := (native_map repeatLabel x).symm.trans hc
  have hn : normalize G (0 : I) (x ∘ repeatLabel) = normalize G (0 : I) bad :=
    (componentsEquiv_ι G (0 : I) (x ∘ repeatLabel)).symm.trans
      ((congrArg (componentsEquiv G (0 : I)) hgen).trans (componentsEquiv_ι G (0 : I) bad))
  have h12 : (normalize G (0 : I) bad).val 1 = (normalize G (0 : I) bad).val 2 := by
    rw [← hn]
    rfl
  change (a * b) * (1 : G)⁻¹ = (b * a) * (1 : G)⁻¹ at h12
  exact order_matters (mul_right_cancel h12)

example : Function.Surjective (classMap dropLast) := by
  apply (surjective_components_reindex_iff G dropLast).2
  intro j k h
  fin_cases j <;> fin_cases k <;> first | rfl | contradiction

example : ¬ Function.Injective (classMap dropLast) := by
  intro h
  obtain ⟨j, hj⟩ := (injective_components_reindex_iff G dropLast).1 h 2
  fin_cases j <;> contradiction

example : ¬ Function.Surjective (classMap repeatLabel) := by
  intro h
  have hi := (surjective_components_reindex_iff G repeatLabel).1 h
  exact (by decide : (1 : I) ≠ 2) (hi (show repeatLabel 1 = repeatLabel 2 by rfl))

example : Function.Surjective (classMap (fun j : PEmpty ↦ PEmpty.elim j)) :=
  (surjective_components_reindex_iff G _).2 (fun {_} j ↦ PEmpty.elim j)
