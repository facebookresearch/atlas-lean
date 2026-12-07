/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Sites.ConnectedComponentsCosetProduct
import Mathlib.Data.Fintype.Perm

/-! Components of two proper coset sheaves on the permutation group of three letters. -/

open CategoryTheory Limits Opposite CategoryTheory.Sheaf.CosetProduct

noncomputable section

namespace ConnectedComponentsCosetProductTest

private abbrev G := Equiv.Perm (Fin 3)
private abbrev a : G := Equiv.swap 0 1
private abbrev b : G := Equiv.swap 1 2
private abbrev c : G := Equiv.swap 0 2

private def twoSubgroup (t : G) (ht : t * t = 1) : Subgroup G where
  carrier := {g | g = 1 ∨ g = t}
  one_mem' := Or.inl rfl
  mul_mem' := by
    intro g h hg hh
    change g = 1 ∨ g = t at hg
    change h = 1 ∨ h = t at hh
    change g * h = 1 ∨ g * h = t
    rcases hg with rfl | rfl <;> rcases hh with rfl | rfl <;> simp [ht]
  inv_mem' := by
    intro g hg
    change g = 1 ∨ g = t at hg
    change g⁻¹ = 1 ∨ g⁻¹ = t
    rcases hg with hg | hg
    · simp [hg]
    · rw [hg]
      right
      calc
        t⁻¹ = t⁻¹ * (t * t) := by rw [ht, mul_one]
        _ = t := inv_mul_cancel_left _ _

private abbrev H := twoSubgroup a (by decide)
private abbrev K := twoSubgroup b (by decide)

example : a * b ≠ b * a := by decide
example : a ∈ H ∧ a ≠ 1 ∧ b ∉ H ∧ b ∈ K ∧ b ≠ 1 ∧ a ∉ K := by
  change (a = 1 ∨ a = a) ∧ a ≠ 1 ∧ ¬(b = 1 ∨ b = a) ∧
    (b = 1 ∨ b = b) ∧ b ≠ 1 ∧ ¬(a = 1 ∨ a = b)
  decide

private abbrev star := op (SingleObj.star G)
private abbrev F := (cosetPair H K).obj
private abbrev qH (g : G) := _root_.Quotient.mk (QuotientGroup.rightRel H) g
private abbrev qK (g : G) := _root_.Quotient.mk (QuotientGroup.rightRel K) g
private abbrev Q := _root_.Quotient (QuotientGroup.rightRel H) ×
  _root_.Quotient (QuotientGroup.rightRel K)
private abbrev orbit (g h : G) := colimit.ι F star (qH g, qK h)

private theorem classes_ne : DoubleCoset.mk H K (1 : G) ≠ DoubleCoset.mk H K c := by
  intro h
  obtain ⟨x, hx, y, hy, he⟩ := DoubleCoset.eq.mp h
  change x = 1 ∨ x = a at hx
  change y = 1 ∨ y = b at hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · exact (by decide : c ≠ (1 : G) * 1 * 1) he
  · exact (by decide : c ≠ (1 : G) * 1 * b) he
  · exact (by decide : c ≠ a * 1 * 1) he
  · exact (by decide : c ≠ a * 1 * b) he

private theorem native_translate (g h k : G) : orbit (g * k) (h * k) = orbit g h := by
  let f : star ⟶ star := (show SingleObj.star G ⟶ SingleObj.star G from k).op
  have hv := ConcreteCategory.congr_hom (colimit.w F f) ((qH g, qK h) : Q)
  exact hv

private theorem diag_native : orbit a a = orbit 1 1 := by
  simpa only [one_mul] using native_translate 1 1 a

private theorem off_native : orbit (c * a) a = orbit c 1 := by
  simpa only [one_mul] using native_translate c 1 a

-- Compute both cocone values independently of the equivalence, on the given representatives.
private theorem diag_value :
    colimit.desc F (doubleCosetCocone H K) (orbit a a) = DoubleCoset.mk H K (1 : G) := by
  have h := ConcreteCategory.congr_hom (colimit.ι_desc (doubleCosetCocone H K) star)
    ((qH a, qK a) : Q)
  exact h.trans (by change DoubleCoset.mk H K (a * a⁻¹) = _; rw [mul_inv_cancel])

private theorem off_value :
    colimit.desc F (doubleCosetCocone H K) (orbit (c * a) a) = DoubleCoset.mk H K c := by
  have h := ConcreteCategory.congr_hom (colimit.ι_desc (doubleCosetCocone H K) star)
    ((qH (c * a), qK a) : Q)
  exact h.trans (by change DoubleCoset.mk H K ((c * a) * a⁻¹) = _; rw [mul_inv_cancel_right])

example : orbit a a ≠ orbit (c * a) a := by
  intro h
  exact classes_ne (diag_value.symm.trans
    ((congrArg (colimit.desc F (doubleCosetCocone H K)) h).trans off_value))

example : (componentsEquiv H K).symm (DoubleCoset.mk H K (1 : G)) = orbit a a ∧
    (componentsEquiv H K).symm (DoubleCoset.mk H K c) = orbit (c * a) a := by
  change orbit 1 1 = orbit a a ∧ orbit c 1 = orbit (c * a) a
  exact ⟨diag_native.symm, off_native.symm⟩

example : (componentsEquiv H K).symm (DoubleCoset.mk H K c) = orbit c 1 :=
  componentsEquiv_symm_mk H K c

example : componentsEquiv H K (orbit (c * a) a) = DoubleCoset.mk H K c := by
  rw [componentsEquiv_ι, mul_inv_cancel_right]

example : IsLimit (BinaryFan.mk (fst H K) (snd H K)) := cosetPairIsProduct H K

end ConnectedComponentsCosetProductTest
