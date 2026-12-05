/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases

/-!
# Actual endomorphisms of a two-element module

For any given native module structure on ZMod 2, every linear endomorphism is zero or
the identity. Evaluation on the actual element 1 therefore identifies the native
endomorphism ring with ZMod 2. The inverse is constructed from the two actual maps;
no endomorphism-ring identification is an assumption and no module structure is added.
-/

noncomputable section

universe u

open CategoryTheory

namespace ModuleCat

variable (R : Type u) [Ring R] [Module R (ZMod 2)]

/-- Evaluation on the actual element 1 identifies the native endomorphism ring of
an R-module with carrier ZMod 2 with ZMod 2. Both inverse endomorphisms are constructed. -/
noncomputable def zmodTwoEndRingEquiv : End (ModuleCat.of R (ZMod 2)) ≃+* ZMod 2 where
  toFun f := f.asHom 1
  invFun c := if c = 0 then 0 else 1
  left_inv f := by
    by_cases hf : f.asHom 1 = 0
    · simp only [if_pos hf]
      apply End.homEquiv.injective
      ext x
      have hx : x = 0 ∨ x = 1 := by fin_cases x <;> simp
      rcases hx with rfl | rfl <;> simp [hf]
    · have hf₁ : f.asHom 1 = 1 := by
        have h : f.asHom 1 = 0 ∨ f.asHom 1 = 1 := by
          fin_cases (f.asHom 1) <;> simp
        exact h.resolve_left hf
      simp only [if_neg hf]
      apply End.homEquiv.injective
      ext x
      have hx : x = 0 ∨ x = 1 := by fin_cases x <;> simp
      rcases hx with rfl | rfl <;> simp [hf₁]
  right_inv c := by
    by_cases hc : c = 0
    · simp [hc]
    · have hc₁ : c = 1 := by
        have h : c = 0 ∨ c = 1 := by fin_cases c <;> simp
        exact h.resolve_left hc
      subst c
      simp
  map_mul' f g := by
    change f.asHom (g.asHom 1) = f.asHom 1 * g.asHom 1
    have hg : g.asHom 1 = 0 ∨ g.asHom 1 = 1 := by
      fin_cases (g.asHom 1) <;> simp
    rcases hg with hg | hg <;> rw [hg] <;> simp
  map_add' f g := by
    exact congrArg (fun h : ModuleCat.of R (ZMod 2) ⟶ ModuleCat.of R (ZMod 2) => h 1)
      (End.addEquiv.map_add f g)

/-- The coefficient of an actual endomorphism is its value on 1. -/
@[simp]
theorem zmodTwoEndRingEquiv_apply (f : End (ModuleCat.of R (ZMod 2))) :
    zmodTwoEndRingEquiv R f = f.asHom 1 := rfl

/-- Every actual endomorphism of the two-element module is one of the constructed
zero or identity maps. -/
theorem zmodTwoEnd_eq_zero_or_one (f : End (ModuleCat.of R (ZMod 2))) : f = 0 ∨ f = 1 := by
  have h : zmodTwoEndRingEquiv R f = 0 ∨ zmodTwoEndRingEquiv R f = 1 := by
    fin_cases (zmodTwoEndRingEquiv R f) <;> simp
  rcases h with h | h
  · left
    apply (zmodTwoEndRingEquiv R).injective
    simpa only [map_zero] using h
  · right
    apply (zmodTwoEndRingEquiv R).injective
    simpa only [map_one] using h

end ModuleCat
