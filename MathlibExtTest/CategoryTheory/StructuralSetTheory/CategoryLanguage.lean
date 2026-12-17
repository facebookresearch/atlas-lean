/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.CategoryTheory.StructuralSetTheory.CategoryLanguage
import Batteries.Tactic.Lint

/-! Typed identity and composition equations under arbitrary context assignments. -/

open CategoryTheory CategoryTheory.StructuralSetTheory.CategoryLanguage

universe v u

variable {C : Type u} [Category.{v} C] {Γ : Context} (a : Assignment Γ C)

-- Only parallel arrow terms can be compared; the identity laws hold in every category.
example {X Y : Fin Γ.objectCount} (f : ArrowTerm Γ X Y) :
    (Formula.equal (.comp (.id X) f) f).Realize a := by
  simp [Formula.Realize, ArrowTerm.realize]

example {X Y : Fin Γ.objectCount} (f : ArrowTerm Γ X Y) :
    (Formula.equal (.comp f (.id Y)) f).Realize a := by
  simp [Formula.Realize, ArrowTerm.realize]

example {W X Y Z : Fin Γ.objectCount} (f : ArrowTerm Γ W X)
    (g : ArrowTerm Γ X Y) (h : ArrowTerm Γ Y Z) :
    (Formula.equal (.comp (.comp f g) h) (.comp f (.comp g h))).Realize a := by
  simp [Formula.Realize, ArrowTerm.realize, Category.assoc]

-- A bound object has its own identity, even though no object equality atom exists.
example : (Formula.allObj (Γ := Γ) (.equal (.id 0) (.id 0))).Realize a := by
  intro X
  rfl

-- Bound arrows remain typed by the existing endpoint variables.
example (X Y : Fin Γ.objectCount) :
    (Formula.allArrow X Y (.equal (.var 0) (.var 0))).Realize a := by
  intro f
  rfl

-- Every derived propositional connective has its standard classical semantics.
example (φ ψ : Formula Γ) :
    (φ.and ψ).Realize a ↔ φ.Realize a ∧ ψ.Realize a := by simp

example (φ ψ : Formula Γ) :
    (φ.or ψ).Realize a ↔ φ.Realize a ∨ ψ.Realize a := by simp

-- The identity witnesses an existentially bound endomorphism.
example (X : Fin Γ.objectCount) :
    (Formula.exArrow X X
      (.equal (.var 0) (.id ((Γ.withArrow X X).source 0)))).Realize a := by
  rw [Formula.realize_exArrow]
  exact ⟨𝟙 _, rfl⟩

-- With an inhabited category, a fresh object identity witnesses the object existential.
example [Nonempty C] :
    (Formula.exObj (Γ := Γ) (.equal (.id 0) (.id 0))).Realize a := by
  rw [Formula.realize_exObj]
  exact ⟨Classical.choice inferInstance, rfl⟩

#lint only unusedArguments in MathlibExt.CategoryTheory.StructuralSetTheory.CategoryLanguage
