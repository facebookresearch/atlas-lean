/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.ModelTheory.GeneratedAlgebraCongruence

open FirstOrder FirstOrder.Language

local instance : Language.empty.Structure (Fin 4) := Language.emptyStructure
local instance : Language.empty.Structure Bool := Language.emptyStructure

local instance : Language.empty.IsFiniteTypeAlgebra (Fin 4) where
  isAlgebraic := inferInstance
  finite_functions := inferInstance
  nonempty := inferInstance

private def seed (x y : Fin 4) : Prop := (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 2)

private def splitLast : Language.empty.Hom (Fin 4) Bool where
  toFun x := decide (x.val = 3)
  map_fun' f _ := Empty.elim f
  map_rel' r := Empty.elim r

-- Two different generators combine by transitivity.
example : generatedAlgebraCongruence Language.empty seed 0 2 := by
  have h := isAlgebraCongruence_generated Language.empty seed
  exact (@Equivalence.of_isEquiv _ _ h.isEquiv).trans
    (generatedAlgebraCongruence_of Language.empty seed (x := 0) (y := 1) (Or.inl ⟨rfl, rfl⟩))
    (generatedAlgebraCongruence_of Language.empty seed (x := 1) (y := 2) (Or.inr ⟨rfl, rfl⟩))

-- The kernel of a homomorphism agreeing on both generators still separates 0 from 3.
example : ¬ generatedAlgebraCongruence Language.empty seed 0 3 := by
  have hseed : ∀ x y, seed x y → splitLast x = splitLast y := by
    rintro _ _ (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> rfl
  intro h03
  have h := (generatedAlgebraCongruence_hom_iff Language.empty seed splitLast).mpr hseed 0 3 h03
  exact (by decide : splitLast (0 : Fin 4) ≠ splitLast 3) h
