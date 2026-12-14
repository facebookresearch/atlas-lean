/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.ModelTheory.AlgebraCongruenceProduct

open FirstOrder FirstOrder.Language

private inductive MarkSymbol : ℕ → Type where
  | mark : MarkSymbol 0

private def markLanguage : Language := ⟨MarkSymbol, fun _ => Empty⟩

local instance : markLanguage.Structure Bool where
  funMap f _ := by cases f; exact true
  RelMap r _ := Empty.elim r

local instance : markLanguage.Structure (Option Unit) where
  funMap f _ := by cases f; exact none
  RelMap r _ := Empty.elim r

private theorem markSymbolsFinite : Finite (Σ n, markLanguage.Functions n) := by
  apply Finite.of_injective (fun _ : Σ n, markLanguage.Functions n => ())
  rintro ⟨_, a⟩ ⟨_, b⟩ _
  cases a
  cases b
  rfl

local instance {A : Type} [markLanguage.Structure A] [Nonempty A] :
    markLanguage.IsFiniteTypeAlgebra A where
  isAlgebraic _ := inferInstanceAs (IsEmpty Empty)
  finite_functions := markSymbolsFinite
  nonempty := inferInstance

local instance : markLanguage.Structure (Bool × Option Unit) :=
  Structure.componentwiseProduct markLanguage Bool (Option Unit)

-- The nullary operation in the product pairs the constant from each factor.
example : Structure.funMap (L := markLanguage) MarkSymbol.mark
    (Fin.elim0 : Fin 0 → Bool × Option Unit) = (true, none) := rfl

-- Equality in the first coordinate and the indiscrete relation in the second are compatible.
example : IsAlgebraCongruence markLanguage (Bool × Option Unit) (fun p q => p.1 = q.1 ∧ True) := by
  apply (isAlgebraCongruence_componentwiseProduct_iff (L := markLanguage)
    (A := Bool) (B := Option Unit) Eq (fun _ _ => True)).mpr
  constructor
  · refine ⟨IsEquiv.of_equivalence ⟨fun _ => rfl, Eq.symm, Eq.trans⟩, ?_⟩
    intro n f x y hxy
    rw [funext hxy]
  · exact ⟨IsEquiv.of_equivalence ⟨fun _ => trivial, fun _ => trivial, fun _ _ => trivial⟩,
      fun _ _ _ _ => trivial⟩

-- A false relation on a nonempty factor cannot become a congruence in the product.
example : ¬ IsAlgebraCongruence markLanguage (Bool × Option Unit)
    (fun p q => p.1 = q.1 ∧ False) := by
  intro h
  have hs := ((isAlgebraCongruence_componentwiseProduct_iff (L := markLanguage)
    (A := Bool) (B := Option Unit) Eq (fun _ _ => False)).mp h).2
  exact (@Equivalence.of_isEquiv (Option Unit) (fun _ _ => False) hs.isEquiv).refl none
