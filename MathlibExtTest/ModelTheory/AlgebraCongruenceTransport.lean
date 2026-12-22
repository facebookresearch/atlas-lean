/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.ModelTheory.AlgebraCongruenceTransport

open FirstOrder FirstOrder.Language

private inductive NegSymbol : ℕ → Type where
  | negate : NegSymbol 1

private def negLanguage : Language := ⟨NegSymbol, fun _ => Empty⟩

local instance : negLanguage.Structure Bool where
  funMap f x := by
    cases f
    exact Bool.not (x 0)
  RelMap r _ := Empty.elim r

local instance : negLanguage.Structure (Bool × Bool) where
  funMap f x := by
    cases f
    exact (Bool.not (x 0).1, Bool.not (x 0).2)
  RelMap r _ := Empty.elim r

private theorem negSymbolsFinite : Finite (Σ n, negLanguage.Functions n) := by
  apply Finite.of_injective (fun _ : Σ n, negLanguage.Functions n => ())
  rintro ⟨_, a⟩ ⟨_, b⟩ _
  cases a
  cases b
  rfl

local instance : negLanguage.IsFiniteTypeAlgebra Bool where
  isAlgebraic _ := inferInstanceAs (IsEmpty Empty)
  finite_functions := negSymbolsFinite
  nonempty := inferInstance

local instance : negLanguage.IsFiniteTypeAlgebra (Bool × Bool) where
  isAlgebraic _ := inferInstanceAs (IsEmpty Empty)
  finite_functions := negSymbolsFinite
  nonempty := inferInstance

private def projectFirst : negLanguage.Hom (Bool × Bool) Bool where
  toFun := Prod.fst
  map_fun' f _ := by
    cases f
    rfl
  map_rel' r := Empty.elim r

private theorem projectFirst_surjective : Function.Surjective projectFirst :=
  fun b => ⟨(b, false), rfl⟩

private theorem equalityCongruence : IsAlgebraCongruence negLanguage Bool Eq := by
  refine ⟨IsEquiv.of_equivalence ⟨fun _ => rfl, Eq.symm, Eq.trans⟩, ?_⟩
  intro n f x y hxy
  rw [funext hxy]

-- Pulling back equality and descending it again works with a genuine unary operation.
example : IsAlgebraCongruence negLanguage Bool
    (projectFirst.congruenceImage (fun a a' => projectFirst a = projectFirst a')) :=
  projectFirst.isAlgebraCongruence_congruenceImage projectFirst_surjective
    (projectFirst.isAlgebraCongruence_comap equalityCongruence) (fun ⦃_ _⦄ h => h)

-- The image distinguishes the two output classes despite non-singleton fibers.
example : ¬ projectFirst.congruenceImage (fun a a' => projectFirst a = projectFirst a')
    false true := by
  intro h
  exact Bool.noConfusion ((projectFirst.congruenceImage_comap_iff
    projectFirst_surjective Eq false true).mp h)

-- Pulling back the descended relation recovers the identification within the first fiber.
example : projectFirst.congruenceImage (fun a a' => projectFirst a = projectFirst a')
    (projectFirst (false, false)) (projectFirst (false, true)) :=
  (projectFirst.congruenceImage_apply_iff projectFirst.isAlgebraCongruence_ker
    (fun ⦃_ _⦄ h => h) (false, false) (false, true)).mpr rfl
