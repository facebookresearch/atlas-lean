/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.ModelTheory.AlgebraCongruenceQuotient

open FirstOrder FirstOrder.Language

private inductive FlipSymbol : ℕ → Type where
  | flip : FlipSymbol 1

private def flipLanguage : Language := ⟨FlipSymbol, fun _ => Empty⟩

local instance : flipLanguage.Structure Bool where
  funMap f x := by
    cases f
    exact !(x 0)
  RelMap r _ := Empty.elim r

local instance : flipLanguage.Structure (Bool × Bool) where
  funMap f x := by
    cases f
    exact (!(x 0).1, !(x 0).2)
  RelMap r _ := Empty.elim r

private theorem flipSymbolsFinite : Finite (Σ n, flipLanguage.Functions n) := by
  apply Finite.of_injective (fun _ : Σ n, flipLanguage.Functions n => ())
  rintro ⟨_, a⟩ ⟨_, b⟩ _
  cases a
  cases b
  rfl

local instance : flipLanguage.IsFiniteTypeAlgebra (Bool × Bool) where
  isAlgebraic _ := inferInstanceAs (IsEmpty Empty)
  finite_functions := flipSymbolsFinite
  nonempty := inferInstance

private def first : flipLanguage.Hom (Bool × Bool) Bool where
  toFun := Prod.fst
  map_fun' f _ := by
    cases f
    rfl
  map_rel' f := Empty.elim f

private theorem sameFirst : IsAlgebraCongruence flipLanguage (Bool × Bool)
    (fun a b => a.1 = b.1) := first.isAlgebraCongruence_ker

-- Distinct inputs in a single fiber become equal, but different first bits do not.
example : sameFirst.quotientProjection (false, false) =
    sameFirst.quotientProjection (false, true) :=
  (sameFirst.quotientProjection_eq_iff _ _).mpr rfl

example : sameFirst.quotientProjection (false, false) ≠
    sameFirst.quotientProjection (true, false) := by
  intro h
  exact Bool.noConfusion ((sameFirst.quotientProjection_eq_iff _ _).mp h)

-- The flip operation on a class is the class of the flipped pair.
example : @Structure.funMap flipLanguage sameFirst.QuotientType sameFirst.quotientStructure
    1 FlipSymbol.flip (fun _ => sameFirst.quotientProjection (false, true)) =
      sameFirst.quotientProjection (true, false) :=
  sameFirst.quotient_funMap_mk FlipSymbol.flip (fun _ => (false, true))

-- The factor of the first projection reads the first bit from any representative.
example (b c : Bool) :
    sameFirst.quotientLift first (fun _ _ h => h) (sameFirst.quotientProjection (b, c)) = b :=
  sameFirst.quotientLift_projection first (fun _ _ h => h) (b, c)
