/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Monad.Coresolution
public import Mathlib.CategoryTheory.Monad.Adjunction
public import Mathlib.CategoryTheory.Preadditive.Injective.Basic

/-!
# Injective terms in the actual adjunction monad coresolution

Let F : C ⥤ D be left adjoint to R. The degree-n term of the induced monad coresolution of M
is the actual R(F(T^n(M))) object, through the published opposite-power coordinate. If F
preserves monomorphisms and F(T^n(M)) is injective, native adjunction transport makes this
raw term injective. No injectivity of M or resolution quasi-isomorphism is assumed.
-/

@[expose] public section
noncomputable section

open CategoryTheory

universe uC vC uD vD

namespace CategoryTheory.Monad

variable {C : Type uC} [Category.{vC} C] {D : Type uD} [Category.{vD} D]
  {F : C ⥤ D} {R : D ⥤ C}

/-- The actual raw coresolution term is the right adjoint applied to its coefficient object. -/
def adjunctionCoresolutionTermIso (adj : F ⊣ R) (M : C) (n : ℕ) :
    (coresolutionAugmented adj.toMonad M).right.obj (SimplexCategory.mk n) ≅
      R.obj (F.obj ((monadPow adj.toMonad n).obj M)) :=
  coresolutionObjIso adj.toMonad M n ≪≫ eqToIso (monadPow_succ_obj_eq adj.toMonad n M)

/-- Injectivity of the coefficient object earns raw degree injectivity by the native
right-adjoint transport, with no target injectivity input. -/
theorem adjunctionCoresolutionTerm_injective (adj : F ⊣ R) [F.PreservesMonomorphisms]
    (M : C) (n : ℕ) (hD : Injective (F.obj ((monadPow adj.toMonad n).obj M))) :
    Injective ((coresolutionAugmented adj.toMonad M).right.obj (SimplexCategory.mk n)) :=
  Injective.of_iso (adjunctionCoresolutionTermIso adj M n).symm
    (adj.map_injective _ hD)

/-- A family of actual coefficient injectivities supplies all raw injectivity required by
normalization of the given monad coresolution. -/
theorem adjunctionCoresolution_raw_injective (adj : F ⊣ R) [F.PreservesMonomorphisms]
    (M : C) (hD : ∀ n : ℕ, Injective (F.obj ((monadPow adj.toMonad n).obj M))) :
    ∀ n : ℕ, Injective ((coresolutionAugmented adj.toMonad M).right.obj (SimplexCategory.mk n)) :=
  fun n => adjunctionCoresolutionTerm_injective adj M n (hD n)

end CategoryTheory.Monad

end
