/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/
module

public import Mathlib.CategoryTheory.Bicategory.Functor.Pseudofunctor

/-!
# Hom-category compositor comparisons for a pseudofunctor

Mapping precomposition or postcomposition is naturally isomorphic to
composing with the mapped one-cell. The components are the original
pseudofunctor compositors, and arbitrary two-cell naturality is their
original naturality law.
-/

@[expose] public section

namespace CategoryTheory.Pseudofunctor

open Bicategory

universe w₁ w₂ v₁ v₂ u₁ u₂

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {C : Type u₂} [Bicategory.{w₂, v₂} C]
  (F : B ⥤ᵖ C) {a b c : B}

/-- The original compositor compares mapping precomposition with precomposition by the mapped cell. -/
def mapPrecompNatIso (f : a ⟶ b) (c : B) :
    Bicategory.precomp c f ⋙ F.toPrelaxFunctor.mapFunctor a c ≅
      F.toPrelaxFunctor.mapFunctor b c ⋙ Bicategory.precomp (F.obj c) (F.map f) :=
  NatIso.ofComponents (fun g => F.mapComp f g)
    (fun η => F.toOplax.mapComp_naturality_right f η)

/-- The original compositor compares mapping postcomposition with postcomposition by the mapped cell. -/
def mapPostcompNatIso (a : B) (g : b ⟶ c) :
    Bicategory.postcomp a g ⋙ F.toPrelaxFunctor.mapFunctor a c ≅
      F.toPrelaxFunctor.mapFunctor a b ⋙ Bicategory.postcomp (F.obj a) (F.map g) :=
  NatIso.ofComponents (fun f => F.mapComp f g)
    (fun η => F.toOplax.mapComp_naturality_left η g)

/-- The precomposition comparison retains the literal original compositor component. -/
@[simp]
theorem mapPrecompNatIso_hom_app (f : a ⟶ b) (g : b ⟶ c) :
    (F.mapPrecompNatIso f c).hom.app g = (F.mapComp f g).hom := rfl

/-- The postcomposition comparison retains the same original compositor at its component. -/
@[simp]
theorem mapPostcompNatIso_hom_app (f : a ⟶ b) (g : b ⟶ c) :
    (F.mapPostcompNatIso a g).hom.app f = (F.mapComp f g).hom := rfl

end CategoryTheory.Pseudofunctor
