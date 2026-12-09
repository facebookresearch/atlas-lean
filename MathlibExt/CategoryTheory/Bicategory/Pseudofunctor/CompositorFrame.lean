/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Author: @toskua -/
module

public import Mathlib.CategoryTheory.Bicategory.Functor.Pseudofunctor
public import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-! Complete isomorphism comparisons for three mapped factors. -/

@[expose] public section

namespace CategoryTheory.Pseudofunctor

open Category Bicategory

universe w₁ w₂ v₁ v₂ u₁ u₂

variable {B : Type u₁} [Bicategory.{w₁, v₁} B]
variable {C : Type u₂} [Bicategory.{w₂, v₂} C]
variable (F : B ⥤ᵖ C) {a b c d : B}

/-- Reassociating three factors before mapping preserves the entire supplied isomorphism. -/
theorem tripleInverseMap_frame (p : a ⟶ b) (q : b ⟶ c) (r : c ⟶ d)
    {s : a ⟶ d} (E : s ≅ (p ≫ q) ≫ r) :
    whiskerRightIso (F.mapComp p q).symm (F.map r) ≪≫
        (F.mapComp (p ≫ q) r).symm ≪≫ F.map₂Iso E.symm =
      (α_ (F.map p) (F.map q) (F.map r)) ≪≫
        whiskerLeftIso (F.map p) (F.mapComp q r).symm ≪≫
        (F.mapComp p (q ≫ r)).symm ≪≫
        F.map₂Iso ((α_ p q r).symm ≪≫ E.symm) := by
  apply Iso.ext
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    PrelaxFunctor.mapFunctor, Functor.mapIso_hom,
    PrelaxFunctor.map₂_comp, F.mapComp_assoc_left_inv_assoc]

end CategoryTheory.Pseudofunctor

#print axioms CategoryTheory.Pseudofunctor.tripleInverseMap_frame
