/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Topology.Category.CGWH.LocalizedProductCoherence

/-!
Check arbitrary native CGWH maps, the original product projections, and the localization charts.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

universe u v

open CategoryTheory Limits MorphismProperty MonoidalCategory BraidedCategory
open scoped CategoryTheory.Prod CGWH

namespace CGWHLocalizedProductTest

/-- Preservation is tested on arbitrary spaces, not only on images of geometric realization. -/
theorem weak_product {A A' B B' : CGWH.{u, v}} (f : A ⟶ A') (g : B ⟶ B')
    (hf : CGWH.weakHomotopyEquivalences f) (hg : CGWH.weakHomotopyEquivalences g) :
    CGWH.weakHomotopyEquivalences (Limits.prod.map f g) :=
  CGWH.prod_map_mem_weakHomotopyEquivalences f g hf hg

local notation "loc" => MorphismProperty.Q CGWH.weakHomotopyEquivalences
local notation "L" => CGWH.pointProductLocalization loc
local notation "fac" => CGWH.localizedPointSetProductFac loc
local notation "mu" => CGWH.localizedPointProductChart loc

example {A A' B B' : CGWH.{u, v}} (f : A ⟶ A') (g : B ⟶ B') :
    (CGWH.localizedPointSetProduct loc).map
        (((loc).map f, (loc).map g) : ((loc).obj A, (loc).obj B) ⟶ ((loc).obj A', (loc).obj B')) ≫
      (fac).hom.app (A', B') =
    (fac).hom.app (A, B) ≫ (loc).map (Limits.prod.map f g) :=
  CGWH.localizedPointSetProduct_map_chart loc f g

example (A B : CGWH.{u, v}) :
    (CGWH.localizedPointSetProductFst loc).app ((loc).obj A, (loc).obj B) =
        (fac).hom.app (A, B) ≫ (loc).map Limits.prod.fst ∧
      (CGWH.localizedPointSetProductSnd loc).app ((loc).obj A, (loc).obj B) =
        (fac).hom.app (A, B) ≫ (loc).map Limits.prod.snd :=
  ⟨CGWH.localizedPointSetProductFst_app loc A B, CGWH.localizedPointSetProductSnd_app loc A B⟩

example (A B : CGWH.{u, v}) :
    (CGWH.localizedPointSetProductIsoTensor loc).hom.app ((L).obj A, (L).obj B) ≫
      (mu A B).hom = (CGWH.localizedPointSetProductFac (L)).hom.app (A, B) :=
  CGWH.localizedPointSetProductIsoTensor_chart loc A B

example (A B C : CGWH.{u, v}) :
    (α_ ((L).obj A) ((L).obj B) ((L).obj C)).hom =
      ((mu A B).hom ⊗ₘ 𝟙 _) ≫ (mu (A ⨯ B) C).hom ≫
        (L).map (Limits.prod.associator A B C).hom ≫
        (mu A (B ⨯ C)).inv ≫ (𝟙 _ ⊗ₘ (mu B C).inv) :=
  CGWH.localizedPointProduct_associator loc A B C

example (A : CGWH.{u, v}) :
    (λ_ ((L).obj A)).hom = (mu CGWH.point A).hom ≫
        (L).map (Limits.prod.snd : CGWH.point ⨯ A ⟶ A) ∧
      (ρ_ ((L).obj A)).hom = (mu A CGWH.point).hom ≫
        (L).map (Limits.prod.fst : A ⨯ CGWH.point ⟶ A) :=
  ⟨CGWH.localizedPointProduct_leftUnitor loc A, CGWH.localizedPointProduct_rightUnitor loc A⟩

example (A B : CGWH.{u, v}) :
    (β_ ((L).obj A) ((L).obj B)).hom = (mu A B).hom ≫
      (L).map (Limits.prod.braiding A B).hom ≫ (mu B A).inv :=
  CGWH.localizedPointProduct_braiding loc A B

end CGWHLocalizedProductTest
