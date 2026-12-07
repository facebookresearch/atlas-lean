/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
import MathlibExt.CategoryTheory.Bicategory.HomCategoryTransport.Comparison
import Mathlib.CategoryTheory.Category.ULift

/-!
# Full Hom-category transport at independent universes

The native category lifts both the original one-cell and two-cell carriers.
The complete bicategory, both pseudofunctors and their actual arbitrary-cell
laws are used at the independent lift universe.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

universe uB vB wB uH

open CategoryTheory CategoryTheory.Bicategory

namespace CategoryTheory.Bicategory.HomCategoryTransportClient

variable {B : Type uB} [Bicategory.{wB, vB} B]

private def data : HomCategoryTransport.Data (fun a b : B => AsSmall.{uH} (a ⟶ b)) where
  equivalence a b := (AsSmall.equiv (C := a ⟶ b)).symm

private abbrev Native := HomCategoryTransport.Obj (data.{uB, vB, wB, uH} (B := B))

example : Bicategory.{max uH vB wB, max uH vB wB} (Native.{uB, vB, wB, uH} (B := B)) := inferInstance

example {a b c d e : Native.{uB, vB, wB, uH} (B := B)}
    (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) (i : d ⟶ e) :
    (α_ f g h).hom ▷ i ≫ (α_ f (g ≫ h) i).hom ≫ f ◁ (α_ g h i).hom =
      (α_ (f ≫ g) h i).hom ≫ (α_ f g (h ≫ i)).hom :=
  Bicategory.pentagon f g h i

example {a b c : Native.{uB, vB, wB, uH} (B := B)} (f : a ⟶ b) (g : b ⟶ c) :
    (α_ f (𝟙 b) g).hom ≫ f ◁ (λ_ g).hom = (ρ_ f).hom ▷ g :=
  Bicategory.triangle f g

example {a b : Native.{uB, vB, wB, uH} (B := B)} {f g h : a ⟶ b} (η : f ⟶ g) (θ : g ⟶ h) :
    (HomCategoryTransport.forwardPseudofunctor (data.{uB, vB, wB, uH} (B := B))).map₂ (η ≫ θ) =
      (HomCategoryTransport.forwardPseudofunctor (data.{uB, vB, wB, uH} (B := B))).map₂ η ≫
        (HomCategoryTransport.forwardPseudofunctor (data.{uB, vB, wB, uH} (B := B))).map₂ θ :=
  (HomCategoryTransport.forwardPseudofunctor (data.{uB, vB, wB, uH} (B := B))).map₂_comp η θ

example (a b : B) :
    (HomCategoryTransport.backwardPseudofunctor (data.{uB, vB, wB, uH} (B := B))).toPrelaxFunctor.mapFunctor a b =
      AsSmall.up :=
  HomCategoryTransport.backwardPseudofunctor_homFunctor (data.{uB, vB, wB, uH} (B := B)) a b

end CategoryTheory.Bicategory.HomCategoryTransportClient
