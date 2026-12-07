/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.StrongTransComponentTransport
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.ComponentTransportPasting

/-!
# Coherence of the SAME retained strong-transformation components

The complete horizontal-paste comparison derives composition coherence.
Together with the original two-cell and identity readbacks, it constructs
an actual strong transformation with precisely the supplied components.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
universe uA vA wA uB vB wB

open CategoryTheory Bicategory
open scoped Bicategory Pseudofunctor.StrongTrans

namespace CategoryTheory.Pseudofunctor.StrongTrans

variable {A : Type uA} [Bicategory.{wA, vA} A]
  {B : Type uB} [Bicategory.{wB, vB} B]
  {F G : A ⥤ᵖ B} (τ : F ⟶ G)
  (c : ∀ a, F.obj a ⟶ G.obj a) (κ : ∀ a, c a ≅ τ.app a)

/-- The complete retained-component composition equation is the SAME original two-square paste. -/
theorem componentTransport_composition {a b d : A} (f : a ⟶ b) (g : b ⟶ d) :
    (componentTransportNaturality τ c κ (f ≫ g)).hom ≫ c a ◁ (G.mapComp f g).hom =
      (F.mapComp f g).hom ▷ c d ≫ (α_ _ _ _).hom ≫
        F.map f ◁ (componentTransportNaturality τ c κ g).hom ≫
        (α_ _ _ _).inv ≫ (componentTransportNaturality τ c κ f).hom ▷ G.map g ≫
        (α_ _ _ _).hom := by
  have hp := congrArg Iso.hom (horizontalNaturalityPaste_componentTransport
    (F.map f) (F.map g) (G.map f) (G.map g) (κ a) (κ b) (κ d)
    (τ.naturality f) (τ.naturality g))
  simp only [componentTransportNaturality, horizontalNaturalityPaste, Iso.trans_hom,
    Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    whiskerLeft_comp, comp_whiskerRight, Category.assoc] at hp ⊢
  rw [← whisker_exchange, τ.naturality_comp_assoc, whisker_exchange_assoc]
  exact congrArg (fun k => (F.mapComp f g).hom ▷ c d ≫ k) hp.symm

/-- The actual strong transformation retains the supplied components and all original naturality maps. -/
def componentTransport : F ⟶ G where
  app := c
  naturality := componentTransportNaturality τ c κ
  naturality_naturality := componentTransport_twoCell τ c κ
  naturality_id := componentTransport_identity τ c κ
  naturality_comp := componentTransport_composition τ c κ

end CategoryTheory.Pseudofunctor.StrongTrans
