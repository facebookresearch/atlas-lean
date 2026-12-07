/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author : @toskua, Avocado
-/
module

public import Mathlib.CategoryTheory.Bicategory.NaturalTransformation.Pseudo
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Duality.Bridges
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.StrongTrans

/-!
# Duality helpers for strong transformations

Left-bracketed `inv` and conjugated variants used by `Co` and `Coop` duals.
Iso-level forms `naturalityIdIso` and `naturalityCompIso` now live in
`Pseudofunctor.StrongTrans`, re-exported here via public import for
backward compatibility.

## Main definitions

* `Pseudofunctor.StrongTrans.naturality_id_inv_lb` – left-bracketed `inv` form
  for the identity coherence, as presented by `Co`.
* `Pseudofunctor.StrongTrans.naturality_comp_inv_lb` – left-bracketed `inv` form
  for the composition coherence, as presented by `Co`.
* `Pseudofunctor.StrongTrans.naturality_id_coop_lb` – `Coop`-oriented conjugate
  of `naturality_id`.
* `Pseudofunctor.StrongTrans.naturality_comp_coop_lb` – `Coop`-oriented conjugate
  of `naturality_comp`.
-/

@[expose] public section

namespace CategoryTheory

open Bicategory Category

universe w₁ v₁ u₁ w₂ v₂ u₂

namespace Pseudofunctor.StrongTrans

variable {A : Type u₁} [Bicategory.{w₁, v₁} A] {D : Type u₂} [Bicategory.{w₂, v₂} D]
  {F G : A ⥤ᵖ D}

theorem naturality_id_inv_lb (η : F ⟶ G) (a : A) :
    η.app a ◁ (G.mapId a).inv ≫ (η.naturality (𝟙 a)).inv =
      ((ρ_ (η.app a)).hom ≫ (λ_ (η.app a)).inv) ≫ (F.mapId a).inv ▷ η.app a := by
  have h' := congrArg Iso.inv (naturalityIdIso η a)
  simp only [Category.assoc] at h' ⊢
  simpa using h'

theorem naturality_comp_inv_lb (η : F ⟶ G) {a b c : A} (f : a ⟶ b) (g : b ⟶ c) :
    η.app a ◁ (G.mapComp f g).inv ≫ (η.naturality (f ≫ g)).inv =
      (((((α_ (η.app a) (G.map f) (G.map g)).inv ≫ (η.naturality f).inv ▷ G.map g) ≫
            (α_ (F.map f) (η.app b) (G.map g)).hom) ≫
          F.map f ◁ (η.naturality g).inv) ≫
        (α_ (F.map f) (F.map g) (η.app c)).inv) ≫
      (F.mapComp f g).inv ▷ η.app c := by
  have h' := congrArg Iso.inv (naturalityCompIso η f g)
  simp only [Category.assoc] at h' ⊢
  simpa using h'

theorem naturality_id_coop_lb (η : F ⟶ G) (a : A) :
    (F.mapId a).inv ▷ η.app a ≫ (η.naturality (𝟙 a)).hom =
      ((λ_ (η.app a)).hom ≫ (ρ_ (η.app a)).inv) ≫ η.app a ◁ (G.mapId a).inv :=
  Iso.conj_sq (whiskerLeftIso (η.app a) (G.mapId a)) (whiskerRightIso (F.mapId a) (η.app a)) _ _
    (η.naturality_id a)

theorem naturality_comp_coop_lb (η : F ⟶ G) {a b c : A} (f : a ⟶ b) (g : b ⟶ c) :
    (F.mapComp f g).inv ▷ η.app c ≫ (η.naturality (f ≫ g)).hom =
      (((((α_ (F.map f) (F.map g) (η.app c)).hom ≫ F.map f ◁ (η.naturality g).hom) ≫
            (α_ (F.map f) (η.app b) (G.map g)).inv) ≫
          (η.naturality f).hom ▷ G.map g) ≫
        (α_ (η.app a) (G.map f) (G.map g)).hom) ≫
      η.app a ◁ (G.mapComp f g).inv := by
  have h := Iso.conj_sq (whiskerLeftIso (η.app a) (G.mapComp f g))
      (whiskerRightIso (F.mapComp f g) (η.app c)) _ _ (η.naturality_comp f g)
  simp only [Category.assoc] at h ⊢
  exact h

end Pseudofunctor.StrongTrans

end CategoryTheory
