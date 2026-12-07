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

import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.StrongTrans.MapComparison

/-!
# Ordinary clients of the original map-comparison laws

The bicategory has independent object, one-cell and two-cell universes.
The given comparison equations and both original identity/compositor caps
are retained. The conclusions are the native identity-component naturality
words, including every associator and both weak unitors.

The closing command evaluates the three native laws at their actual types
and proof bodies: standard axioms only, safe kinds, and no unused argument.
-/

noncomputable section

namespace CategoryTheory.Pseudofunctor.StrongTrans.MapComparisonOrdinaryClient

open Category Bicategory

universe w v u

variable {C : Type u} [Bicategory.{w, v} C]

example {a b : C} {p q p' q' : a ⟶ b}
    (i : p ≅ p') (j : q ≅ q') (σ : p ⟶ q) (τ : p' ⟶ q')
    (h : i.hom ≫ τ = σ ≫ j.hom) :
    (σ ▷ 𝟙 b) ≫ (ρ_ q ≪≫ j ≪≫ (λ_ q').symm).hom =
      (ρ_ p ≪≫ i ≪≫ (λ_ p').symm).hom ≫ (𝟙 a ◁ τ) :=
  MapComparison.naturality_naturality i j σ τ h

example {a : C} {p q : a ⟶ a}
    (i : p ≅ q) (eP : p ≅ 𝟙 a) (eQ : q ≅ 𝟙 a)
    (h : eQ = i.symm ≪≫ eP) :
    (ρ_ p ≪≫ i ≪≫ (λ_ q).symm).hom ≫ (𝟙 a ◁ eQ.hom) =
      (eP.hom ▷ 𝟙 a) ≫ (λ_ (𝟙 a)).hom ≫ (ρ_ (𝟙 a)).inv :=
  MapComparison.naturality_id i eP eQ h

example {a b c : C} {p p' : a ⟶ b} {q q' : b ⟶ c} {r r' : a ⟶ c}
    (i : p ≅ p') (j : q ≅ q') (k : r ≅ r')
    (eP : r ≅ p ≫ q) (eQ : r' ≅ p' ≫ q')
    (h : k ≪≫ eQ = eP ≪≫ twoFactorComparisonIso i j) :
    (ρ_ r ≪≫ k ≪≫ (λ_ r').symm).hom ≫ (𝟙 a ◁ eQ.hom) =
      (eP.hom ▷ 𝟙 c) ≫ (α_ p q (𝟙 c)).hom ≫
        (p ◁ (ρ_ q ≪≫ j ≪≫ (λ_ q').symm).hom) ≫
          (α_ p (𝟙 b) q').inv ≫
            ((ρ_ p ≪≫ i ≪≫ (λ_ p').symm).hom ▷ q') ≫
              (α_ (𝟙 a) p' q').hom :=
  MapComparison.naturality_comp i j k eP eQ h

example {a b : C} {p q : a ⟶ b} (σ : p ⟶ q) :
    (σ ▷ 𝟙 b) ≫ (ρ_ q ≪≫ Iso.refl q ≪≫ (λ_ q).symm).hom =
      (ρ_ p ≪≫ Iso.refl p ≪≫ (λ_ p).symm).hom ≫ (𝟙 a ◁ σ) :=
  MapComparison.naturality_naturality (Iso.refl p) (Iso.refl q) σ σ
    (by simp only [Iso.refl_hom, Category.id_comp, Category.comp_id])

example {a : C} {p : a ⟶ a} (e : p ≅ 𝟙 a) :
    (ρ_ p ≪≫ Iso.refl p ≪≫ (λ_ p).symm).hom ≫ (𝟙 a ◁ e.hom) =
      (e.hom ▷ 𝟙 a) ≫ (λ_ (𝟙 a)).hom ≫ (ρ_ (𝟙 a)).inv :=
  MapComparison.naturality_id (Iso.refl p) e e
    (by change e = Iso.refl p ≪≫ e; simp only [Iso.refl_trans])

end CategoryTheory.Pseudofunctor.StrongTrans.MapComparisonOrdinaryClient
