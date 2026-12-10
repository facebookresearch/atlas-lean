/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua

module

public import MathlibExt.CategoryTheory.CategoryHomology.Localization

/-!
# Naturality of the degreewise localized coefficient bar

The canonical comparison from the localization of a coefficient-bar
coproduct to the bar of the objectwise-localized coefficients is natural in
the coefficient system.  This file treats only the degreewise bar objects.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits

universe u

namespace CategoryTheory.CategoryHomology

variable {C : Type u} [Category.{u} C]
  {R : Type u} [CommRing R]
  (S : Submonoid R)
  {M N : C ⥤ ModuleCat.{u} R}

local notation "L" => ModuleCat.localizedModuleFunctor S

/-- The degreewise coefficient-bar localization comparison is natural in
the coefficient system. -/
theorem coefficientBarLocalizationObjIso_hom_naturality
    (α : M ⟶ N) (k : ℕ) :
    (L).map (coefficientBarMap α k) ≫
        (coefficientBarLocalizationObjIso S N k).hom =
      (coefficientBarLocalizationObjIso S M k).hom ≫
        coefficientBarMap (Functor.whiskerRight α L) k := by
  apply (cancel_epi (coefficientBarLocalizationObjIso S M k).inv).1
  rw [Iso.inv_hom_id_assoc]
  apply coefficientBar_hom_ext (M ⋙ L)
  intro F
  rw [← Category.assoc,
    coefficientBarι_comp_coefficientBarLocalizationObjIso_inv]
  rw [← Category.assoc, ← (L).map_comp]
  rw [coefficientBarι_map]
  rw [(L).map_comp, Category.assoc,
    map_coefficientBarι_comp_coefficientBarLocalizationObjIso_hom]
  rw [coefficientBarι_map]
  rfl

end CategoryTheory.CategoryHomology

end
