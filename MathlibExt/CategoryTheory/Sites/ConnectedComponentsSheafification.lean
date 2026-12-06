/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.CategoryTheory.Adjunction.Unique
public import MathlibExt.CategoryTheory.Sites.ConnectedComponents

/-!
# Connected components after sheafification

On a site with connected covering sieve categories, taking connected components after
sheafification is naturally isomorphic to taking the colimit of the original presheaf.
The forward comparison is induced by the sheafification unit. Its inverse extends the
colimit cocone to the sheafification by extending its map to the constant presheaf,
which is already a sheaf.
-/

@[expose] public section

universe u v w

namespace CategoryTheory.Sheaf

open Limits

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
  [J.IsLocallyConnectedSite] [HasWeakSheafify J (Type w)] [HasColimitsOfShape Cᵒᵖ (Type w)]

/-- The composite of sheafification and connected components is left adjoint to the constant
presheaf functor: forgetting the literal constant sheaf recovers that presheaf. -/
noncomputable def π₀SheafificationAdj :
    presheafToSheaf J (Type w) ⋙ π₀ J ⊣ Functor.const Cᵒᵖ :=
  (sheafificationAdjunction J (Type w)).comp (π₀Adj J)

/-- The canonical natural comparison from the presheaf colimit to the connected components of
its sheafification, obtained by comparing the two left adjoints to the constant presheaf functor. -/
noncomputable def colimSheafificationIso :
    (colim : (Cᵒᵖ ⥤ Type w) ⥤ Type w) ≅ presheafToSheaf J (Type w) ⋙ π₀ J :=
  colimConstAdj.leftAdjointUniq (π₀SheafificationAdj J)

/-- On a section of the original presheaf, the comparison first applies the sheafification unit
and then takes the component of the resulting section. -/
@[reassoc]
theorem ι_colimSheafificationIso_hom_app (P : Cᵒᵖ ⥤ Type w) (X : Cᵒᵖ) :
    colimit.ι P X ≫ (colimSheafificationIso J).hom.app P =
      (toSheafify J P).app X ≫ colimit.ι (sheafify J P) X := by
  have h := Adjunction.unit_leftAdjointUniq_hom_app colimConstAdj (π₀SheafificationAdj J) P
  have hX := NatTrans.congr_app h X
  change colimit.ι P X ≫ (colimSheafificationIso J).hom.app P =
    ((π₀SheafificationAdj J).unit.app P).app X at hX
  rw [π₀SheafificationAdj, Adjunction.comp_unit_app, NatTrans.comp_app] at hX
  change _ = (toSheafify J P).app X ≫
    ((π₀Adj J).unit.app ((presheafToSheaf J (Type w)).obj P)).hom.app X at hX
  rw [π₀Adj_unit_app_app] at hX
  exact hX

/-- The forward comparison is the colimit of the sheafification unit. -/
theorem colimSheafificationIso_hom_app (P : Cᵒᵖ ⥤ Type w) :
    (colimSheafificationIso J).hom.app P = colim.map (toSheafify J P) := by
  apply colimit.hom_ext
  intro X
  exact (ι_colimSheafificationIso_hom_app J P X).trans (colimit.ι_map _ _).symm

/-- The inverse comparison descends the unique extension of the original colimit cocone
along the sheafification unit, using the constant sheaf at the original colimit. -/
theorem colimSheafificationIso_inv_app (P : Cᵒᵖ ⥤ Type w) :
    (colimSheafificationIso J).inv.app P =
      colimit.desc (sheafify J P)
        ⟨colimit P, sheafifyLift J (colimit.cocone P).ι (isSheaf_const_obj J (colimit P))⟩ := by
  let comparison := (colimSheafificationIso J).app P
  let lifted : Cocone (sheafify J P) :=
    ⟨colimit P, sheafifyLift J (colimit.cocone P).ι (isSheaf_const_obj J (colimit P))⟩
  change comparison.inv = colimit.desc _ lifted
  apply (cancel_epi comparison.hom).1
  rw [comparison.hom_inv_id]
  symm
  apply colimit.hom_ext
  intro X
  calc
    _ = colimit.ι P X := by
      change colimit.ι P X ≫ (colimSheafificationIso J).hom.app P ≫ colimit.desc _ lifted = _
      rw [ι_colimSheafificationIso_hom_app_assoc, colimit.ι_desc]
      exact NatTrans.congr_app
        (toSheafify_sheafifyLift J (colimit.cocone P).ι (isSheaf_const_obj J (colimit P))) X
    _ = _ := (Category.comp_id (colimit.ι P X)).symm

/-- The inverse comparison sends the component of a section after applying the sheafification
unit to that section's original colimit class. -/
@[reassoc]
theorem toSheafify_ι_colimSheafificationIso_inv_app (P : Cᵒᵖ ⥤ Type w) (X : Cᵒᵖ) :
    (toSheafify J P).app X ≫ colimit.ι (sheafify J P) X ≫
      (colimSheafificationIso J).inv.app P = colimit.ι P X := by
  rw [colimSheafificationIso_inv_app, colimit.ι_desc]
  exact NatTrans.congr_app
    (toSheafify_sheafifyLift J (colimit.cocone P).ι (isSheaf_const_obj J (colimit P))) X

end CategoryTheory.Sheaf
