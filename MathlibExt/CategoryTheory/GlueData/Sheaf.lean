/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.CategoryTheory.GlueData
public import Mathlib.CategoryTheory.Sites.Sheafification

import Mathlib.CategoryTheory.Sites.Limits
import MathlibExt.CategoryTheory.GlueData.Presheaf

/-!
# Effective gluing of ordinary monic sheaf gluing data

For a category `C` with Grothendieck topology `J`, a value category `A` with
`[HasWeakSheafify J A]`, and ordinary sheaf gluing data whose underlying presheaf diagram
has a multicoequalizer, sheafification gives the sheaf gluing and retains every chart leg.
For values `Type (max u w)`, where `C : Type u`, `[HasSheafify J (Type (max u w))]`
additionally implies chart monicity and overlap pullback squares. No subcanonicity is required.
-/

@[expose] public section

noncomputable section

namespace CategoryTheory.GlueData

open Limits

universe w v u a b

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
section Reconstruction

variable {A : Type a} [Category.{b} A]
variable (D : GlueData (Sheaf J A))
variable [HasWeakSheafify J A]

/-- For a site `J` on `C : Type u` with `[Category.{v} C]`, a value category
`A : Type a` with `[Category.{b} A]`, `D : GlueData (Sheaf J A)` and
`[HasWeakSheafify J A]`, sheafification of the underlying presheaf gluing diagram
is naturally isomorphic to `D.diagram.multispan`. At a chart or overlap `Z`, the
hom component is `(sheafificationNatIso J A).inv.app Z` and the inverse component
is `(sheafificationNatIso J A).hom.app Z`. -/
def sheafDiagramIso :
    (D.mapGlueData (sheafToPresheaf J A)).diagram.multispan ⋙
        presheafToSheaf J A ≅ D.diagram.multispan :=
  Functor.isoWhiskerRight
      (D.diagramIso (sheafToPresheaf J A)).symm
      (presheafToSheaf J A) ≪≫
    Functor.isoWhiskerLeft D.diagram.multispan
      (sheafificationNatIso J A).symm ≪≫
    Functor.rightUnitor D.diagram.multispan

variable [HasMulticoequalizer (D.mapGlueData (sheafToPresheaf J A)).diagram]

/-- For a site `J`, a category of values `A`, `D : GlueData (Sheaf J A)` and
`[HasWeakSheafify J A]`, the instance
`[HasMulticoequalizer (D.mapGlueData (sheafToPresheaf J A)).diagram]` implies
`[HasMulticoequalizer D.diagram]`: the sheafified presheaf gluing is a colimit of
`D.diagram.multispan`. No subcanonicity or left-exact sheafification hypothesis is required. -/
instance hasMulticoequalizer_sheaf : HasMulticoequalizer D.diagram := by
  let h : HasColimit ((D.mapGlueData (sheafToPresheaf J A)).diagram.multispan ⋙
      presheafToSheaf J A) :=
    (D.mapGlueData (sheafToPresheaf J A)).hasColimit_multispan_comp (presheafToSheaf J A)
  exact @hasColimit_of_iso _ _ _ _ _ _ h (D.sheafDiagramIso J).symm

variable [HasMulticoequalizer D.diagram]

/-- For a site `J`, a category of values `A`, `D : GlueData (Sheaf J A)` and
`[HasWeakSheafify J A]`, let `P := D.mapGlueData (sheafToPresheaf J A)`. Given selected
multicoequalizers of `P.diagram` and `D.diagram`, this is the isomorphism
`(presheafToSheaf J A).obj P.glued ≅ D.glued` satisfying, for every chart `i`,
`(presheafToSheaf J A).map (P.ι i) ≫ hom = (sheafificationNatIso J A).inv.app (D.U i) ≫ D.ι i`
and `D.ι i ≫ inv = (sheafificationNatIso J A).hom.app (D.U i) ≫
(presheafToSheaf J A).map (P.ι i)`. -/
def sheafGluedIso :
    (presheafToSheaf J A).obj
        (D.mapGlueData (sheafToPresheaf J A)).glued ≅ D.glued := by
  let P := D.mapGlueData (sheafToPresheaf J A)
  let S := presheafToSheaf J A
  let hS : HasColimit (P.diagram.multispan ⋙ S) := P.hasColimit_multispan_comp S
  let hD : HasColimit D.diagram.multispan := inferInstance
  letI := hS
  exact preservesColimitIso S P.diagram.multispan ≪≫
    @HasColimit.isoOfNatIso _ _ _ _ _ _ hS hD (D.sheafDiagramIso J)

/-- For a site `J`, a value category `A`, `D : GlueData (Sheaf J A)`,
`[HasWeakSheafify J A]` and selected multicoequalizers of `D.diagram` and of
`P.diagram`, where `P := D.mapGlueData (sheafToPresheaf J A)`, every chart `i` satisfies
`(presheafToSheaf J A).map (P.ι i) ≫ (D.sheafGluedIso J).hom =
(sheafificationNatIso J A).inv.app (D.U i) ≫ D.ι i`. -/
@[reassoc (attr := simp)]
theorem map_ι_sheafGluedIso_hom (i : D.J) :
    (presheafToSheaf J A).map
        ((D.mapGlueData (sheafToPresheaf J A)).ι i) ≫
          (D.sheafGluedIso J).hom =
      (sheafificationNatIso J A).inv.app (D.U i) ≫ D.ι i := by
  let P := D.mapGlueData (sheafToPresheaf J A)
  let S := presheafToSheaf J A
  let hS : HasColimit (P.diagram.multispan ⋙ S) := P.hasColimit_multispan_comp S
  let hD : HasColimit D.diagram.multispan := inferInstance
  change S.map (colimit.ι P.diagram.multispan (.right i)) ≫
      ((preservesColimitIso S P.diagram.multispan).hom ≫
        (@HasColimit.isoOfNatIso _ _ _ _ _ _ hS hD (D.sheafDiagramIso J)).hom) = _
  rw [← Category.assoc, ι_preservesColimitIso_hom]
  rw [@HasColimit.ι_isoOfNatIso_hom _ _ _ _ _ _ hS hD (D.sheafDiagramIso J) (.right i)]
  change (S.map (𝟙 ((sheafToPresheaf J A).obj (D.U i))) ≫
      (sheafificationNatIso J A).inv.app (D.U i) ≫ 𝟙 (D.U i)) ≫ D.ι i = _
  simp only [Functor.map_id, Category.id_comp]
  exact congrArg (fun f ↦ f ≫ D.ι i)
    (Category.comp_id ((sheafificationNatIso J A).inv.app (D.U i)))

/-- For a site `J`, a value category `A`, `D : GlueData (Sheaf J A)`,
`[HasWeakSheafify J A]` and selected multicoequalizers of `D.diagram` and of
`P.diagram`, where `P := D.mapGlueData (sheafToPresheaf J A)`, every chart `i` satisfies
`D.ι i ≫ (D.sheafGluedIso J).inv =
(sheafificationNatIso J A).hom.app (D.U i) ≫ (presheafToSheaf J A).map (P.ι i)`. -/
@[reassoc (attr := simp)]
theorem ι_sheafGluedIso_inv (i : D.J) :
    D.ι i ≫ (D.sheafGluedIso J).inv =
      (sheafificationNatIso J A).hom.app (D.U i) ≫
        (presheafToSheaf J A).map
          ((D.mapGlueData (sheafToPresheaf J A)).ι i) := by
  let S := presheafToSheaf J A
  let P := D.mapGlueData (sheafToPresheaf J A)
  let e := (sheafificationNatIso J A).app (D.U i)
  let g := D.sheafGluedIso J
  have h : S.map (P.ι i) ≫ g.hom = e.inv ≫ D.ι i := D.map_ι_sheafGluedIso_hom J i
  have h' : e.hom ≫ (S.map (P.ι i) ≫ g.hom) = D.ι i :=
    (congrArg (fun f ↦ e.hom ≫ f) h).trans (e.hom_inv_id_assoc (D.ι i))
  rw [Iso.comp_inv_eq]
  exact ((Category.assoc e.hom (S.map (P.ι i)) g.hom).trans h').symm

end Reconstruction

variable (D : GlueData (Sheaf J (Type (max u w))))
variable [HasSheafify J (Type (max u w))]
variable [HasMulticoequalizer D.diagram]

/-- For a site `J` on `C : Type u` with `[Category.{v} C]`,
`D : GlueData (Sheaf J (Type (max u w)))`, `[HasSheafify J (Type (max u w))]`
and the selected `[HasMulticoequalizer D.diagram]`, the square with vertex
`D.V (i, j)` and legs `D.f i j`, `D.t i j ≫ D.f j i`, `D.ι i`, `D.ι j` is a
pullback. No subcanonical hypothesis is required. -/
theorem sheaf_overlap_isPullback (i j : D.J) :
    IsPullback (D.f i j) (D.t i j ≫ D.f j i) (D.ι i) (D.ι j) := by
  let P := D.mapGlueData (sheafToPresheaf J (Type (max u w)))
  exact ((P.presheaf_overlap_isPullback i j).map
    (presheafToSheaf J (Type (max u w)))).of_iso
    ((sheafificationNatIso J (Type (max u w))).symm.app (D.V (i, j)))
    ((sheafificationNatIso J (Type (max u w))).symm.app (D.U i))
    ((sheafificationNatIso J (Type (max u w))).symm.app (D.U j))
    (D.sheafGluedIso J)
    ((sheafificationNatIso J (Type (max u w))).inv.naturality (D.f i j))
    ((sheafificationNatIso J (Type (max u w))).inv.naturality (D.t i j ≫ D.f j i))
    (D.map_ι_sheafGluedIso_hom J i) (D.map_ι_sheafGluedIso_hom J j)

/-- For a site `J` on `C : Type u` with `[Category.{v} C]`,
`D : GlueData (Sheaf J (Type (max u w)))`, `[HasSheafify J (Type (max u w))]`
and the selected `[HasMulticoequalizer D.diagram]`, each chart map
`D.ι i : D.U i ⟶ D.glued` is monic, without subcanonicity. -/
instance sheaf_ι_mono (i : D.J) : Mono (D.ι i) := by
  let P := D.mapGlueData (sheafToPresheaf J (Type (max u w)))
  let S := presheafToSheaf J (Type (max u w))
  let e := (sheafificationNatIso J (Type (max u w))).app (D.U i)
  let g := D.sheafGluedIso J
  let : Mono (P.ι i) := presheaf_ι_mono.{w} P i
  have hS : Mono (S.map (P.ι i)) := preserves_mono_of_preservesLimit S (P.ι i)
  have hc : S.map (P.ι i) ≫ g.hom = e.inv ≫ D.ι i := D.map_ι_sheafGluedIso_hom J i
  have he : e.hom ≫ (S.map (P.ι i) ≫ g.hom) = D.ι i :=
    (congrArg (fun f ↦ e.hom ≫ f) hc).trans (e.hom_inv_id_assoc (D.ι i))
  have hm : Mono (e.hom ≫ (S.map (P.ι i) ≫ g.hom)) :=
    mono_comp' (show Mono e.hom from inferInstance)
      (mono_comp' hS (show Mono g.hom from inferInstance))
  exact he ▸ hm

end CategoryTheory.GlueData
