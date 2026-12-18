/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Functor.Derived.RelativeOriginalUnits

/-!
# Actual localization-lift isomorphisms and relative original-unit maps

Given the specified localization square $B\circ L\cong L'\circ\Gamma$ and
a native natural isomorphism $b:B\cong B'$, transport the square to $B'$ by
first applying $b^{-1}$ after $L$. The corresponding relative derived map is
the original relative map followed by $RF'(b)$.

The input is an actual isomorphism of the chosen localization lifts. No desired
isomorphism of the relative derived comparisons is assumed. Native original-unit
uniqueness proves transport, and the specified lift isomorphism gives the exact
invertibility criterion at every object of the localized source.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Functor

universe uA vA uC vC uC' vC' uD vD uD' vD' uE vE uE' vE'

namespace CategoryTheory.Functor

variable {A : Type uA} [Category.{vA} A]
  {C : Type uC} [Category.{vC} C] {C' : Type uC'} [Category.{vC'} C']
  {D : Type uD} [Category.{vD} D] {D' : Type uD'} [Category.{vD'} D']
  {E : Type uE} [Category.{vE} E] {E' : Type uE'} [Category.{vE'} E']
  {W : MorphismProperty C} {W' : MorphismProperty C'} {W_A : MorphismProperty A}
  (Γ : LocalizerMorphism W W') (L : C ⥤ D) (L' : C' ⥤ D')
  [L.IsLocalization W] [L'.IsLocalization W']
  {B B' : D ⥤ D'} (ω : L ⋙ B ≅ Γ.functor ⋙ L') (b : B ≅ B')
  {T : C ⥤ E} {T' : C' ⥤ E'} (H : E ⥤ E') {RF : D ⥤ E} {RF' : D' ⥤ E'}
  (α : T ⟶ L ⋙ RF) [RF.IsRightDerivedFunctor α W]
  (α' : T' ⟶ L' ⋙ RF') [RF'.IsRightDerivedFunctor α' W']
  (Φ : LocalizerMorphism W_A W) [Φ.IsRightDerivabilityStructure] (h : Φ.Derives T)
  (μ : T ⋙ H ⟶ Γ.functor ⋙ T')

/-- **The relative map transports through the specified localization-lift isomorphism.**
Use the square $\omega'=\omega\circ(b^{-1}L)$ at $B'$.
Then $\delta_{\omega'}=RF'(b)\circ\delta_\omega$ as actual natural maps.
The proof follows the two original-unit equations and the inverse transported square.

Source: derived here. -/
theorem relativeRightDerivedMap_localizedLiftIso_transport :
    relativeRightDerivedMap Γ L L' B' ((isoWhiskerLeft L b).symm ≪≫ ω) H α' μ Φ h α =
      relativeRightDerivedMap Γ L L' B ω H α' μ Φ h α ≫ whiskerRight b.hom RF' := by
  letI : (RF ⋙ H).IsRightDerivedFunctor
      (whiskerRight α H ≫ (Functor.associator L RF H).hom) W :=
    isRightDerivedFunctor_original_postreader
      (L := L) (H := H) (Φ := Φ) (h := h) (α := α)
  apply (RF ⋙ H).rightDerived_ext
    (whiskerRight α H ≫ (Functor.associator L RF H).hom) W (B' ⋙ RF')
  ext X
  simp only [NatTrans.comp_app, whiskerRight_app, whiskerLeft_app,
    Functor.associator_hom_app, Category.comp_id]
  symm
  let δ := relativeRightDerivedMap Γ L L' B ω H α' μ Φ h α
  let δ' := relativeRightDerivedMap Γ L L' B'
    ((isoWhiskerLeft L b).symm ≪≫ ω) H α' μ Φ h α
  change H.map (α.app X) ≫ (δ.app (L.obj X) ≫ RF'.map (b.hom.app (L.obj X))) =
    H.map (α.app X) ≫ δ'.app (L.obj X)
  calc
    _ = (μ.app X ≫ α'.app (Γ.functor.obj X) ≫ RF'.map (ω.inv.app X)) ≫
        RF'.map (b.hom.app (L.obj X)) := by
      simpa only [Category.assoc] using congrArg
        (fun m => m ≫ RF'.map (b.hom.app (L.obj X)))
        (relativeRightDerivedMap_original_unit Γ L L' B ω H α' μ Φ h α X)
    _ = _ := by
      simpa only [Iso.trans_inv, Iso.symm_inv, isoWhiskerLeft_hom,
        NatTrans.comp_app, whiskerLeft_app, RF'.map_comp, Category.assoc] using
        (relativeRightDerivedMap_original_unit Γ L L' B'
          ((isoWhiskerLeft L b).symm ≪≫ ω) H α' μ Φ h α X).symm

/-- **Changing the specified localization lift preserves the actual comparison obstruction.**
At each $Y\in D$, the map for the transported lift $B'$ is invertible exactly
when the original map for $B$ is invertible. The only cancelled morphism is
the actual image $RF'(b_Y)$ of the specified lift isomorphism.

Source: derived here. -/
theorem relativeRightDerivedMap_localizedLiftIso_isIso_iff (Y : D) :
    IsIso ((relativeRightDerivedMap Γ L L' B'
      ((isoWhiskerLeft L b).symm ≪≫ ω) H α' μ Φ h α).app Y) ↔
      IsIso ((relativeRightDerivedMap Γ L L' B ω H α' μ Φ h α).app Y) := by
  rw [relativeRightDerivedMap_localizedLiftIso_transport Γ L L' ω b H α α' Φ h μ,
    NatTrans.comp_app, whiskerRight_app]
  exact isIso_comp_right_iff _ _

end CategoryTheory.Functor
