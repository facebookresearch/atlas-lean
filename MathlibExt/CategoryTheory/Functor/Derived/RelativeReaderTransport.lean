/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Functor.Derived.RelativeOriginalUnits

/-!
# Natural reader isomorphisms and the original relative derived map

For a native natural isomorphism $\sigma:H\cong H'$ of readers, the original
coefficient $\mu:H\circ T\to T'\circ\Gamma$ transports to
$\mu\circ(\sigma^{-1}T):H'\circ T\to T'\circ\Gamma$.
Its derived relative map is the original relative map after $\sigma^{-1}RF$.
Naturality at the original source unit proves the transport equation.

Source structural derivability earns the postreader universal properties
for both $H,H'$. Neither reader is required to preserve homology, weak maps,
limits, colimits or an independently desired comparison isomorphism.
All participating category object and morphism universes remain independent.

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
  (B : D ⥤ D') (ω : L ⋙ B ≅ Γ.functor ⋙ L')
  {T : C ⥤ E} {T' : C' ⥤ E'} {RF : D ⥤ E} {RF' : D' ⥤ E'}
  (α : T ⟶ L ⋙ RF) [RF.IsRightDerivedFunctor α W]
  (α' : T' ⟶ L' ⋙ RF') [RF'.IsRightDerivedFunctor α' W']
  (Φ : LocalizerMorphism W_A W) [Φ.IsRightDerivabilityStructure] (h : Φ.Derives T)
  {H H' : E ⥤ E'} (σ : H ≅ H') (μ : T ⋙ H ⟶ Γ.functor ⋙ T')

/-- **A reader isomorphism transports the actual relative original coefficient.**
The map for $\mu\circ\sigma^{-1}T$ is
$\delta_\mu\circ\sigma^{-1}RF$. Naturality of the specified reader isomorphism
at the original source unit proves the square; the native derived descent
uniquely identifies the resulting relative map.

Source: derived here. -/
theorem relativeRightDerivedMap_readerIso_transport :
    relativeRightDerivedMap Γ L L' B ω H' α' (whiskerLeft T σ.inv ≫ μ) Φ h α =
      whiskerLeft RF σ.inv ≫ relativeRightDerivedMap Γ L L' B ω H α' μ Φ h α := by
  letI : (RF ⋙ H').IsRightDerivedFunctor
      (whiskerRight α H' ≫ (Functor.associator L RF H').hom) W :=
    isRightDerivedFunctor_original_postreader
      (L := L) (H := H') (Φ := Φ) (h := h) (α := α)
  apply (RF ⋙ H').rightDerived_ext
    (whiskerRight α H' ≫ (Functor.associator L RF H').hom) W (B ⋙ RF')
  ext X
  simp only [NatTrans.comp_app, whiskerRight_app, whiskerLeft_app,
    Functor.associator_hom_app, Category.comp_id]
  symm
  let δ := relativeRightDerivedMap Γ L L' B ω H α' μ Φ h α
  let δ' := relativeRightDerivedMap Γ L L' B ω H' α' (whiskerLeft T σ.inv ≫ μ) Φ h α
  change H'.map (α.app X) ≫ (σ.inv.app (RF.obj (L.obj X)) ≫ δ.app (L.obj X)) =
    H'.map (α.app X) ≫ δ'.app (L.obj X)
  calc
    _ = σ.inv.app (T.obj X) ≫ (H.map (α.app X) ≫ δ.app (L.obj X)) := by
      simpa only [Category.assoc] using congrArg
        (fun f => f ≫ δ.app (L.obj X)) (σ.inv.naturality (α.app X))
    _ = σ.inv.app (T.obj X) ≫
        (μ.app X ≫ α'.app (Γ.functor.obj X) ≫ RF'.map (ω.inv.app X)) :=
      congrArg (fun f => σ.inv.app (T.obj X) ≫ f)
        (relativeRightDerivedMap_original_unit Γ L L' B ω H α' μ Φ h α X)
    _ = _ := by
      simpa only [NatTrans.comp_app, whiskerLeft_app, Category.assoc] using
        (relativeRightDerivedMap_original_unit Γ L L' B ω H' α'
          (whiskerLeft T σ.inv ≫ μ) Φ h α X).symm

/-- **Reader isomorphism transport preserves the actual invertibility obstruction.**
At every $Y\in D$, the transported relative map is invertible exactly when
the original relative map is invertible. The only cancellable factor is the
specified reader isomorphism at $RF(Y)$.

Source: derived here. -/
theorem relativeRightDerivedMap_readerIso_isIso_iff (Y : D) :
    IsIso ((relativeRightDerivedMap Γ L L' B ω H' α'
      (whiskerLeft T σ.inv ≫ μ) Φ h α).app Y) ↔
      IsIso ((relativeRightDerivedMap Γ L L' B ω H α' μ Φ h α).app Y) := by
  rw [relativeRightDerivedMap_readerIso_transport Γ L L' B ω α α' Φ h σ μ,
    NatTrans.comp_app, whiskerLeft_app]
  exact isIso_comp_left_iff _ _

/-- **The actual relative map has the original reader-isomorphism component formula.**
For every $Y$, its transported component is
$\delta_{\mu,Y}\circ\sigma^{-1}_{RF(Y)}$.
The statement keeps the original coefficient, target unit and localization lift.

Source: derived here. -/
theorem relativeRightDerivedMap_readerIso_app (Y : D) :
    (relativeRightDerivedMap Γ L L' B ω H' α'
      (whiskerLeft T σ.inv ≫ μ) Φ h α).app Y =
      σ.inv.app (RF.obj Y) ≫
        (relativeRightDerivedMap Γ L L' B ω H α' μ Φ h α).app Y := by
  rw [relativeRightDerivedMap_readerIso_transport Γ L L' B ω α α' Φ h σ μ,
    NatTrans.comp_app, whiskerLeft_app]

end CategoryTheory.Functor
