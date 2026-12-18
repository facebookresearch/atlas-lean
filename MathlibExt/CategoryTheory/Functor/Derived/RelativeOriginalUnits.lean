/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.CategoryTheory.Functor.Derived.RightDerived
public import Mathlib.CategoryTheory.Localization.LocalizerMorphism
public import Mathlib.CategoryTheory.Localization.DerivabilityStructure.Derives
public import MathlibExt.CategoryTheory.Localization.DerivabilityPostcomposition

/-!
# Actual original-unit maps across changing localizers

Let $L:C\to D$ and $L':C'\to D'$ localize $W,W'$, let
$\Gamma:C\to C'$ be a morphism of localizers, and let $B:D\to D'$
have the specified native localization square $\omega:B\circ L\cong L'\circ\Gamma$.
Let $T:C\to E$ and $T':C'\to E'$ have original right derived units
$\alpha:T\to RF L$ and $\alpha':T'\to RF'L'$.
An original coefficient $\mu:HT\to T'\Gamma$ gives an actual map
$\delta:H RF\to RF'B$.

The source derivability structure and its original adapted-unit isomorphisms
earn right-derivedness after the reader $H$. It is not a preservation premise.
The map is the native right-derived descent of the original unit square.
All category object and morphism universes remain independent.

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
  (B : D ⥤ D') (ω : L ⋙ B ≅ Γ.functor ⋙ L')
  {T : C ⥤ E} {T' : C' ⥤ E'} (H : E ⥤ E') {RF : D ⥤ E} {RF' : D' ⥤ E'}
  (α' : T' ⟶ L' ⋙ RF') (μ : T ⋙ H ⟶ Γ.functor ⋙ T')

/-- **The actual localization square and original coefficient give the relative unit.**
The map $\beta:HT\to RF'BL$ is the original coefficient, target unit and
inverse localization square. At $X$, its value is
$RF'(\omega_X^{-1})\circ\alpha'_{\Gamma X}\circ\mu_X$.
No derived comparison isomorphism is assumed in this construction.

Source: derived here. -/
def relativeRightDerivedUnit : T ⋙ H ⟶ L ⋙ (B ⋙ RF') :=
  μ ≫ whiskerLeft Γ.functor α' ≫ (Functor.associator Γ.functor L' RF').inv ≫
    whiskerRight ω.inv RF' ≫ (Functor.associator L B RF').hom

/-- **The relative unit retains its original component maps.**
For each $X\in C$, $\beta_X=RF'(\omega_X^{-1})\circ\alpha'_{\Gamma X}\circ\mu_X$.
The canonical associators contribute identity components and preserve the specified endpoints.

Source: derived here. -/
theorem relativeRightDerivedUnit_app (X : C) :
    (relativeRightDerivedUnit Γ L L' B ω H α' μ).app X =
      μ.app X ≫ α'.app (Γ.functor.obj X) ≫ RF'.map (ω.inv.app X) := by
  simp only [relativeRightDerivedUnit, NatTrans.comp_app, whiskerLeft_app, whiskerRight_app,
    Functor.associator_hom_app, Functor.associator_inv_app,
    Category.id_comp, Category.comp_id, Category.assoc]

variable [L.IsLocalization W] [L'.IsLocalization W']
  [RF'.IsRightDerivedFunctor α' W']
  (Φ : LocalizerMorphism W_A W) [Φ.IsRightDerivabilityStructure]
  (h : Φ.Derives T) (α : T ⟶ L ⋙ RF) [RF.IsRightDerivedFunctor α W]

include h in
/-- **The source structural witness earns right-derivedness after every target reader.**
For $H:E\to E'$, the functor $H RF$ is right derived for $HT$ with the
original mapped unit $H\alpha$. The source derivability structure earns the
adapted-unit isomorphisms, and $H$ maps those actual isomorphisms.
No Kan-extension preservation or exactness of $H$ is a premise.

Source: derived here. -/
theorem isRightDerivedFunctor_original_postreader :
    (RF ⋙ H).IsRightDerivedFunctor
      (whiskerRight α H ≫ (Functor.associator L RF H).hom) W := by
  have hH : Φ.Derives (T ⋙ H) := h.postcompose H
  apply hH.isRightDerivedFunctor_of_isIso
  intro X
  letI : IsIso (α.app (Φ.functor.obj X)) := h.isIso_of_isRightDerivedFunctor α X
  change IsIso (H.map (α.app (Φ.functor.obj X)) ≫
    (Functor.associator L RF H).hom.app (Φ.functor.obj X))
  infer_instance

/-- **The actual original-unit descent gives the relative right-derived map.**
The map $\delta:H RF\to RF'B$ is the native descent of the explicit relative
unit $\beta$. Source structural derivability earns its required right-derived
universal property; target unit data supplies the original square.

Source: derived here. -/
def relativeRightDerivedMap : RF ⋙ H ⟶ B ⋙ RF' := by
  letI : (RF ⋙ H).IsRightDerivedFunctor
      (whiskerRight α H ≫ (Functor.associator L RF H).hom) W :=
    isRightDerivedFunctor_original_postreader (L := L) (H := H) (Φ := Φ) (h := h) (α := α)
  exact (RF ⋙ H).rightDerivedDesc
    (whiskerRight α H ≫ (Functor.associator L RF H).hom) W (B ⋙ RF')
    (relativeRightDerivedUnit Γ L L' B ω H α' μ)

/-- **The relative map has the actual original-unit reader.**
For each $X\in C$,
$$
\delta_{LX}\circ H(\alpha_X)
 =RF'(\omega_X^{-1})\circ\alpha'_{\Gamma X}\circ\mu_X.
$$
Every factor is the original native unit, coefficient or localization square.
No conclusion about invertibility of $\delta$ is built into the formula.

Source: derived here. -/
theorem relativeRightDerivedMap_original_unit (X : C) :
    H.map (α.app X) ≫ (relativeRightDerivedMap Γ L L' B ω H α' μ Φ h α).app (L.obj X) =
      μ.app X ≫ α'.app (Γ.functor.obj X) ≫ RF'.map (ω.inv.app X) := by
  letI : (RF ⋙ H).IsRightDerivedFunctor
      (whiskerRight α H ≫ (Functor.associator L RF H).hom) W :=
    isRightDerivedFunctor_original_postreader (L := L) (H := H) (Φ := Φ) (h := h) (α := α)
  have hf := (RF ⋙ H).rightDerived_fac_app
    (whiskerRight α H ≫ (Functor.associator L RF H).hom) W (B ⋙ RF')
    (relativeRightDerivedUnit Γ L L' B ω H α' μ) X
  simpa only [relativeRightDerivedMap, NatTrans.comp_app, whiskerRight_app,
    Functor.associator_hom_app, Category.comp_id, relativeRightDerivedUnit_app] using hf

include h in
/-- **Original-unit equality uniquely determines the relative derived map.**
If $\delta_1,\delta_2:H RF\to RF'B$ have the same original mapped-unit
composite, then $\delta_1=\delta_2$. The earned native right-derived universal
property supplies uniqueness, so no equality outcome is assumed.

Source: derived here. -/
theorem relativeRightDerivedMap_ext (δ₁ δ₂ : RF ⋙ H ⟶ B ⋙ RF')
    (hs : (whiskerRight α H ≫ (Functor.associator L RF H).hom) ≫ whiskerLeft L δ₁ =
      (whiskerRight α H ≫ (Functor.associator L RF H).hom) ≫ whiskerLeft L δ₂) :
    δ₁ = δ₂ := by
  letI : (RF ⋙ H).IsRightDerivedFunctor
      (whiskerRight α H ≫ (Functor.associator L RF H).hom) W :=
    isRightDerivedFunctor_original_postreader (L := L) (H := H) (Φ := Φ) (h := h) (α := α)
  exact (RF ⋙ H).rightDerived_ext
    (whiskerRight α H ≫ (Functor.associator L RF H).hom) W (B ⋙ RF') δ₁ δ₂ hs

end CategoryTheory.Functor
