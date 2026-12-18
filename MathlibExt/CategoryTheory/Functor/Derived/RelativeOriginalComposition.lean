/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Functor.Derived.RelativeOriginalUnits

/-!
# Composition of actual relative original-unit maps

For successive localizer morphisms $\Gamma_{01},\Gamma_{12}$, use specified
localization lifts $B_{01},B_{12}$ and squares $\omega_{01},\omega_{12}$.
The composite square is formed from these squares and native associators.
Original coefficients with readers $H_{01},H_{12}$ compose at the same
explicit endpoints. The corresponding derived map is the ordered composite
of the two actual relative maps, with the native associators retained.

Both source adaptedness witnesses concern the original functors. They earn
the required postreader universal properties; preservation of weak maps by
the readers or invertibility of the comparisons is not a premise.
All category object and morphism universes are independent.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Functor

universe uA₀ vA₀ uA₁ vA₁
  uC₀ vC₀ uC₁ vC₁ uC₂ vC₂ uD₀ vD₀ uD₁ vD₁ uD₂ vD₂
  uE₀ vE₀ uE₁ vE₁ uE₂ vE₂

namespace CategoryTheory.Functor

variable {C₀ : Type uC₀} [Category.{vC₀} C₀]
  {C₁ : Type uC₁} [Category.{vC₁} C₁] {C₂ : Type uC₂} [Category.{vC₂} C₂]
  {D₀ : Type uD₀} [Category.{vD₀} D₀]
  {D₁ : Type uD₁} [Category.{vD₁} D₁] {D₂ : Type uD₂} [Category.{vD₂} D₂]
  {E₀ : Type uE₀} [Category.{vE₀} E₀]
  {E₁ : Type uE₁} [Category.{vE₁} E₁] {E₂ : Type uE₂} [Category.{vE₂} E₂]
  {W₀ : MorphismProperty C₀} {W₁ : MorphismProperty C₁} {W₂ : MorphismProperty C₂}
  (Γ₀₁ : LocalizerMorphism W₀ W₁) (Γ₁₂ : LocalizerMorphism W₁ W₂)
  (L₀ : C₀ ⥤ D₀) (L₁ : C₁ ⥤ D₁) (L₂ : C₂ ⥤ D₂)
  (B₀₁ : D₀ ⥤ D₁) (B₁₂ : D₁ ⥤ D₂)
  (ω₀₁ : L₀ ⋙ B₀₁ ≅ Γ₀₁.functor ⋙ L₁)
  (ω₁₂ : L₁ ⋙ B₁₂ ≅ Γ₁₂.functor ⋙ L₂)

/-- **The specified localization squares compose with their actual endpoints.**
The square $\omega_{02}:B_{12}\circ B_{01}\circ L_0\cong L_2\circ\Gamma_{12}\circ\Gamma_{01}$
is obtained by applying $B_{12}$ to $\omega_{01}$, then $\omega_{12}$ after
$\Gamma_{01}$, and inserting the native associators. No new lift is chosen.

Source: derived here. -/
def relativeLocalizationSquareComp :
    L₀ ⋙ (B₀₁ ⋙ B₁₂) ≅ (Γ₀₁.comp Γ₁₂).functor ⋙ L₂ :=
  (Functor.associator L₀ B₀₁ B₁₂).symm ≪≫ isoWhiskerRight ω₀₁ B₁₂ ≪≫
    Functor.associator Γ₀₁.functor L₁ B₁₂ ≪≫ isoWhiskerLeft Γ₀₁.functor ω₁₂ ≪≫
      (Functor.associator Γ₀₁.functor Γ₁₂.functor L₂).symm

/-- **The inverse composite localization square reads the original two inverses.**
At $X$, its inverse is
$B_{12}(\omega_{01,X}^{-1})\circ\omega_{12,\Gamma_{01}X}^{-1}$.
This is the actual component equality at the explicitly composed lift.

Source: derived here. -/
theorem relativeLocalizationSquareComp_inv_app (X : C₀) :
    (relativeLocalizationSquareComp Γ₀₁ Γ₁₂ L₀ L₁ L₂ B₀₁ B₁₂ ω₀₁ ω₁₂).inv.app X =
      ω₁₂.inv.app (Γ₀₁.functor.obj X) ≫ B₁₂.map (ω₀₁.inv.app X) := by
  simp only [relativeLocalizationSquareComp, Iso.trans_inv, Iso.symm_inv,
    isoWhiskerLeft_inv, isoWhiskerRight_inv, NatTrans.comp_app,
    whiskerLeft_app, whiskerRight_app, Functor.associator_hom_app,
    Functor.associator_inv_app, Category.id_comp, Category.comp_id, Category.assoc]

variable {T₀ : C₀ ⥤ E₀} {T₁ : C₁ ⥤ E₁} {T₂ : C₂ ⥤ E₂}
  (H₀₁ : E₀ ⥤ E₁) (H₁₂ : E₁ ⥤ E₂)
  (μ₀₁ : T₀ ⋙ H₀₁ ⟶ Γ₀₁.functor ⋙ T₁)
  (μ₁₂ : T₁ ⋙ H₁₂ ⟶ Γ₁₂.functor ⋙ T₂)

/-- **Two original coefficients compose before any derived descent.**
The coefficient $\mu_{02}:H_{12}\circ H_{01}\circ T_0\to T_2\circ\Gamma_{12}\circ\Gamma_{01}$
applies $H_{12}$ to $\mu_{01}$ and then uses $\mu_{12}$ at $\Gamma_{01}$.
The associators record the original source and target functor endpoints.

Source: derived here. -/
def relativeOriginalCoefficientComp :
    T₀ ⋙ (H₀₁ ⋙ H₁₂) ⟶ (Γ₀₁.comp Γ₁₂).functor ⋙ T₂ :=
  (Functor.associator T₀ H₀₁ H₁₂).inv ≫ whiskerRight μ₀₁ H₁₂ ≫
    (Functor.associator Γ₀₁.functor T₁ H₁₂).hom ≫
      whiskerLeft Γ₀₁.functor μ₁₂ ≫
        (Functor.associator Γ₀₁.functor Γ₁₂.functor T₂).inv

/-- **The composite coefficient retains the ordered original component maps.**
For each $X$, $\mu_{02,X}=\mu_{12,\Gamma_{01}X}\circ H_{12}(\mu_{01,X})$.
The equality removes only identity associator components.

Source: derived here. -/
theorem relativeOriginalCoefficientComp_app (X : C₀) :
    (relativeOriginalCoefficientComp Γ₀₁ Γ₁₂ H₀₁ H₁₂ μ₀₁ μ₁₂).app X =
      H₁₂.map (μ₀₁.app X) ≫ μ₁₂.app (Γ₀₁.functor.obj X) := by
  simp only [relativeOriginalCoefficientComp, NatTrans.comp_app,
    whiskerLeft_app, whiskerRight_app, Functor.associator_hom_app,
    Functor.associator_inv_app, Category.id_comp, Category.comp_id, Category.assoc]

variable {A₀ : Type uA₀} [Category.{vA₀} A₀]
  {A₁ : Type uA₁} [Category.{vA₁} A₁]
  {W_A₀ : MorphismProperty A₀} {W_A₁ : MorphismProperty A₁}
  [L₀.IsLocalization W₀] [L₁.IsLocalization W₁] [L₂.IsLocalization W₂]
  {RF₀ : D₀ ⥤ E₀} {RF₁ : D₁ ⥤ E₁} {RF₂ : D₂ ⥤ E₂}
  (α₀ : T₀ ⟶ L₀ ⋙ RF₀) [RF₀.IsRightDerivedFunctor α₀ W₀]
  (α₁ : T₁ ⟶ L₁ ⋙ RF₁) [RF₁.IsRightDerivedFunctor α₁ W₁]
  (α₂ : T₂ ⟶ L₂ ⋙ RF₂) [RF₂.IsRightDerivedFunctor α₂ W₂]
  (Φ₀ : LocalizerMorphism W_A₀ W₀) [Φ₀.IsRightDerivabilityStructure] (h₀ : Φ₀.Derives T₀)
  (Φ₁ : LocalizerMorphism W_A₁ W₁) [Φ₁.IsRightDerivabilityStructure] (h₁ : Φ₁.Derives T₁)

/-- **The two actual relative derived maps have a typed ordered composite.**
Apply $H_{12}$ to the first map, then the second map at $B_{01}$.
The source is $H_{12}\circ H_{01}\circ RF_0$ and the target is $RF_2\circ B_{12}\circ B_{01}$;
native associators retain these endpoints.

Source: derived here. -/
def relativeRightDerivedComposite : RF₀ ⋙ (H₀₁ ⋙ H₁₂) ⟶ (B₀₁ ⋙ B₁₂) ⋙ RF₂ :=
  (Functor.associator RF₀ H₀₁ H₁₂).inv ≫
    whiskerRight (relativeRightDerivedMap Γ₀₁ L₀ L₁ B₀₁ ω₀₁ H₀₁ α₁ μ₀₁ Φ₀ h₀ α₀) H₁₂ ≫
      (Functor.associator B₀₁ RF₁ H₁₂).hom ≫
        whiskerLeft B₀₁ (relativeRightDerivedMap Γ₁₂ L₁ L₂ B₁₂ ω₁₂ H₁₂ α₂ μ₁₂ Φ₁ h₁ α₁) ≫
          (Functor.associator B₀₁ B₁₂ RF₂).inv

/-- **The ordered derived composite has the original two relative component maps.**
For $Y\in D_0$, it is $\delta_{12,B_{01}Y}\circ H_{12}(\delta_{01,Y})$.
No comparison is replaced by an expected or independently chosen isomorphism.

Source: derived here. -/
theorem relativeRightDerivedComposite_app (Y : D₀) :
    (relativeRightDerivedComposite Γ₀₁ Γ₁₂ L₀ L₁ L₂ B₀₁ B₁₂ ω₀₁ ω₁₂ H₀₁ H₁₂
      μ₀₁ μ₁₂ α₀ α₁ α₂ Φ₀ h₀ Φ₁ h₁).app Y =
      H₁₂.map ((relativeRightDerivedMap Γ₀₁ L₀ L₁ B₀₁ ω₀₁ H₀₁
        α₁ μ₀₁ Φ₀ h₀ α₀).app Y) ≫
        (relativeRightDerivedMap Γ₁₂ L₁ L₂ B₁₂ ω₁₂ H₁₂ α₂ μ₁₂ Φ₁ h₁ α₁).app (B₀₁.obj Y) := by
  simp only [relativeRightDerivedComposite, NatTrans.comp_app,
    whiskerLeft_app, whiskerRight_app, Functor.associator_hom_app,
    Functor.associator_inv_app, Category.id_comp, Category.comp_id, Category.assoc]

/-- **Relative original-unit descent respects composition across localizers and readers.**
The map attached to $\omega_{02},\mu_{02}$ equals the ordered composite
of the two actual relative maps. Naturality of the second map at the inverse
first localization square and the two original-unit equations prove the law.
The result uses no weak-map preservation or comparison-isomorphism premise.

Source: derived here. -/
theorem relativeRightDerivedMap_comp :
    relativeRightDerivedMap (Γ₀₁.comp Γ₁₂) L₀ L₂ (B₀₁ ⋙ B₁₂)
        (relativeLocalizationSquareComp Γ₀₁ Γ₁₂ L₀ L₁ L₂ B₀₁ B₁₂ ω₀₁ ω₁₂)
        (H₀₁ ⋙ H₁₂) α₂ (relativeOriginalCoefficientComp Γ₀₁ Γ₁₂ H₀₁ H₁₂ μ₀₁ μ₁₂)
        Φ₀ h₀ α₀ =
      relativeRightDerivedComposite Γ₀₁ Γ₁₂ L₀ L₁ L₂ B₀₁ B₁₂ ω₀₁ ω₁₂ H₀₁ H₁₂
        μ₀₁ μ₁₂ α₀ α₁ α₂ Φ₀ h₀ Φ₁ h₁ := by
  letI : (RF₀ ⋙ (H₀₁ ⋙ H₁₂)).IsRightDerivedFunctor
      (whiskerRight α₀ (H₀₁ ⋙ H₁₂) ≫ (Functor.associator L₀ RF₀ (H₀₁ ⋙ H₁₂)).hom) W₀ :=
    isRightDerivedFunctor_original_postreader
      (L := L₀) (H := H₀₁ ⋙ H₁₂) (Φ := Φ₀) (h := h₀) (α := α₀)
  apply (RF₀ ⋙ (H₀₁ ⋙ H₁₂)).rightDerived_ext
    (whiskerRight α₀ (H₀₁ ⋙ H₁₂) ≫ (Functor.associator L₀ RF₀ (H₀₁ ⋙ H₁₂)).hom) W₀
    ((B₀₁ ⋙ B₁₂) ⋙ RF₂)
  ext X
  simp only [NatTrans.comp_app, whiskerLeft_app, whiskerRight_app,
    Functor.associator_hom_app, Category.comp_id]
  rw [relativeRightDerivedComposite_app]
  symm
  let δ₀₁ := relativeRightDerivedMap Γ₀₁ L₀ L₁ B₀₁ ω₀₁ H₀₁ α₁ μ₀₁ Φ₀ h₀ α₀
  let δ₁₂ := relativeRightDerivedMap Γ₁₂ L₁ L₂ B₁₂ ω₁₂ H₁₂ α₂ μ₁₂ Φ₁ h₁ α₁
  let δ₀₂ := relativeRightDerivedMap (Γ₀₁.comp Γ₁₂) L₀ L₂ (B₀₁ ⋙ B₁₂)
    (relativeLocalizationSquareComp Γ₀₁ Γ₁₂ L₀ L₁ L₂ B₀₁ B₁₂ ω₀₁ ω₁₂) (H₀₁ ⋙ H₁₂) α₂
    (relativeOriginalCoefficientComp Γ₀₁ Γ₁₂ H₀₁ H₁₂ μ₀₁ μ₁₂) Φ₀ h₀ α₀
  change H₁₂.map (H₀₁.map (α₀.app X)) ≫
      (H₁₂.map (δ₀₁.app (L₀.obj X)) ≫ δ₁₂.app (B₀₁.obj (L₀.obj X))) =
    H₁₂.map (H₀₁.map (α₀.app X)) ≫ δ₀₂.app (L₀.obj X)
  calc
    _ = H₁₂.map (μ₀₁.app X ≫ α₁.app (Γ₀₁.functor.obj X) ≫ RF₁.map (ω₀₁.inv.app X)) ≫
        δ₁₂.app (B₀₁.obj (L₀.obj X)) := by
      simpa only [H₁₂.map_comp, Category.assoc] using congrArg
        (fun f => H₁₂.map f ≫ δ₁₂.app (B₀₁.obj (L₀.obj X)))
        (relativeRightDerivedMap_original_unit Γ₀₁ L₀ L₁ B₀₁ ω₀₁ H₀₁ α₁ μ₀₁ Φ₀ h₀ α₀ X)
    _ = H₁₂.map (μ₀₁.app X) ≫ H₁₂.map (α₁.app (Γ₀₁.functor.obj X)) ≫
        (H₁₂.map (RF₁.map (ω₀₁.inv.app X)) ≫ δ₁₂.app (B₀₁.obj (L₀.obj X))) := by
      simp only [H₁₂.map_comp, Category.assoc]
    _ = H₁₂.map (μ₀₁.app X) ≫ H₁₂.map (α₁.app (Γ₀₁.functor.obj X)) ≫
        (δ₁₂.app (L₁.obj (Γ₀₁.functor.obj X)) ≫ RF₂.map (B₁₂.map (ω₀₁.inv.app X))) :=
      congrArg (fun f => H₁₂.map (μ₀₁.app X) ≫
        H₁₂.map (α₁.app (Γ₀₁.functor.obj X)) ≫ f) (δ₁₂.naturality (ω₀₁.inv.app X))
    _ = H₁₂.map (μ₀₁.app X) ≫
        (μ₁₂.app (Γ₀₁.functor.obj X) ≫ α₂.app (Γ₁₂.functor.obj (Γ₀₁.functor.obj X)) ≫
          RF₂.map (ω₁₂.inv.app (Γ₀₁.functor.obj X))) ≫ RF₂.map (B₁₂.map (ω₀₁.inv.app X)) := by
      simpa only [Category.assoc] using congrArg
        (fun f => H₁₂.map (μ₀₁.app X) ≫ f ≫ RF₂.map (B₁₂.map (ω₀₁.inv.app X)))
        (relativeRightDerivedMap_original_unit Γ₁₂ L₁ L₂ B₁₂ ω₁₂ H₁₂ α₂ μ₁₂ Φ₁ h₁ α₁
          (Γ₀₁.functor.obj X))
    _ = _ := by
      simpa only [relativeOriginalCoefficientComp_app,
        relativeLocalizationSquareComp_inv_app, Functor.comp_map,
        LocalizerMorphism.comp_functor, RF₂.map_comp, Category.assoc] using
        (relativeRightDerivedMap_original_unit (Γ₀₁.comp Γ₁₂) L₀ L₂ (B₀₁ ⋙ B₁₂)
          (relativeLocalizationSquareComp Γ₀₁ Γ₁₂ L₀ L₁ L₂ B₀₁ B₁₂ ω₀₁ ω₁₂)
          (H₀₁ ⋙ H₁₂) α₂ (relativeOriginalCoefficientComp Γ₀₁ Γ₁₂ H₀₁ H₁₂ μ₀₁ μ₁₂)
          Φ₀ h₀ α₀ X).symm

end CategoryTheory.Functor
