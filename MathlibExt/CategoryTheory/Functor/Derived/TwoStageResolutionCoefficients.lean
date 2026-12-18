/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Functor.Derived.TwoStageResolutionChoices
public import MathlibExt.CategoryTheory.Functor.Derived.CompositionCoefficientNaturality
public import MathlibExt.CategoryTheory.Functor.Derived.ResolutionChoiceCoefficientNaturality
public import Mathlib.CategoryTheory.NatIso

/-!
# Native coefficient maps in the actual two-stage resolution model

For two derived-composition families, let $d,d'$ be the actual forward
two-stage resolution comparisons. A native transformation
$\rho:R_{23}R_{12}\to R'_{23}R'_{12}$ gives the model coefficient map
$d'^{-1}\rho d$. Structural derivability earns the inverse. Identity and
ordered composition are inherited from the original native transformations.

Source coefficients $p_{12},p_{23}$ give the particular native transformation
$\rho=r_{12}*r_{23}$. The published comparison coefficient square and the
existing forward-resolution coefficient square show that the original model
map respects these coefficients. Source coefficient isomorphisms give an
earned two-stage model isomorphism, not an expected transport premise.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Functor

universe u₁ v₁ u₂ v₂ u₃ v₃ w₁ z₁ w₂ z₂ w₃ z₃ uA vA uB vB

namespace CategoryTheory.Functor

variable {C₁ : Type u₁} [Category.{v₁} C₁]
  {C₂ : Type u₂} [Category.{v₂} C₂] {C₃ : Type u₃} [Category.{v₃} C₃]
  {D₁ : Type w₁} [Category.{z₁} D₁]
  {D₂ : Type w₂} [Category.{z₂} D₂] {D₃ : Type w₃} [Category.{z₃} D₃]
  {A : Type uA} [Category.{vA} A] {B : Type uB} [Category.{vB} B]
  {F₁₂ F₁₂' : C₁ ⥤ C₂} {F₂₃ F₂₃' : C₂ ⥤ C₃}
  (L₁ : C₁ ⥤ D₁) (L₂ : C₂ ⥤ D₂) (L₃ : C₃ ⥤ D₃)
  (W₁ : MorphismProperty C₁) [L₁.IsLocalization W₁]
  (W₂ : MorphismProperty C₂) [L₂.IsLocalization W₂]
  [(F₁₂ ⋙ L₂).HasRightDerivedFunctor W₁] [(F₁₂' ⋙ L₂).HasRightDerivedFunctor W₁]
  [(F₂₃ ⋙ L₃).HasRightDerivedFunctor W₂] [(F₂₃' ⋙ L₃).HasRightDerivedFunctor W₂]
  {W_A : MorphismProperty A} {W_B : MorphismProperty B}
  (Φ : LocalizerMorphism W_A W₁) [Φ.IsRightDerivabilityStructure]
  (Ψ : LocalizerMorphism W_B W₂) [Ψ.IsRightDerivabilityStructure]
  (h₁₂ : Φ.Derives (F₁₂ ⋙ L₂)) (h₁₂' : Φ.Derives (F₁₂' ⋙ L₂))
  (h₂₃ : Ψ.Derives (F₂₃ ⋙ L₃)) (h₂₃' : Ψ.Derives (F₂₃' ⋙ L₃))

/-- **The actual native composite coefficient maps the two-stage resolution models.**
For specified adapted pairs $(u,v),(u',v')$ over $K$ and a native transformation
$\rho:R_{23}R_{12}\to R'_{23}R'_{12}$, the map is
$\mathcal C(\rho)=d_{u',v'}'^{-1}\circ\rho_{L_1K}\circ d_{u,v}$.
The actual forward model maps and structural inverse determine every endpoint.

Source: derived here. -/
def totalRightDerivedTwoStageCoefficientTransport
    (ρ : ((F₁₂ ⋙ L₂).totalRightDerived L₁ W₁) ⋙ ((F₂₃ ⋙ L₃).totalRightDerived L₂ W₂) ⟶
      ((F₁₂' ⋙ L₂).totalRightDerived L₁ W₁) ⋙ ((F₂₃' ⋙ L₃).totalRightDerived L₂ W₂))
    (I I' : A) (J J' : B) {K : C₁}
    (u : K ⟶ Φ.functor.obj I) (hu : W₁ u)
    (u' : K ⟶ Φ.functor.obj I') (hu' : W₁ u')
    (v : F₁₂.obj (Φ.functor.obj I) ⟶ Ψ.functor.obj J) (hv : W₂ v)
    (v' : F₁₂'.obj (Φ.functor.obj I') ⟶ Ψ.functor.obj J') (hv' : W₂ v') :
    L₃.obj (F₂₃.obj (Ψ.functor.obj J)) ⟶ L₃.obj (F₂₃'.obj (Ψ.functor.obj J')) := by
  let d := totalRightDerivedTwoStageResolutionComparison L₁ L₂ L₃ W₁ W₂ u hu v hv
  let d' := totalRightDerivedTwoStageResolutionComparison L₁ L₂ L₃ W₁ W₂ u' hu' v' hv'
  letI : IsIso d := isIso_totalRightDerivedTwoStageResolutionComparison
    L₁ L₂ L₃ W₁ W₂ Φ Ψ h₁₂ h₂₃ I J u hu v hv
  letI : IsIso d' := isIso_totalRightDerivedTwoStageResolutionComparison
    L₁ L₂ L₃ W₁ W₂ Φ Ψ h₁₂' h₂₃' I' J' u' hu' v' hv'
  exact (asIso d).hom ≫ ρ.app (L₁.obj K) ≫ (asIso d').inv

/-- **Identity native coefficients give identity on the original two-stage model.**
For the same family and pair, $\mathcal C(1)=1$.
The original forward comparison cancels with its earned inverse.

Source: derived here. -/
theorem totalRightDerivedTwoStageCoefficientTransport_id
    (I : A) (J : B) {K : C₁} (u : K ⟶ Φ.functor.obj I) (hu : W₁ u)
    (v : F₁₂.obj (Φ.functor.obj I) ⟶ Ψ.functor.obj J) (hv : W₂ v) :
    totalRightDerivedTwoStageCoefficientTransport L₁ L₂ L₃ W₁ W₂ Φ Ψ
      h₁₂ h₁₂ h₂₃ h₂₃ (𝟙 _) I I J J u hu u hu v hv v hv = 𝟙 _ := by
  let d := totalRightDerivedTwoStageResolutionComparison L₁ L₂ L₃ W₁ W₂ u hu v hv
  letI : IsIso d := isIso_totalRightDerivedTwoStageResolutionComparison
    L₁ L₂ L₃ W₁ W₂ Φ Ψ h₁₂ h₂₃ I J u hu v hv
  change d ≫ 𝟙 _ ≫ inv d = 𝟙 _
  rw [Category.id_comp, IsIso.hom_inv_id]

/-- **An actual native composite isomorphism gives the earned model coefficient isomorphism.**
For $\rho:R_{23}R_{12}\cong R'_{23}R'_{12}$, the map
$d'^{-1}\rho_{L_1K}d$ is an isomorphism between the original outer models.
All three factors are actual isomorphisms; no model-transport outcome is a premise.

Source: derived here. -/
def totalRightDerivedTwoStageCoefficientIso
    (ρ : ((F₁₂ ⋙ L₂).totalRightDerived L₁ W₁) ⋙ ((F₂₃ ⋙ L₃).totalRightDerived L₂ W₂) ≅
      ((F₁₂' ⋙ L₂).totalRightDerived L₁ W₁) ⋙ ((F₂₃' ⋙ L₃).totalRightDerived L₂ W₂))
    (I I' : A) (J J' : B) {K : C₁}
    (u : K ⟶ Φ.functor.obj I) (hu : W₁ u)
    (u' : K ⟶ Φ.functor.obj I') (hu' : W₁ u')
    (v : F₁₂.obj (Φ.functor.obj I) ⟶ Ψ.functor.obj J) (hv : W₂ v)
    (v' : F₁₂'.obj (Φ.functor.obj I') ⟶ Ψ.functor.obj J') (hv' : W₂ v') :
    L₃.obj (F₂₃.obj (Ψ.functor.obj J)) ≅ L₃.obj (F₂₃'.obj (Ψ.functor.obj J')) := by
  let d := totalRightDerivedTwoStageResolutionComparison L₁ L₂ L₃ W₁ W₂ u hu v hv
  let d' := totalRightDerivedTwoStageResolutionComparison L₁ L₂ L₃ W₁ W₂ u' hu' v' hv'
  letI : IsIso d := isIso_totalRightDerivedTwoStageResolutionComparison
    L₁ L₂ L₃ W₁ W₂ Φ Ψ h₁₂ h₂₃ I J u hu v hv
  letI : IsIso d' := isIso_totalRightDerivedTwoStageResolutionComparison
    L₁ L₂ L₃ W₁ W₂ Φ Ψ h₁₂' h₂₃' I' J' u' hu' v' hv'
  exact asIso d ≪≫ ρ.app (L₁.obj K) ≪≫ (asIso d').symm

/-- **The model coefficient isomorphism has its actual native transport as hom.**
For the given native isomorphism $\rho$, its earned model isomorphism has hom
$\mathcal C(\rho_{\rm hom})$. This preserves the original coefficient transformation.

Source: derived here. -/
theorem totalRightDerivedTwoStageCoefficientIso_hom
    (ρ : ((F₁₂ ⋙ L₂).totalRightDerived L₁ W₁) ⋙ ((F₂₃ ⋙ L₃).totalRightDerived L₂ W₂) ≅
      ((F₁₂' ⋙ L₂).totalRightDerived L₁ W₁) ⋙ ((F₂₃' ⋙ L₃).totalRightDerived L₂ W₂))
    (I I' : A) (J J' : B) {K : C₁}
    (u : K ⟶ Φ.functor.obj I) (hu : W₁ u)
    (u' : K ⟶ Φ.functor.obj I') (hu' : W₁ u')
    (v : F₁₂.obj (Φ.functor.obj I) ⟶ Ψ.functor.obj J) (hv : W₂ v)
    (v' : F₁₂'.obj (Φ.functor.obj I') ⟶ Ψ.functor.obj J') (hv' : W₂ v') :
    (totalRightDerivedTwoStageCoefficientIso L₁ L₂ L₃ W₁ W₂ Φ Ψ
      h₁₂ h₁₂' h₂₃ h₂₃' ρ I I' J J' u hu u' hu' v hv v' hv').hom =
      totalRightDerivedTwoStageCoefficientTransport L₁ L₂ L₃ W₁ W₂ Φ Ψ
        h₁₂ h₁₂' h₂₃ h₂₃' ρ.hom I I' J J' u hu u' hu' v hv v' hv' := by
  simp only [totalRightDerivedTwoStageCoefficientIso,
    totalRightDerivedTwoStageCoefficientTransport, Iso.trans_hom, Iso.symm_hom,
    asIso_hom, asIso_inv, Category.assoc]

/-- **Source coefficient isomorphisms give the canonical two-stage model isomorphism.**
For $p_{12}:F_{12}\cong F'_{12}$ and $p_{23}:F_{23}\cong F'_{23}$, native
right derived isomorphism transport gives $r_{12},r_{23}$.
The earned model isomorphism is $d'^{-1}(r_{12}*r_{23})_{L_1K}d$.
Thus the composite coefficient isomorphism is constructed from the original
source coefficients, not supplied as an expected target outcome.

Source: derived here. -/
def totalRightDerivedTwoStageCanonicalCoefficientIso
    (p₁₂ : F₁₂ ≅ F₁₂') (p₂₃ : F₂₃ ≅ F₂₃')
    (I I' : A) (J J' : B) {K : C₁}
    (u : K ⟶ Φ.functor.obj I) (hu : W₁ u)
    (u' : K ⟶ Φ.functor.obj I') (hu' : W₁ u')
    (v : F₁₂.obj (Φ.functor.obj I) ⟶ Ψ.functor.obj J) (hv : W₂ v)
    (v' : F₁₂'.obj (Φ.functor.obj I') ⟶ Ψ.functor.obj J') (hv' : W₂ v') :
    L₃.obj (F₂₃.obj (Ψ.functor.obj J)) ≅ L₃.obj (F₂₃'.obj (Ψ.functor.obj J')) :=
  totalRightDerivedTwoStageCoefficientIso L₁ L₂ L₃ W₁ W₂ Φ Ψ h₁₂ h₁₂' h₂₃ h₂₃'
    (NatIso.hcomp
      (rightDerivedNatIso ((F₁₂ ⋙ L₂).totalRightDerived L₁ W₁)
        ((F₁₂' ⋙ L₂).totalRightDerived L₁ W₁)
        ((F₁₂ ⋙ L₂).totalRightDerivedUnit L₁ W₁)
        ((F₁₂' ⋙ L₂).totalRightDerivedUnit L₁ W₁) W₁ (Functor.isoWhiskerRight p₁₂ L₂))
      (rightDerivedNatIso ((F₂₃ ⋙ L₃).totalRightDerived L₂ W₂)
        ((F₂₃' ⋙ L₃).totalRightDerived L₂ W₂)
        ((F₂₃ ⋙ L₃).totalRightDerivedUnit L₂ W₂)
        ((F₂₃' ⋙ L₃).totalRightDerivedUnit L₂ W₂) W₂ (Functor.isoWhiskerRight p₂₃ L₃)))
    I I' J J' u hu u' hu' v hv v' hv'

variable {F₁₂'' : C₁ ⥤ C₂} {F₂₃'' : C₂ ⥤ C₃}
  [(F₁₂'' ⋙ L₂).HasRightDerivedFunctor W₁] [(F₂₃'' ⋙ L₃).HasRightDerivedFunctor W₂]
  (h₁₂'' : Φ.Derives (F₁₂'' ⋙ L₂)) (h₂₃'' : Ψ.Derives (F₂₃'' ⋙ L₃))

/-- **Ordered native coefficient composition gives ordered original model composition.**
For three actual families and pairs, $\mathcal C(\sigma)\circ\mathcal C(\rho)
=\mathcal C(\sigma\circ\rho)$. The middle structural model map cancels
with its earned inverse; the native transformation components remain in their original order.

Source: derived here. -/
theorem totalRightDerivedTwoStageCoefficientTransport_comp
    (ρ : ((F₁₂ ⋙ L₂).totalRightDerived L₁ W₁) ⋙ ((F₂₃ ⋙ L₃).totalRightDerived L₂ W₂) ⟶
      ((F₁₂' ⋙ L₂).totalRightDerived L₁ W₁) ⋙ ((F₂₃' ⋙ L₃).totalRightDerived L₂ W₂))
    (σ : ((F₁₂' ⋙ L₂).totalRightDerived L₁ W₁) ⋙ ((F₂₃' ⋙ L₃).totalRightDerived L₂ W₂) ⟶
      ((F₁₂'' ⋙ L₂).totalRightDerived L₁ W₁) ⋙ ((F₂₃'' ⋙ L₃).totalRightDerived L₂ W₂))
    (I I' I'' : A) (J J' J'' : B) {K : C₁}
    (u : K ⟶ Φ.functor.obj I) (hu : W₁ u)
    (u' : K ⟶ Φ.functor.obj I') (hu' : W₁ u')
    (u'' : K ⟶ Φ.functor.obj I'') (hu'' : W₁ u'')
    (v : F₁₂.obj (Φ.functor.obj I) ⟶ Ψ.functor.obj J) (hv : W₂ v)
    (v' : F₁₂'.obj (Φ.functor.obj I') ⟶ Ψ.functor.obj J') (hv' : W₂ v')
    (v'' : F₁₂''.obj (Φ.functor.obj I'') ⟶ Ψ.functor.obj J'') (hv'' : W₂ v'') :
    totalRightDerivedTwoStageCoefficientTransport L₁ L₂ L₃ W₁ W₂ Φ Ψ
        h₁₂ h₁₂' h₂₃ h₂₃' ρ I I' J J' u hu u' hu' v hv v' hv' ≫
      totalRightDerivedTwoStageCoefficientTransport L₁ L₂ L₃ W₁ W₂ Φ Ψ
        h₁₂' h₁₂'' h₂₃' h₂₃'' σ I' I'' J' J'' u' hu' u'' hu'' v' hv' v'' hv'' =
      totalRightDerivedTwoStageCoefficientTransport L₁ L₂ L₃ W₁ W₂ Φ Ψ
        h₁₂ h₁₂'' h₂₃ h₂₃'' (ρ ≫ σ) I I'' J J'' u hu u'' hu'' v hv v'' hv'' := by
  let d := totalRightDerivedTwoStageResolutionComparison L₁ L₂ L₃ W₁ W₂ u hu v hv
  let d' := totalRightDerivedTwoStageResolutionComparison L₁ L₂ L₃ W₁ W₂ u' hu' v' hv'
  let d'' := totalRightDerivedTwoStageResolutionComparison L₁ L₂ L₃ W₁ W₂ u'' hu'' v'' hv''
  letI : IsIso d' := isIso_totalRightDerivedTwoStageResolutionComparison
    L₁ L₂ L₃ W₁ W₂ Φ Ψ h₁₂' h₂₃' I' J' u' hu' v' hv'
  letI : IsIso d'' := isIso_totalRightDerivedTwoStageResolutionComparison
    L₁ L₂ L₃ W₁ W₂ Φ Ψ h₁₂'' h₂₃'' I'' J'' u'' hu'' v'' hv''
  change (d ≫ ρ.app (L₁.obj K) ≫ inv d') ≫
    (d' ≫ σ.app (L₁.obj K) ≫ inv d'') =
    d ≫ (ρ.app (L₁.obj K) ≫ σ.app (L₁.obj K)) ≫ inv d''
  simp only [Category.assoc, IsIso.inv_hom_id_assoc, Category.id_comp]

variable {F₁₃ F₁₃' : C₁ ⥤ C₃}
  [(F₁₃ ⋙ L₃).HasRightDerivedFunctor W₁] [(F₁₃' ⋙ L₃).HasRightDerivedFunctor W₁]
  (h₁₃ : Φ.Derives (F₁₃ ⋙ L₃)) (h₁₃' : Φ.Derives (F₁₃' ⋙ L₃))
  (e : F₁₂ ⋙ F₂₃ ≅ F₁₃) (e' : F₁₂' ⋙ F₂₃' ≅ F₁₃')

/-- **The original composition-model map respects the canonical source coefficients.**
Let $p_{12},p_{23}$ be original coefficient maps and
$p_{13}=e'\circ(p_{12}*p_{23})\circ e^{-1}$. Their native derived maps give
$\rho=r_{12}*r_{23}$. For a shared first replacement $u$ and the two actual
second replacements, $m_{v'}'\circ L_3((p_{13})_{\Phi(I)})
=\mathcal C(\rho)\circ m_v$.
The published native comparison and original forward-resolution coefficient
squares prove this, without assuming a model-naturality outcome.

Source: derived here. -/
theorem totalRightDerivedCompositionModelMap_coefficient_naturality
    (p₁₂ : F₁₂ ⟶ F₁₂') (p₂₃ : F₂₃ ⟶ F₂₃')
    (I : A) (J J' : B) {K : C₁} (u : K ⟶ Φ.functor.obj I) (hu : W₁ u)
    (v : F₁₂.obj (Φ.functor.obj I) ⟶ Ψ.functor.obj J) (hv : W₂ v)
    (v' : F₁₂'.obj (Φ.functor.obj I) ⟶ Ψ.functor.obj J') (hv' : W₂ v') :
    let r₁₂ := rightDerivedNatTrans ((F₁₂ ⋙ L₂).totalRightDerived L₁ W₁)
      ((F₁₂' ⋙ L₂).totalRightDerived L₁ W₁)
      ((F₁₂ ⋙ L₂).totalRightDerivedUnit L₁ W₁)
      ((F₁₂' ⋙ L₂).totalRightDerivedUnit L₁ W₁) W₁ (whiskerRight p₁₂ L₂)
    let r₂₃ := rightDerivedNatTrans ((F₂₃ ⋙ L₃).totalRightDerived L₂ W₂)
      ((F₂₃' ⋙ L₃).totalRightDerived L₂ W₂)
      ((F₂₃ ⋙ L₃).totalRightDerivedUnit L₂ W₂)
      ((F₂₃' ⋙ L₃).totalRightDerivedUnit L₂ W₂) W₂ (whiskerRight p₂₃ L₃)
    L₃.map ((e.inv ≫ (p₁₂ ◫ p₂₃) ≫ e'.hom).app (Φ.functor.obj I)) ≫
        totalRightDerivedCompositionModelMap L₃ e' v' =
      totalRightDerivedCompositionModelMap L₃ e v ≫
        totalRightDerivedTwoStageCoefficientTransport L₁ L₂ L₃ W₁ W₂ Φ Ψ
          h₁₂ h₁₂' h₂₃ h₂₃' (r₁₂ ◫ r₂₃) I I J J' u hu u hu v hv v' hv' := by
  let c := totalRightDerivedResolutionComparison (F₁₃ ⋙ L₃) L₁ W₁ u hu
  let c' := totalRightDerivedResolutionComparison (F₁₃' ⋙ L₃) L₁ W₁ u hu
  let d := totalRightDerivedTwoStageResolutionComparison L₁ L₂ L₃ W₁ W₂ u hu v hv
  let d' := totalRightDerivedTwoStageResolutionComparison L₁ L₂ L₃ W₁ W₂ u hu v' hv'
  letI : IsIso d' := isIso_totalRightDerivedTwoStageResolutionComparison
    L₁ L₂ L₃ W₁ W₂ Φ Ψ h₁₂' h₂₃' I J' u hu v' hv'
  let κ := natTransOfIsRightDerivedFunctorComp e L₁ L₂ L₃ W₁
    ((F₁₂ ⋙ L₂).totalRightDerivedUnit L₁ W₁)
    ((F₂₃ ⋙ L₃).totalRightDerivedUnit L₂ W₂)
    ((F₁₃ ⋙ L₃).totalRightDerivedUnit L₁ W₁)
  let κ' := natTransOfIsRightDerivedFunctorComp e' L₁ L₂ L₃ W₁
    ((F₁₂' ⋙ L₂).totalRightDerivedUnit L₁ W₁)
    ((F₂₃' ⋙ L₃).totalRightDerivedUnit L₂ W₂)
    ((F₁₃' ⋙ L₃).totalRightDerivedUnit L₁ W₁)
  let p₁₃ := e.inv ≫ (p₁₂ ◫ p₂₃) ≫ e'.hom
  let r₁₂ := rightDerivedNatTrans ((F₁₂ ⋙ L₂).totalRightDerived L₁ W₁)
    ((F₁₂' ⋙ L₂).totalRightDerived L₁ W₁)
    ((F₁₂ ⋙ L₂).totalRightDerivedUnit L₁ W₁)
    ((F₁₂' ⋙ L₂).totalRightDerivedUnit L₁ W₁) W₁ (whiskerRight p₁₂ L₂)
  let r₂₃ := rightDerivedNatTrans ((F₂₃ ⋙ L₃).totalRightDerived L₂ W₂)
    ((F₂₃' ⋙ L₃).totalRightDerived L₂ W₂)
    ((F₂₃ ⋙ L₃).totalRightDerivedUnit L₂ W₂)
    ((F₂₃' ⋙ L₃).totalRightDerivedUnit L₂ W₂) W₂ (whiskerRight p₂₃ L₃)
  let r₁₃ := rightDerivedNatTrans ((F₁₃ ⋙ L₃).totalRightDerived L₁ W₁)
    ((F₁₃' ⋙ L₃).totalRightDerived L₁ W₁)
    ((F₁₃ ⋙ L₃).totalRightDerivedUnit L₁ W₁)
    ((F₁₃' ⋙ L₃).totalRightDerivedUnit L₁ W₁) W₁ (whiskerRight p₁₃ L₃)
  have hc : L₃.map (p₁₃.app (Φ.functor.obj I)) ≫ c' = c ≫ r₁₃.app (L₁.obj K) :=
    totalRightDerivedResolutionComparison_coefficient_naturality
      (F₁₃ ⋙ L₃) (F₁₃' ⋙ L₃) L₁ (whiskerRight p₁₃ L₃) u hu
  have hk : κ.app (L₁.obj K) ≫ (r₁₂ ◫ r₂₃).app (L₁.obj K) =
      r₁₃.app (L₁.obj K) ≫ κ'.app (L₁.obj K) :=
    NatTrans.congr_app (nativeCompositionCoefficient_naturality L₁ L₂ L₃ W₁ e e'
      ((F₁₂ ⋙ L₂).totalRightDerivedUnit L₁ W₁)
      ((F₁₂' ⋙ L₂).totalRightDerivedUnit L₁ W₁)
      ((F₂₃ ⋙ L₃).totalRightDerivedUnit L₂ W₂)
      ((F₂₃' ⋙ L₃).totalRightDerivedUnit L₂ W₂)
      ((F₁₃ ⋙ L₃).totalRightDerivedUnit L₁ W₁)
      ((F₁₃' ⋙ L₃).totalRightDerivedUnit L₁ W₁) W₂ p₁₂ p₂₃) (L₁.obj K)
  have hm : c ≫ κ.app (L₁.obj K) = totalRightDerivedCompositionModelMap L₃ e v ≫ d := by
    simpa only [Category.assoc] using
      totalRightDerivedCompositionModelMap_comparison L₃ e L₁ L₂ W₁ W₂ u hu v hv
  have hm' : c' ≫ κ'.app (L₁.obj K) = totalRightDerivedCompositionModelMap L₃ e' v' ≫ d' := by
    simpa only [Category.assoc] using
      totalRightDerivedCompositionModelMap_comparison L₃ e' L₁ L₂ W₁ W₂ u hu v' hv'
  change L₃.map (p₁₃.app (Φ.functor.obj I)) ≫ totalRightDerivedCompositionModelMap L₃ e' v' =
    totalRightDerivedCompositionModelMap L₃ e v ≫
      (d ≫ (r₁₂ ◫ r₂₃).app (L₁.obj K) ≫ inv d')
  apply (cancel_mono d').mp
  calc
    _ = L₃.map (p₁₃.app (Φ.functor.obj I)) ≫
        (totalRightDerivedCompositionModelMap L₃ e' v' ≫ d') := Category.assoc _ _ _
    _ = L₃.map (p₁₃.app (Φ.functor.obj I)) ≫ (c' ≫ κ'.app (L₁.obj K)) :=
      congrArg (fun f => L₃.map (p₁₃.app (Φ.functor.obj I)) ≫ f) hm'.symm
    _ = (c ≫ r₁₃.app (L₁.obj K)) ≫ κ'.app (L₁.obj K) := by
      simpa only [Category.assoc] using congrArg (fun f => f ≫ κ'.app (L₁.obj K)) hc
    _ = c ≫ (κ.app (L₁.obj K) ≫ (r₁₂ ◫ r₂₃).app (L₁.obj K)) := by
      simpa only [Category.assoc] using congrArg (fun f => c ≫ f) hk.symm
    _ = (totalRightDerivedCompositionModelMap L₃ e v ≫ d) ≫
        (r₁₂ ◫ r₂₃).app (L₁.obj K) := by
      simpa only [Category.assoc] using congrArg
        (fun f => f ≫ (r₁₂ ◫ r₂₃).app (L₁.obj K)) hm
    _ = _ := by simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id]

/-- **The original model comparison respects the canonical coefficient isomorphisms.**
For source coefficient isomorphisms $p_{12},p_{23}$, put
$p_{13}=e'\circ(p_{12}*p_{23})\circ e^{-1}$ and let $\gamma$ be their
earned two-stage model isomorphism. For the shared first replacement,
$m_{v'}'\circ L_3((p_{13})_{\Phi(I)})=\gamma\circ m_v$.
The native right derived coefficients and actual structural model maps supply
every isomorphism in this square.

Source: derived here. -/
theorem totalRightDerivedCompositionModelMap_canonical_coefficient_iso_square
    (p₁₂ : F₁₂ ≅ F₁₂') (p₂₃ : F₂₃ ≅ F₂₃')
    (I : A) (J J' : B) {K : C₁} (u : K ⟶ Φ.functor.obj I) (hu : W₁ u)
    (v : F₁₂.obj (Φ.functor.obj I) ⟶ Ψ.functor.obj J) (hv : W₂ v)
    (v' : F₁₂'.obj (Φ.functor.obj I) ⟶ Ψ.functor.obj J') (hv' : W₂ v') :
    L₃.map ((e.symm ≪≫ NatIso.hcomp p₁₂ p₂₃ ≪≫ e').hom.app (Φ.functor.obj I)) ≫
        totalRightDerivedCompositionModelMap L₃ e' v' =
      totalRightDerivedCompositionModelMap L₃ e v ≫
        (totalRightDerivedTwoStageCanonicalCoefficientIso L₁ L₂ L₃ W₁ W₂ Φ Ψ
          h₁₂ h₁₂' h₂₃ h₂₃' p₁₂ p₂₃ I I J J' u hu u hu v hv v' hv').hom := by
  simpa only [totalRightDerivedTwoStageCanonicalCoefficientIso,
    totalRightDerivedTwoStageCoefficientIso_hom, rightDerivedNatIso_hom,
    Functor.isoWhiskerRight_hom, NatIso.hcomp_hom, Iso.trans_hom, Iso.symm_hom] using
    totalRightDerivedCompositionModelMap_coefficient_naturality
      L₁ L₂ L₃ W₁ W₂ Φ Ψ h₁₂ h₁₂' h₂₃ h₂₃' h₁₃ h₁₃' e e'
      p₁₂.hom p₂₃.hom I J J' u hu v hv v' hv'

end CategoryTheory.Functor
