/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Functor.Derived.TwoStageResolutionTransport
public import MathlibExt.CategoryTheory.Functor.Derived.FunctorialResolutionChoiceComparison

/-!
# Actual functorial original models for the native derived comparison

Let $S_1:C_1\to A$ and $S_2:C_2\to B$ be specified replacement functors,
with original augmentations $u_1:1\to\Phi S_1$ and $u_2:1\to\Psi S_2$
whose components belong to the original weak-equivalence classes.
The source model is $T_{13}\Phi S_1$ and the two-stage target model is
$T_{23}\Psi S_2F_{12}\Phi S_1$.

The original model map is a natural transformation between these functors.
Structural derivability earns a natural isomorphism from the two-stage model
to $R_{23}R_{12}L_1$. The published direct model isomorphism for $T_{13}$
then gives the actual native comparison rectangle. No new raw choice natural
isomorphism, adjunction or replacement existence is supplied here.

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
  {F₁₂ : C₁ ⥤ C₂} {F₂₃ : C₂ ⥤ C₃} {F₁₃ : C₁ ⥤ C₃}
  {W_A : MorphismProperty A} {W_B : MorphismProperty B}
  {W₁ : MorphismProperty C₁} {W₂ : MorphismProperty C₂}
  (Φ : LocalizerMorphism W_A W₁) (Ψ : LocalizerMorphism W_B W₂)
  (L₃ : C₃ ⥤ D₃) (e : F₁₂ ⋙ F₂₃ ≅ F₁₃)
  (S₁ : C₁ ⥤ A) (S₂ : C₂ ⥤ B) (u₂ : 𝟭 C₂ ⟶ S₂ ⋙ Ψ.functor)

/-- **Specified functorial replacements give the original composition-model transformation.**
Its component at $K$ is the original map $m_{(u_2)_{F_{12}\Phi S_1K}}$.
The transformation is $T_{13}\Phi S_1\to T_{23}\Psi S_2F_{12}\Phi S_1$;
original augmentation naturality, rather than a model-naturality premise, proves it.

Source: derived here. -/
def totalRightDerivedFunctorialCompositionModelMap :
    (S₁ ⋙ Φ.functor) ⋙ (F₁₃ ⋙ L₃) ⟶
      ((S₁ ⋙ Φ.functor) ⋙ F₁₂) ⋙ ((S₂ ⋙ Ψ.functor) ⋙ (F₂₃ ⋙ L₃)) where
  app K := totalRightDerivedCompositionModelMap L₃ e
    (u₂.app (F₁₂.obj (Φ.functor.obj (S₁.obj K))))
  naturality {K K'} f := by
    let g := Φ.functor.map (S₁.map f)
    let h := Ψ.functor.map (S₂.map (F₁₂.map g))
    have hs : u₂.app (F₁₂.obj (Φ.functor.obj (S₁.obj K))) ≫ h =
        F₁₂.map g ≫ u₂.app (F₁₂.obj (Φ.functor.obj (S₁.obj K'))) :=
      (u₂.naturality (F₁₂.map g)).symm
    exact (totalRightDerivedCompositionModelMap_naturality L₃ e
      (u₂.app (F₁₂.obj (Φ.functor.obj (S₁.obj K))))
      (u₂.app (F₁₂.obj (Φ.functor.obj (S₁.obj K')))) g h hs).symm

variable (L₁ : C₁ ⥤ D₁) (L₂ : C₂ ⥤ D₂)
  [L₁.IsLocalization W₁] [L₂.IsLocalization W₂]
  [(F₁₂ ⋙ L₂).HasRightDerivedFunctor W₁]
  [(F₂₃ ⋙ L₃).HasRightDerivedFunctor W₂]

/-- **Actual replacement squares give naturality of the forward two-stage comparisons.**
For $u,u',v,v'$ with $g\circ u=u'\circ f$ and $h\circ v=v'\circ F_{12}(g)$,
$$
d_{u',v'}\circ T_{23}(h)=R_{23}R_{12}(L_1f)\circ d_{u,v}.
$$
The two published single-functor resolution-comparison squares prove this;
no isomorphism or lift of $f$ is required beyond the displayed actual squares.

Source: derived here. -/
theorem totalRightDerivedTwoStageResolutionComparison_naturality
    {K K' I I' : C₁} {J J' : C₂}
    (u : K ⟶ I) (hu : W₁ u) (u' : K' ⟶ I') (hu' : W₁ u')
    (v : F₁₂.obj I ⟶ J) (hv : W₂ v) (v' : F₁₂.obj I' ⟶ J') (hv' : W₂ v')
    (f : K ⟶ K') (g : I ⟶ I') (h : J ⟶ J')
    (hs₁ : u ≫ g = f ≫ u') (hs₂ : v ≫ h = F₁₂.map g ≫ v') :
    (F₂₃ ⋙ L₃).map h ≫
        totalRightDerivedTwoStageResolutionComparison L₁ L₂ L₃ W₁ W₂ u' hu' v' hv' =
      totalRightDerivedTwoStageResolutionComparison L₁ L₂ L₃ W₁ W₂ u hu v hv ≫
        (((F₁₂ ⋙ L₂).totalRightDerived L₁ W₁) ⋙
          ((F₂₃ ⋙ L₃).totalRightDerived L₂ W₂)).map (L₁.map f) := by
  let R₁₂ := (F₁₂ ⋙ L₂).totalRightDerived L₁ W₁
  let R₂₃ := (F₂₃ ⋙ L₃).totalRightDerived L₂ W₂
  let c := totalRightDerivedResolutionComparison (F₁₂ ⋙ L₂) L₁ W₁ u hu
  let c' := totalRightDerivedResolutionComparison (F₁₂ ⋙ L₂) L₁ W₁ u' hu'
  let d := totalRightDerivedResolutionComparison (F₂₃ ⋙ L₃) L₂ W₂ v hv
  let d' := totalRightDerivedResolutionComparison (F₂₃ ⋙ L₃) L₂ W₂ v' hv'
  have h₁ := totalRightDerivedResolutionComparison_naturality
    (F₁₂ ⋙ L₂) L₁ W₁ u hu u' hu' f g hs₁
  have h₂ := totalRightDerivedResolutionComparison_naturality
    (F₂₃ ⋙ L₃) L₂ W₂ v hv v' hv' (F₁₂.map g) h hs₂
  change (F₂₃ ⋙ L₃).map h ≫ (d' ≫ R₂₃.map c') =
    (d ≫ R₂₃.map c) ≫ R₂₃.map (R₁₂.map (L₁.map f))
  calc
    _ = ((F₂₃ ⋙ L₃).map h ≫ d') ≫ R₂₃.map c' := (Category.assoc _ _ _).symm
    _ = (d ≫ R₂₃.map ((F₁₂ ⋙ L₂).map g)) ≫ R₂₃.map c' :=
      congrArg (fun k => k ≫ R₂₃.map c') h₂
    _ = d ≫ R₂₃.map ((F₁₂ ⋙ L₂).map g ≫ c') := by
      simpa only [Category.assoc] using congrArg (fun k => d ≫ k)
        ((R₂₃.map_comp _ _).symm)
    _ = d ≫ R₂₃.map (c ≫ R₁₂.map (L₁.map f)) :=
      congrArg (fun k => d ≫ R₂₃.map k) h₁
    _ = _ := by rw [R₂₃.map_comp, Category.assoc]

variable [Φ.IsRightDerivabilityStructure] [Ψ.IsRightDerivabilityStructure]
  (h₁₂ : Φ.Derives (F₁₂ ⋙ L₂)) (h₂₃ : Ψ.Derives (F₂₃ ⋙ L₃))
  (u₁ : 𝟭 C₁ ⟶ S₁ ⋙ Φ.functor)
  (hu₁ : ∀ K : C₁, W₁ (u₁.app K)) (hu₂ : ∀ Z : C₂, W₂ (u₂.app Z))

/-- **The actual functorial two-stage model is naturally isomorphic to the derived composite.**
The component at $K$ is the earned forward comparison
$d_{(u_1)_K,(u_2)_{F_{12}\Phi S_1K}}$.
Structural derivability earns component invertibility, and the original
augmentation squares prove naturality. Replacement existence is not asserted here.

Source: derived here. -/
def totalRightDerivedFunctorialTwoStageModelIso :
    ((S₁ ⋙ Φ.functor) ⋙ F₁₂) ⋙ ((S₂ ⋙ Ψ.functor) ⋙ (F₂₃ ⋙ L₃)) ≅
      L₁ ⋙ (((F₁₂ ⋙ L₂).totalRightDerived L₁ W₁) ⋙
        ((F₂₃ ⋙ L₃).totalRightDerived L₂ W₂)) := by
  let V := ((S₁ ⋙ Φ.functor) ⋙ F₁₂) ⋙ ((S₂ ⋙ Ψ.functor) ⋙ (F₂₃ ⋙ L₃))
  let R := L₁ ⋙ (((F₁₂ ⋙ L₂).totalRightDerived L₁ W₁) ⋙
    ((F₂₃ ⋙ L₃).totalRightDerived L₂ W₂))
  let c : ∀ K : C₁, V.obj K ≅ R.obj K := fun K => by
    let Z := F₁₂.obj (Φ.functor.obj (S₁.obj K))
    let d := totalRightDerivedTwoStageResolutionComparison L₁ L₂ L₃ W₁ W₂
      (u₁.app K) (hu₁ K) (u₂.app Z) (hu₂ Z)
    letI : IsIso d := isIso_totalRightDerivedTwoStageResolutionComparison
      L₁ L₂ L₃ W₁ W₂ Φ Ψ h₁₂ h₂₃ (S₁.obj K) (S₂.obj Z)
      (u₁.app K) (hu₁ K) (u₂.app Z) (hu₂ Z)
    exact asIso d
  refine NatIso.ofComponents c ?_
  intro K K' f
  exact totalRightDerivedTwoStageResolutionComparison_naturality
    (L₁ := L₁) (L₂ := L₂) (L₃ := L₃) (W₁ := W₁) (W₂ := W₂)
    (u₁.app K) (hu₁ K) (u₁.app K') (hu₁ K')
    (u₂.app (F₁₂.obj (Φ.functor.obj (S₁.obj K))))
    (hu₂ (F₁₂.obj (Φ.functor.obj (S₁.obj K))))
    (u₂.app (F₁₂.obj (Φ.functor.obj (S₁.obj K'))))
    (hu₂ (F₁₂.obj (Φ.functor.obj (S₁.obj K'))))
    f ((S₁ ⋙ Φ.functor).map f)
    ((S₂ ⋙ Ψ.functor).map (F₁₂.map ((S₁ ⋙ Φ.functor).map f)))
    (u₁.naturality f).symm (u₂.naturality (F₁₂.map ((S₁ ⋙ Φ.functor).map f))).symm

variable [(F₁₃ ⋙ L₃).HasRightDerivedFunctor W₁]
  (h₁₃ : Φ.Derives (F₁₃ ⋙ L₃))

/-- **The published direct model and actual two-stage model give the native comparison rectangle.**
If $\chi_{13}:T_{13}\Phi S_1\cong R_{13}L_1$ is the existing direct model
isomorphism and $\chi_2$ the earned two-stage model isomorphism, then
$\kappa L_1\circ\chi_{13}=\chi_2\circ m$.
Every component is the original forward-resolution model equation; this
does not introduce another choice natural isomorphism or an assumed comparison inverse.

Source: derived here. -/
theorem totalRightDerivedFunctorialCompositionModelMap_comparison :
    (totalRightDerivedFunctorialResolutionIso Φ (F₁₃ ⋙ L₃) L₁ h₁₃ S₁ u₁ hu₁).hom ≫
        whiskerLeft L₁ (natTransOfIsRightDerivedFunctorComp e L₁ L₂ L₃ W₁
          ((F₁₂ ⋙ L₂).totalRightDerivedUnit L₁ W₁)
          ((F₂₃ ⋙ L₃).totalRightDerivedUnit L₂ W₂)
          ((F₁₃ ⋙ L₃).totalRightDerivedUnit L₁ W₁)) =
      totalRightDerivedFunctorialCompositionModelMap Φ Ψ L₃ e S₁ S₂ u₂ ≫
        (totalRightDerivedFunctorialTwoStageModelIso (Φ := Φ) (Ψ := Ψ) (L₃ := L₃)
          (S₁ := S₁) (S₂ := S₂) (u₂ := u₂) (L₁ := L₁) (L₂ := L₂)
          h₁₂ h₂₃ u₁ hu₁ hu₂).hom := by
  ext K
  change totalRightDerivedResolutionComparison (F₁₃ ⋙ L₃) L₁ W₁ (u₁.app K) (hu₁ K) ≫
      (natTransOfIsRightDerivedFunctorComp e L₁ L₂ L₃ W₁
        ((F₁₂ ⋙ L₂).totalRightDerivedUnit L₁ W₁)
        ((F₂₃ ⋙ L₃).totalRightDerivedUnit L₂ W₂)
        ((F₁₃ ⋙ L₃).totalRightDerivedUnit L₁ W₁)).app (L₁.obj K) =
    totalRightDerivedCompositionModelMap L₃ e
      (u₂.app (F₁₂.obj (Φ.functor.obj (S₁.obj K)))) ≫
        totalRightDerivedTwoStageResolutionComparison L₁ L₂ L₃ W₁ W₂
          (u₁.app K) (hu₁ K) (u₂.app (F₁₂.obj (Φ.functor.obj (S₁.obj K))))
            (hu₂ (F₁₂.obj (Φ.functor.obj (S₁.obj K))))
  simpa only [Category.assoc] using totalRightDerivedCompositionModelMap_comparison L₃ e
    L₁ L₂ W₁ W₂ (u₁.app K) (hu₁ K)
    (u₂.app (F₁₂.obj (Φ.functor.obj (S₁.obj K))))
    (hu₂ (F₁₂.obj (Φ.functor.obj (S₁.obj K))))

end CategoryTheory.Functor
