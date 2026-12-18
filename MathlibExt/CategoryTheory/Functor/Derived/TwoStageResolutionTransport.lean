/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Functor.Derived.CompositionResolutionCriterion
public import MathlibExt.CategoryTheory.Functor.Derived.ResolutionChoiceTransport

/-!
# Actual transport in the two-stage derived-composition model

For $T_{ij}=L_jF_{ij}$, the original forward maps give the two-stage
comparison $d_{u,v}=R_{23}(c_{12}(u))\circ c_{23}(v)$.
Structural derivability earns its invertibility for specified adapted
replacements. The derived composite then transports source morphisms by
$d_{u',v'}^{-1}\circ R_{23}R_{12}(L_1f)\circ d_{u,v}$.

This is the two-stage target transport, not a new raw replacement-choice
isomorphism or adjunction. Its identity, composition and native-comparison
square retain the original models and forward maps. The direct $T_{13}$
transport in that square is the existing public resolution transport.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Functor

namespace CategoryTheory.Functor

private theorem coordinate_naturality {D C : Type*} [Category* D] [Category* C]
    {U V : D ⥤ C} (τ : U ⟶ V) {X X' : D} (f : X ⟶ X')
    {M M' N N' : C} (s : M ⟶ U.obj X) (s' : M' ⟶ U.obj X')
    (t : N ⟶ V.obj X) (t' : N' ⟶ V.obj X') [IsIso s'] [IsIso t']
    (m : M ⟶ N) (m' : M' ⟶ N')
    (hm : s ≫ τ.app X = m ≫ t) (hm' : s' ≫ τ.app X' = m' ≫ t') :
    (s ≫ U.map f ≫ inv s') ≫ m' = m ≫ (t ≫ V.map f ≫ inv t') := by
  apply (cancel_mono t').mp
  calc
    _ = s ≫ U.map f ≫ inv s' ≫ (m' ≫ t') := by simp only [Category.assoc]
    _ = s ≫ U.map f ≫ inv s' ≫ (s' ≫ τ.app X') :=
      congrArg (fun k => s ≫ U.map f ≫ inv s' ≫ k) hm'.symm
    _ = s ≫ (U.map f ≫ τ.app X') := by
      simp only [Category.assoc, IsIso.inv_hom_id_assoc]
    _ = s ≫ (τ.app X ≫ V.map f) := congrArg (fun k => s ≫ k) (τ.naturality f)
    _ = (m ≫ t) ≫ V.map f := by
      simpa only [Category.assoc] using congrArg (fun k => k ≫ V.map f) hm
    _ = _ := by
      simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id]

universe u₁ v₁ u₂ v₂ u₃ v₃ w₁ z₁ w₂ z₂ w₃ z₃ uA vA uB vB

variable {C₁ : Type u₁} [Category.{v₁} C₁]
  {C₂ : Type u₂} [Category.{v₂} C₂] {C₃ : Type u₃} [Category.{v₃} C₃]
  {D₁ : Type w₁} [Category.{z₁} D₁]
  {D₂ : Type w₂} [Category.{z₂} D₂] {D₃ : Type w₃} [Category.{z₃} D₃]
  {A : Type uA} [Category.{vA} A] {B : Type uB} [Category.{vB} B]
  {F₁₂ : C₁ ⥤ C₂} {F₂₃ : C₂ ⥤ C₃}
  (L₁ : C₁ ⥤ D₁) (L₂ : C₂ ⥤ D₂) (L₃ : C₃ ⥤ D₃)
  (W₁ : MorphismProperty C₁) [L₁.IsLocalization W₁]
  (W₂ : MorphismProperty C₂) [L₂.IsLocalization W₂]
  [(F₁₂ ⋙ L₂).HasRightDerivedFunctor W₁]
  [(F₂₃ ⋙ L₃).HasRightDerivedFunctor W₂]

/-- **The two original replacement comparisons give the actual target model map.**
For $u:K\to I$ in $W_1$ and $v:F_{12}(I)\to J$ in $W_2$,
$d_{u,v}:T_{23}(J)\to R_{23}R_{12}(L_1K)$ is
$R_{23}(c_{12}(u))\circ c_{23}(v)$.
It uses the two existing forward resolution maps; no model isomorphism is a premise.

Source: derived here. -/
def totalRightDerivedTwoStageResolutionComparison {K I : C₁} {J : C₂}
    (u : K ⟶ I) (hu : W₁ u) (v : F₁₂.obj I ⟶ J) (hv : W₂ v) :
    L₃.obj (F₂₃.obj J) ⟶
      (((F₁₂ ⋙ L₂).totalRightDerived L₁ W₁) ⋙
        ((F₂₃ ⋙ L₃).totalRightDerived L₂ W₂)).obj (L₁.obj K) :=
  totalRightDerivedResolutionComparison (F₂₃ ⋙ L₃) L₂ W₂ v hv ≫
    ((F₂₃ ⋙ L₃).totalRightDerived L₂ W₂).map
      (totalRightDerivedResolutionComparison (F₁₂ ⋙ L₂) L₁ W₁ u hu)

variable {W_A : MorphismProperty A} {W_B : MorphismProperty B}
  (Φ : LocalizerMorphism W_A W₁) [Φ.IsRightDerivabilityStructure]
  (Ψ : LocalizerMorphism W_B W₂) [Ψ.IsRightDerivabilityStructure]
  (h₁₂ : Φ.Derives (F₁₂ ⋙ L₂)) (h₂₃ : Ψ.Derives (F₂₃ ⋙ L₃))

/-- **Structural adaptedness earns the actual two-stage comparison isomorphism.**
For $u:K\to\Phi(I)$ and $v:F_{12}\Phi(I)\to\Psi(J)$ in their respective
weak-equivalence classes, the actual map $d_{u,v}$ is an isomorphism.
The existing structural theorem earns both forward comparison isomorphisms;
the outer derived functor preserves the first one.

Source: derived here. -/
theorem isIso_totalRightDerivedTwoStageResolutionComparison
    (I : A) (J : B) {K : C₁} (u : K ⟶ Φ.functor.obj I) (hu : W₁ u)
    (v : F₁₂.obj (Φ.functor.obj I) ⟶ Ψ.functor.obj J) (hv : W₂ v) :
    IsIso (totalRightDerivedTwoStageResolutionComparison L₁ L₂ L₃ W₁ W₂ u hu v hv) := by
  letI : IsIso (totalRightDerivedResolutionComparison (F₁₂ ⋙ L₂) L₁ W₁ u hu) :=
    isIso_totalRightDerivedResolutionComparison_of_rightDerivability Φ (F₁₂ ⋙ L₂) L₁ h₁₂ I u hu
  letI : IsIso (totalRightDerivedResolutionComparison (F₂₃ ⋙ L₃) L₂ W₂ v hv) :=
    isIso_totalRightDerivedResolutionComparison_of_rightDerivability Ψ (F₂₃ ⋙ L₃) L₂ h₂₃ J v hv
  unfold totalRightDerivedTwoStageResolutionComparison
  infer_instance

/-- **The native derived composite transports through the actual two-stage models.**
For source $f:K\to K'$ and specified adapted pairs $(u,v),(u',v')$,
the map between the original target models is
$$
\mathcal T_2(f)=d_{u',v'}^{-1}\circ R_{23}R_{12}(L_1f)\circ d_{u,v}.
$$
The inverse exists by the earned structural theorem, not by a transport-isomorphism input.

Source: derived here. -/
def totalRightDerivedTwoStageResolutionTransport
    (I I' : A) (J J' : B) {K K' : C₁}
    (u : K ⟶ Φ.functor.obj I) (hu : W₁ u)
    (u' : K' ⟶ Φ.functor.obj I') (hu' : W₁ u')
    (v : F₁₂.obj (Φ.functor.obj I) ⟶ Ψ.functor.obj J) (hv : W₂ v)
    (v' : F₁₂.obj (Φ.functor.obj I') ⟶ Ψ.functor.obj J') (hv' : W₂ v')
    (f : K ⟶ K') : L₃.obj (F₂₃.obj (Ψ.functor.obj J)) ⟶
      L₃.obj (F₂₃.obj (Ψ.functor.obj J')) := by
  let d := totalRightDerivedTwoStageResolutionComparison L₁ L₂ L₃ W₁ W₂ u hu v hv
  let d' := totalRightDerivedTwoStageResolutionComparison L₁ L₂ L₃ W₁ W₂ u' hu' v' hv'
  letI : IsIso d' := isIso_totalRightDerivedTwoStageResolutionComparison
    L₁ L₂ L₃ W₁ W₂ Φ Ψ h₁₂ h₂₃ I' J' u' hu' v' hv'
  exact d ≫ (((F₁₂ ⋙ L₂).totalRightDerived L₁ W₁) ⋙
    ((F₂₃ ⋙ L₃).totalRightDerived L₂ W₂)).map (L₁.map f) ≫ inv d'

/-- **Identity source maps give identity two-stage model transport.**
With the same specified pair at both ends, $\mathcal T_2(1_K)=1_{T_{23}\Psi(J)}$.
The actual forward map and its earned inverse cancel after native identity maps.

Source: derived here. -/
theorem totalRightDerivedTwoStageResolutionTransport_id
    (I : A) (J : B) {K : C₁} (u : K ⟶ Φ.functor.obj I) (hu : W₁ u)
    (v : F₁₂.obj (Φ.functor.obj I) ⟶ Ψ.functor.obj J) (hv : W₂ v) :
    totalRightDerivedTwoStageResolutionTransport L₁ L₂ L₃ W₁ W₂ Φ Ψ h₁₂ h₂₃
      I I J J u hu u hu v hv v hv (𝟙 K) = 𝟙 _ := by
  let d := totalRightDerivedTwoStageResolutionComparison L₁ L₂ L₃ W₁ W₂ u hu v hv
  letI : IsIso d := isIso_totalRightDerivedTwoStageResolutionComparison
    L₁ L₂ L₃ W₁ W₂ Φ Ψ h₁₂ h₂₃ I J u hu v hv
  change d ≫ (((F₁₂ ⋙ L₂).totalRightDerived L₁ W₁) ⋙
    ((F₂₃ ⋙ L₃).totalRightDerived L₂ W₂)).map (L₁.map (𝟙 K)) ≫ inv d = 𝟙 _
  rw [L₁.map_id, Functor.map_id, Category.id_comp, IsIso.hom_inv_id]

/-- **Original source composition gives ordered two-stage model composition.**
For three specified adapted pairs and $f:K\to K'$, $g:K'\to K''$,
$\mathcal T_2(g)\circ\mathcal T_2(f)=\mathcal T_2(g\circ f)$.
The middle actual model map cancels with its earned inverse; all source maps are retained.

Source: derived here. -/
theorem totalRightDerivedTwoStageResolutionTransport_comp
    (I I' I'' : A) (J J' J'' : B) {K K' K'' : C₁}
    (u : K ⟶ Φ.functor.obj I) (hu : W₁ u)
    (u' : K' ⟶ Φ.functor.obj I') (hu' : W₁ u')
    (u'' : K'' ⟶ Φ.functor.obj I'') (hu'' : W₁ u'')
    (v : F₁₂.obj (Φ.functor.obj I) ⟶ Ψ.functor.obj J) (hv : W₂ v)
    (v' : F₁₂.obj (Φ.functor.obj I') ⟶ Ψ.functor.obj J') (hv' : W₂ v')
    (v'' : F₁₂.obj (Φ.functor.obj I'') ⟶ Ψ.functor.obj J'') (hv'' : W₂ v'')
    (f : K ⟶ K') (g : K' ⟶ K'') :
    totalRightDerivedTwoStageResolutionTransport L₁ L₂ L₃ W₁ W₂ Φ Ψ h₁₂ h₂₃
        I I' J J' u hu u' hu' v hv v' hv' f ≫
      totalRightDerivedTwoStageResolutionTransport L₁ L₂ L₃ W₁ W₂ Φ Ψ h₁₂ h₂₃
        I' I'' J' J'' u' hu' u'' hu'' v' hv' v'' hv'' g =
      totalRightDerivedTwoStageResolutionTransport L₁ L₂ L₃ W₁ W₂ Φ Ψ h₁₂ h₂₃
        I I'' J J'' u hu u'' hu'' v hv v'' hv'' (f ≫ g) := by
  let d := totalRightDerivedTwoStageResolutionComparison L₁ L₂ L₃ W₁ W₂ u hu v hv
  let d' := totalRightDerivedTwoStageResolutionComparison L₁ L₂ L₃ W₁ W₂ u' hu' v' hv'
  let d'' := totalRightDerivedTwoStageResolutionComparison L₁ L₂ L₃ W₁ W₂ u'' hu'' v'' hv''
  let R := ((F₁₂ ⋙ L₂).totalRightDerived L₁ W₁) ⋙
    ((F₂₃ ⋙ L₃).totalRightDerived L₂ W₂)
  letI : IsIso d' := isIso_totalRightDerivedTwoStageResolutionComparison
    L₁ L₂ L₃ W₁ W₂ Φ Ψ h₁₂ h₂₃ I' J' u' hu' v' hv'
  letI : IsIso d'' := isIso_totalRightDerivedTwoStageResolutionComparison
    L₁ L₂ L₃ W₁ W₂ Φ Ψ h₁₂ h₂₃ I'' J'' u'' hu'' v'' hv''
  change (d ≫ R.map (L₁.map f) ≫ inv d') ≫
    (d' ≫ R.map (L₁.map g) ≫ inv d'') = d ≫ R.map (L₁.map (f ≫ g)) ≫ inv d''
  simp only [L₁.map_comp, R.map_comp, Category.assoc,
    IsIso.inv_hom_id_assoc, Category.id_comp]

variable {F₁₃ : C₁ ⥤ C₃} [(F₁₃ ⋙ L₃).HasRightDerivedFunctor W₁]
  (h₁₃ : Φ.Derives (F₁₃ ⋙ L₃)) (e : F₁₂ ⋙ F₂₃ ≅ F₁₃)

/-- **The original composition-model map intertwines the two actual model transports.**
Let $\mathcal T_{13}$ be the existing public direct resolution transport and
$\mathcal T_2$ the two-stage transport above. For arbitrary $f:K\to K'$,
$$
m_{v'}\circ\mathcal T_{13}(f)=\mathcal T_2(f)\circ m_v.
$$
Native comparison naturality and the original model equation prove the square.
An original cochain lift between the chosen replacements is not a premise.

Source: derived here. -/
theorem totalRightDerivedCompositionModelMap_transport_naturality
    (I I' : A) (J J' : B) {K K' : C₁}
    (u : K ⟶ Φ.functor.obj I) (hu : W₁ u)
    (u' : K' ⟶ Φ.functor.obj I') (hu' : W₁ u')
    (v : F₁₂.obj (Φ.functor.obj I) ⟶ Ψ.functor.obj J) (hv : W₂ v)
    (v' : F₁₂.obj (Φ.functor.obj I') ⟶ Ψ.functor.obj J') (hv' : W₂ v')
    (f : K ⟶ K') :
    totalRightDerivedResolutionTransport Φ (F₁₃ ⋙ L₃) L₁ h₁₃ I I' u hu u' hu' f ≫
        totalRightDerivedCompositionModelMap L₃ e v' =
      totalRightDerivedCompositionModelMap L₃ e v ≫
        totalRightDerivedTwoStageResolutionTransport L₁ L₂ L₃ W₁ W₂ Φ Ψ h₁₂ h₂₃
          I I' J J' u hu u' hu' v hv v' hv' f := by
  let c := totalRightDerivedResolutionComparison (F₁₃ ⋙ L₃) L₁ W₁ u hu
  let c' := totalRightDerivedResolutionComparison (F₁₃ ⋙ L₃) L₁ W₁ u' hu'
  let d := totalRightDerivedTwoStageResolutionComparison L₁ L₂ L₃ W₁ W₂ u hu v hv
  let d' := totalRightDerivedTwoStageResolutionComparison L₁ L₂ L₃ W₁ W₂ u' hu' v' hv'
  letI : IsIso c' :=
    isIso_totalRightDerivedResolutionComparison_of_rightDerivability Φ (F₁₃ ⋙ L₃) L₁ h₁₃ I' u' hu'
  letI : IsIso d' := isIso_totalRightDerivedTwoStageResolutionComparison
    L₁ L₂ L₃ W₁ W₂ Φ Ψ h₁₂ h₂₃ I' J' u' hu' v' hv'
  let κ := natTransOfIsRightDerivedFunctorComp e L₁ L₂ L₃ W₁
    ((F₁₂ ⋙ L₂).totalRightDerivedUnit L₁ W₁)
    ((F₂₃ ⋙ L₃).totalRightDerivedUnit L₂ W₂)
    ((F₁₃ ⋙ L₃).totalRightDerivedUnit L₁ W₁)
  have hm : c ≫ κ.app (L₁.obj K) = totalRightDerivedCompositionModelMap L₃ e v ≫ d := by
    simpa only [Category.assoc] using
      totalRightDerivedCompositionModelMap_comparison L₃ e L₁ L₂ W₁ W₂ u hu v hv
  have hm' : c' ≫ κ.app (L₁.obj K') = totalRightDerivedCompositionModelMap L₃ e v' ≫ d' := by
    simpa only [Category.assoc] using
      totalRightDerivedCompositionModelMap_comparison L₃ e L₁ L₂ W₁ W₂ u' hu' v' hv'
  change ((c ≫ ((F₁₃ ⋙ L₃).totalRightDerived L₁ W₁).map (L₁.map f)) ≫ inv c') ≫
      totalRightDerivedCompositionModelMap L₃ e v' =
    totalRightDerivedCompositionModelMap L₃ e v ≫
      (d ≫ (((F₁₂ ⋙ L₂).totalRightDerived L₁ W₁) ⋙
        ((F₂₃ ⋙ L₃).totalRightDerived L₂ W₂)).map (L₁.map f) ≫ inv d')
  simpa only [Category.assoc] using coordinate_naturality κ (L₁.map f) c c' d d'
    (totalRightDerivedCompositionModelMap L₃ e v)
    (totalRightDerivedCompositionModelMap L₃ e v') hm hm'

end CategoryTheory.Functor
