/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Functor.Derived.CompositionCoefficientNaturality
public import MathlibExt.CategoryTheory.Functor.Derived.CompositionConnectingReaders

/-!
# Actual derived coefficient squares on triangles and connecting readers

Use six independent categories $C_i,D_i$ with integer shifts, localizations
$L_i:C_i\to D_i$, right derived units $a_{ij},a'_{ij}$ and identifications
$e:F_{23}F_{12}\cong F_{13}$ and $e':F'_{23}F'_{12}\cong F'_{13}$.
All functors, units and identifications have their stated native shift compatibility.
Source coefficients $p_{12},p_{23}$ compatible with shift give actual native
derived coefficients $r_{12},r_{23},r_{13}$, where
$p_{13}=e'\circ(p_{12}*p_{23})\circ e^{-1}$.

The actual comparison coefficient square lifts to the native triangle functors.
Reading its connecting arrows yields a commuting rectangle in every consecutive
degree. The source coefficients, original units, native comparisons and connecting
signs are retained; no expected triangle comparison or reader exactness is an input.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Functor

universe u₁ v₁ u₂ v₂ u₃ v₃ w₁ z₁ w₂ z₂ w₃ z₃ uA vA

namespace CategoryTheory.Functor

attribute [local instance] NatTrans.CommShift.hcomp

variable {C₁ : Type u₁} [Category.{v₁} C₁] [HasShift C₁ ℤ]
  {C₂ : Type u₂} [Category.{v₂} C₂] [HasShift C₂ ℤ]
  {C₃ : Type u₃} [Category.{v₃} C₃] [HasShift C₃ ℤ]
  {D₁ : Type w₁} [Category.{z₁} D₁] [HasShift D₁ ℤ]
  {D₂ : Type w₂} [Category.{z₂} D₂] [HasShift D₂ ℤ]
  {D₃ : Type w₃} [Category.{z₃} D₃] [HasShift D₃ ℤ]
  {A : Type uA} [Category.{vA} A]
  (L₁ : C₁ ⥤ D₁) (L₂ : C₂ ⥤ D₂) (L₃ : C₃ ⥤ D₃)
  (W₁ : MorphismProperty C₁) [L₁.IsLocalization W₁] [W₁.IsCompatibleWithShift ℤ]
  (W₂ : MorphismProperty C₂) [L₂.IsLocalization W₂] [W₂.IsCompatibleWithShift ℤ]
  [L₁.CommShift ℤ] [L₂.CommShift ℤ] [L₃.CommShift ℤ]
  {F₁₂ F₁₂' : C₁ ⥤ C₂} {F₂₃ F₂₃' : C₂ ⥤ C₃} {F₁₃ F₁₃' : C₁ ⥤ C₃}
  [F₁₂.CommShift ℤ] [F₁₂'.CommShift ℤ] [F₂₃.CommShift ℤ] [F₂₃'.CommShift ℤ]
  [F₁₃.CommShift ℤ] [F₁₃'.CommShift ℤ]
  {RF₁₂ RF₁₂' : D₁ ⥤ D₂} {RF₂₃ RF₂₃' : D₂ ⥤ D₃} {RF₁₃ RF₁₃' : D₁ ⥤ D₃}
  [RF₁₂.CommShift ℤ] [RF₁₂'.CommShift ℤ] [RF₂₃.CommShift ℤ] [RF₂₃'.CommShift ℤ]
  [RF₁₃.CommShift ℤ] [RF₁₃'.CommShift ℤ]
  (e : F₁₂ ⋙ F₂₃ ≅ F₁₃) (e' : F₁₂' ⋙ F₂₃' ≅ F₁₃')
  [e.hom.CommShift ℤ] [e'.hom.CommShift ℤ]
  (a₁₂ : F₁₂ ⋙ L₂ ⟶ L₁ ⋙ RF₁₂) (a₁₂' : F₁₂' ⋙ L₂ ⟶ L₁ ⋙ RF₁₂')
  (a₂₃ : F₂₃ ⋙ L₃ ⟶ L₂ ⋙ RF₂₃) (a₂₃' : F₂₃' ⋙ L₃ ⟶ L₂ ⋙ RF₂₃')
  (a₁₃ : F₁₃ ⋙ L₃ ⟶ L₁ ⋙ RF₁₃) (a₁₃' : F₁₃' ⋙ L₃ ⟶ L₁ ⋙ RF₁₃')
  [a₁₂.CommShift ℤ] [a₁₂'.CommShift ℤ] [a₂₃.CommShift ℤ] [a₂₃'.CommShift ℤ]
  [a₁₃.CommShift ℤ] [a₁₃'.CommShift ℤ]
  [RF₁₂.IsRightDerivedFunctor a₁₂ W₁] [RF₁₂'.IsRightDerivedFunctor a₁₂' W₁]
  [RF₂₃.IsRightDerivedFunctor a₂₃ W₂] [RF₂₃'.IsRightDerivedFunctor a₂₃' W₂]
  [RF₁₃.IsRightDerivedFunctor a₁₃ W₁] [RF₁₃'.IsRightDerivedFunctor a₁₃' W₁]
  (p₁₂ : F₁₂ ⟶ F₁₂') (p₂₃ : F₂₃ ⟶ F₂₃') [p₁₂.CommShift ℤ] [p₂₃.CommShift ℤ]

/-- **The actual derived coefficient square lifts to triangles.**
Let $\kappa,\kappa'$ be the native comparisons and $r_{ij}$ the native derived
maps of the source coefficients above. The native triangle transformations satisfy
$$
(r_{12}*r_{23})_\triangle\circ\kappa_\triangle
 =\kappa'_\triangle\circ(r_{13})_\triangle.
$$
Their three components retain the actual coefficient components. The last square
uses the earned native shift compatibility, with no triangle-isomorphism premise.

Source: derived here. -/
theorem nativeCompositionTriangleCoefficient_naturality :
    let κ := natTransOfIsRightDerivedFunctorComp e L₁ L₂ L₃ W₁ a₁₂ a₂₃ a₁₃
    let κ' := natTransOfIsRightDerivedFunctorComp e' L₁ L₂ L₃ W₁ a₁₂' a₂₃' a₁₃'
    let r₁₂ := rightDerivedNatTrans RF₁₂ RF₁₂' a₁₂ a₁₂' W₁ (whiskerRight p₁₂ L₂)
    let r₂₃ := rightDerivedNatTrans RF₂₃ RF₂₃' a₂₃ a₂₃' W₂ (whiskerRight p₂₃ L₃)
    let r₁₃ := rightDerivedNatTrans RF₁₃ RF₁₃' a₁₃ a₁₃' W₁
      (whiskerRight (e.inv ≫ (p₁₂ ◫ p₂₃) ≫ e'.hom) L₃)
    NatTrans.mapTriangle κ ≫ NatTrans.mapTriangle (r₁₂ ◫ r₂₃) =
      NatTrans.mapTriangle r₁₃ ≫ NatTrans.mapTriangle κ' := by
  dsimp only
  rw [← NatTrans.mapTriangle_comp, ← NatTrans.mapTriangle_comp,
    nativeCompositionCoefficient_naturality L₁ L₂ L₃ W₁ e e'
      a₁₂ a₁₂' a₂₃ a₂₃' a₁₃ a₁₃' W₂ p₁₂ p₂₃]

/-- **Derived coefficients respect the native connecting comparison rectangle.**
For $T\in\operatorname{Triangle}(D_1)$, a reader $P:D_3\to A$ with its native
shift sequence, and $n_0+1=n_1$, put $r=r_{12}*r_{23}$. The actual equation is
$$
P[n_1](r_{T_1})\circ\delta_{12,23}\circ P[n_0](\kappa_{T_3})
 =P[n_1](\kappa'_{T_1})\circ\delta'_{13}\circ P[n_0]((r_{13})_{T_3}).
$$
Here $\delta_{12,23}$ reads $(R_{23}R_{12})_\triangle(T)$ and $\delta'_{13}$
reads $R'_{13,\triangle}(T)$. The original native comparisons and shifted
coefficient components supply every map; no exactness or comparison inverse is assumed.

Source: derived here. -/
theorem nativeCompositionConnectingCoefficient_rectangle
    (P : D₃ ⥤ A) [P.ShiftSequence ℤ] (T : Triangle D₁)
    (n₀ n₁ : ℤ) (h : n₀ + 1 = n₁) :
    let κ := natTransOfIsRightDerivedFunctorComp e L₁ L₂ L₃ W₁ a₁₂ a₂₃ a₁₃
    let κ' := natTransOfIsRightDerivedFunctorComp e' L₁ L₂ L₃ W₁ a₁₂' a₂₃' a₁₃'
    let r₁₂ := rightDerivedNatTrans RF₁₂ RF₁₂' a₁₂ a₁₂' W₁ (whiskerRight p₁₂ L₂)
    let r₂₃ := rightDerivedNatTrans RF₂₃ RF₂₃' a₂₃ a₂₃' W₂ (whiskerRight p₂₃ L₃)
    let r₁₃ := rightDerivedNatTrans RF₁₃ RF₁₃' a₁₃ a₁₃' W₁
      (whiskerRight (e.inv ≫ (p₁₂ ◫ p₂₃) ≫ e'.hom) L₃)
    (P.shift n₀).map (κ.app T.obj₃) ≫
        P.homologySequenceδ ((RF₁₂ ⋙ RF₂₃).mapTriangle.obj T) n₀ n₁ h ≫
          (P.shift n₁).map ((r₁₂ ◫ r₂₃).app T.obj₁) =
      (P.shift n₀).map (r₁₃.app T.obj₃) ≫
        P.homologySequenceδ (RF₁₃'.mapTriangle.obj T) n₀ n₁ h ≫
          (P.shift n₁).map (κ'.app T.obj₁) := by
  let κ := natTransOfIsRightDerivedFunctorComp e L₁ L₂ L₃ W₁ a₁₂ a₂₃ a₁₃
  let κ' := natTransOfIsRightDerivedFunctorComp e' L₁ L₂ L₃ W₁ a₁₂' a₂₃' a₁₃'
  let r₁₂ := rightDerivedNatTrans RF₁₂ RF₁₂' a₁₂ a₁₂' W₁ (whiskerRight p₁₂ L₂)
  let r₂₃ := rightDerivedNatTrans RF₂₃ RF₂₃' a₂₃ a₂₃' W₂ (whiskerRight p₂₃ L₃)
  let r₁₃ := rightDerivedNatTrans RF₁₃ RF₁₃' a₁₃ a₁₃' W₁
    (whiskerRight (e.inv ≫ (p₁₂ ◫ p₂₃) ≫ e'.hom) L₃)
  have hk := nativeCompositionConnecting_naturality
    L₁ L₂ L₃ W₁ e a₁₂ a₂₃ a₁₃ P T n₀ n₁ h
  have hc := NatTrans.congr_app
    (nativeCompositionCoefficient_naturality L₁ L₂ L₃ W₁ e e'
      a₁₂ a₁₂' a₂₃ a₂₃' a₁₃ a₁₃' W₂ p₁₂ p₂₃) T.obj₁
  change κ.app T.obj₁ ≫ (r₁₂ ◫ r₂₃).app T.obj₁ =
    r₁₃.app T.obj₁ ≫ κ'.app T.obj₁ at hc
  have hr := NatTrans.mapTriangle_connecting r₁₃ P T n₀ n₁ h
  change (P.shift n₀).map (κ.app T.obj₃) ≫
      P.homologySequenceδ ((RF₁₂ ⋙ RF₂₃).mapTriangle.obj T) n₀ n₁ h ≫
        (P.shift n₁).map ((r₁₂ ◫ r₂₃).app T.obj₁) =
    (P.shift n₀).map (r₁₃.app T.obj₃) ≫
      P.homologySequenceδ (RF₁₃'.mapTriangle.obj T) n₀ n₁ h ≫
        (P.shift n₁).map (κ'.app T.obj₁)
  calc
    _ = ((P.shift n₀).map (κ.app T.obj₃) ≫
        P.homologySequenceδ ((RF₁₂ ⋙ RF₂₃).mapTriangle.obj T) n₀ n₁ h) ≫
          (P.shift n₁).map ((r₁₂ ◫ r₂₃).app T.obj₁) :=
      (Category.assoc _ _ _).symm
    _ = (P.homologySequenceδ (RF₁₃.mapTriangle.obj T) n₀ n₁ h ≫
        (P.shift n₁).map (κ.app T.obj₁)) ≫
          (P.shift n₁).map ((r₁₂ ◫ r₂₃).app T.obj₁) :=
      congrArg (fun f => f ≫ (P.shift n₁).map ((r₁₂ ◫ r₂₃).app T.obj₁)) hk
    _ = P.homologySequenceδ (RF₁₃.mapTriangle.obj T) n₀ n₁ h ≫
        ((P.shift n₁).map (κ.app T.obj₁) ≫
          (P.shift n₁).map ((r₁₂ ◫ r₂₃).app T.obj₁)) := Category.assoc _ _ _
    _ = P.homologySequenceδ (RF₁₃.mapTriangle.obj T) n₀ n₁ h ≫
        (P.shift n₁).map (κ.app T.obj₁ ≫ (r₁₂ ◫ r₂₃).app T.obj₁) :=
      congrArg (fun f => P.homologySequenceδ (RF₁₃.mapTriangle.obj T) n₀ n₁ h ≫ f)
        ((P.shift n₁).map_comp _ _).symm
    _ = P.homologySequenceδ (RF₁₃.mapTriangle.obj T) n₀ n₁ h ≫
        (P.shift n₁).map (r₁₃.app T.obj₁ ≫ κ'.app T.obj₁) :=
      congrArg (fun f => P.homologySequenceδ (RF₁₃.mapTriangle.obj T) n₀ n₁ h ≫
        (P.shift n₁).map f) hc
    _ = (P.homologySequenceδ (RF₁₃.mapTriangle.obj T) n₀ n₁ h ≫
        (P.shift n₁).map (r₁₃.app T.obj₁)) ≫
          (P.shift n₁).map (κ'.app T.obj₁) := by
      rw [(P.shift n₁).map_comp, ← Category.assoc]
    _ = ((P.shift n₀).map (r₁₃.app T.obj₃) ≫
        P.homologySequenceδ (RF₁₃'.mapTriangle.obj T) n₀ n₁ h) ≫
          (P.shift n₁).map (κ'.app T.obj₁) :=
      congrArg (fun f => f ≫ (P.shift n₁).map (κ'.app T.obj₁)) hr.symm
    _ = _ := Category.assoc _ _ _

end CategoryTheory.Functor
