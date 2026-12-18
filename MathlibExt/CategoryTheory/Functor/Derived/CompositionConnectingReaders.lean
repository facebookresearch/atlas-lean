/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Triangulated.CoefficientTriangleReaders
public import Mathlib.CategoryTheory.Functor.Derived.RightDerivedCompositionCommShift

/-!
# Connecting readers of the actual native derived comparison

Let $L_i:C_i\to D_i$ be localizations and retain right derived units
$a_{ij}:L_j\circ F_{ij}\to R_{ij}\circ L_i$ and
$e:F_{23}\circ F_{12}\cong F_{13}$. The native comparison is
$\kappa:R_{13}\to R_{23}\circ R_{12}$. All six categories and their
object and morphism universes are independent.

The native shift-compatibility instance for $\kappa$ gives an actual triangle
transformation. Its connecting reader is natural in every consecutive degree.
The original-unit transformation $\sigma=\kappa L_1\circ a_{13}$ gives the
same statement before localization. Both equations respect an arbitrary final
reader change. These are naturality laws for the existing comparison and unit;
neither comparison invertibility nor reader exactness is required.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Functor

universe u₁ v₁ u₂ v₂ u₃ v₃ w₁ z₁ w₂ z₂ w₃ z₃ uA vA uB vB

namespace CategoryTheory.Functor

variable {C₁ : Type u₁} [Category.{v₁} C₁] [HasShift C₁ ℤ]
  {C₂ : Type u₂} [Category.{v₂} C₂] [HasShift C₂ ℤ]
  {C₃ : Type u₃} [Category.{v₃} C₃] [HasShift C₃ ℤ]
  {D₁ : Type w₁} [Category.{z₁} D₁] [HasShift D₁ ℤ]
  {D₂ : Type w₂} [Category.{z₂} D₂] [HasShift D₂ ℤ]
  {D₃ : Type w₃} [Category.{z₃} D₃] [HasShift D₃ ℤ]
  {A : Type uA} [Category.{vA} A] {B : Type uB} [Category.{vB} B]
  (L₁ : C₁ ⥤ D₁) (L₂ : C₂ ⥤ D₂) (L₃ : C₃ ⥤ D₃)
  (W₁ : MorphismProperty C₁) [L₁.IsLocalization W₁] [W₁.IsCompatibleWithShift ℤ]
  [L₁.CommShift ℤ] [L₂.CommShift ℤ] [L₃.CommShift ℤ]
  {F₁₂ : C₁ ⥤ C₂} {F₂₃ : C₂ ⥤ C₃} {F₁₃ : C₁ ⥤ C₃}
  [F₁₂.CommShift ℤ] [F₂₃.CommShift ℤ] [F₁₃.CommShift ℤ]
  {RF₁₂ : D₁ ⥤ D₂} {RF₂₃ : D₂ ⥤ D₃} {RF₁₃ : D₁ ⥤ D₃}
  [RF₁₂.CommShift ℤ] [RF₂₃.CommShift ℤ] [RF₁₃.CommShift ℤ]
  (e : F₁₂ ⋙ F₂₃ ≅ F₁₃) [e.hom.CommShift ℤ]
  (a₁₂ : F₁₂ ⋙ L₂ ⟶ L₁ ⋙ RF₁₂) [a₁₂.CommShift ℤ]
  (a₂₃ : F₂₃ ⋙ L₃ ⟶ L₂ ⋙ RF₂₃) [a₂₃.CommShift ℤ]
  (a₁₃ : F₁₃ ⋙ L₃ ⟶ L₁ ⋙ RF₁₃) [a₁₃.CommShift ℤ]
  [RF₁₃.IsRightDerivedFunctor a₁₃ W₁]
  (P : D₃ ⥤ A) [P.ShiftSequence ℤ]

/-- **The native derived comparison respects the original connecting readers.**
For $T\in\operatorname{Triangle}(D_1)$ and $n_0+1=n_1$, let
$\delta_{13}$ and $\delta_{12,23}$ be the native connecting readers of
$R_{13,\triangle}(T)$ and $(R_{23}\circ R_{12})_\triangle(T)$. Then
$$
\delta_{12,23}\circ P[n_0](\kappa_{T_3})
 =P[n_1](\kappa_{T_1})\circ\delta_{13}.
$$
The units and identification are compatible with the given shifts. Native
comparison shift compatibility supplies the triangle map; it is not a new premise.

Source: derived here. -/
theorem nativeCompositionConnecting_naturality (T : Triangle D₁)
    (n₀ n₁ : ℤ) (h : n₀ + 1 = n₁) :
    (P.shift n₀).map
        ((natTransOfIsRightDerivedFunctorComp e L₁ L₂ L₃ W₁ a₁₂ a₂₃ a₁₃).app T.obj₃) ≫
        P.homologySequenceδ ((RF₁₂ ⋙ RF₂₃).mapTriangle.obj T) n₀ n₁ h =
      P.homologySequenceδ (RF₁₃.mapTriangle.obj T) n₀ n₁ h ≫
        (P.shift n₁).map
          ((natTransOfIsRightDerivedFunctorComp e L₁ L₂ L₃ W₁ a₁₂ a₂₃ a₁₃).app T.obj₁) := by
  exact NatTrans.mapTriangle_connecting
    (natTransOfIsRightDerivedFunctorComp e L₁ L₂ L₃ W₁ a₁₂ a₂₃ a₁₃) P T n₀ n₁ h

/-- **The derived connecting square respects a final-reader change.**
For arbitrary $H,K:A\to B$ and $b:H\to K$, put
$s=P[n_0](\kappa_{T_3})$ and $t=P[n_1](\kappa_{T_1})$. Then
$$
b_{P[n_1]R_{23}R_{12}(T_1)}\circ H(\delta_{12,23})\circ H(s)
 =K(t)\circ b_{P[n_1]R_{13}(T_1)}\circ H(\delta_{13}).
$$
All connecting maps are the native shifted readers of the original triangle.
Neither final reader is required to preserve exactness or detect isomorphisms.

Source: derived here. -/
theorem nativeCompositionConnecting_reader_interchange (T : Triangle D₁)
    (n₀ n₁ : ℤ) (h : n₀ + 1 = n₁) (H K : A ⥤ B) (b : H ⟶ K) :
    H.map ((P.shift n₀).map
        ((natTransOfIsRightDerivedFunctorComp e L₁ L₂ L₃ W₁ a₁₂ a₂₃ a₁₃).app T.obj₃)) ≫
        H.map (P.homologySequenceδ ((RF₁₂ ⋙ RF₂₃).mapTriangle.obj T) n₀ n₁ h) ≫
          b.app ((P.shift n₁).obj ((RF₁₂ ⋙ RF₂₃).obj T.obj₁)) =
      H.map (P.homologySequenceδ (RF₁₃.mapTriangle.obj T) n₀ n₁ h) ≫
        b.app ((P.shift n₁).obj (RF₁₃.obj T.obj₁)) ≫
          K.map ((P.shift n₁).map
            ((natTransOfIsRightDerivedFunctorComp e L₁ L₂ L₃ W₁
              a₁₂ a₂₃ a₁₃).app T.obj₁)) := by
  exact NatTrans.mapTriangle_connecting_reader_interchange
    (natTransOfIsRightDerivedFunctorComp e L₁ L₂ L₃ W₁ a₁₂ a₂₃ a₁₃)
    P T n₀ n₁ h H K b

/-- **The original derived unit and comparison respect connecting readers.**
For $T\in\operatorname{Triangle}(C_1)$, put
$\sigma=\kappa L_1\circ a_{13}:L_3F_{13}\to R_{23}R_{12}L_1$.
Let $\delta_{\rm src}$ and $\delta_{\rm der}$ be the native connecting readers
of the triangles obtained from these two actual functors. For $n_0+1=n_1$,
$$
\delta_{\rm der}\circ P[n_0](\sigma_{T_3})
 =P[n_1](\sigma_{T_1})\circ\delta_{\rm src}.
$$
This equation retains the original source triangle and unit components. The
unit and native comparison give its actual triangle transformation.

Source: derived here. -/
theorem nativeCompositionSourceConnecting_naturality (T : Triangle C₁)
    (n₀ n₁ : ℤ) (h : n₀ + 1 = n₁) :
    (P.shift n₀).map (a₁₃.app T.obj₃ ≫
        (natTransOfIsRightDerivedFunctorComp e L₁ L₂ L₃ W₁ a₁₂ a₂₃ a₁₃).app
          (L₁.obj T.obj₃)) ≫
        P.homologySequenceδ ((L₁ ⋙ RF₁₂ ⋙ RF₂₃).mapTriangle.obj T) n₀ n₁ h =
      P.homologySequenceδ ((F₁₃ ⋙ L₃).mapTriangle.obj T) n₀ n₁ h ≫
        (P.shift n₁).map (a₁₃.app T.obj₁ ≫
          (natTransOfIsRightDerivedFunctorComp e L₁ L₂ L₃ W₁ a₁₂ a₂₃ a₁₃).app
            (L₁.obj T.obj₁)) := by
  exact NatTrans.mapTriangle_connecting
    (a₁₃ ≫ whiskerLeft L₁
      (natTransOfIsRightDerivedFunctorComp e L₁ L₂ L₃ W₁ a₁₂ a₂₃ a₁₃)) P T n₀ n₁ h

/-- **Original-unit connecting maps and final-reader changes interchange.**
Retain $T,\sigma,\delta_{\rm src},\delta_{\rm der}$ above. For arbitrary
$H,K:A\to B$ and $b:H\to K$, put $s=P[n_0](\sigma_{T_3})$ and
$t=P[n_1](\sigma_{T_1})$. Then
$$
b_{P[n_1]R_{23}R_{12}L_1(T_1)}\circ H(\delta_{\rm der})\circ H(s)
 =K(t)\circ b_{P[n_1]L_3F_{13}(T_1)}\circ H(\delta_{\rm src}).
$$
The source units and endpoint signs are those of the original native triangles.
This requires only the stated shift compatibility and reader naturality.

Source: derived here. -/
theorem nativeCompositionSourceConnecting_reader_interchange (T : Triangle C₁)
    (n₀ n₁ : ℤ) (h : n₀ + 1 = n₁) (H K : A ⥤ B) (b : H ⟶ K) :
    H.map ((P.shift n₀).map (a₁₃.app T.obj₃ ≫
        (natTransOfIsRightDerivedFunctorComp e L₁ L₂ L₃ W₁ a₁₂ a₂₃ a₁₃).app
          (L₁.obj T.obj₃))) ≫
        H.map (P.homologySequenceδ ((L₁ ⋙ RF₁₂ ⋙ RF₂₃).mapTriangle.obj T) n₀ n₁ h) ≫
          b.app ((P.shift n₁).obj ((L₁ ⋙ RF₁₂ ⋙ RF₂₃).obj T.obj₁)) =
      H.map (P.homologySequenceδ ((F₁₃ ⋙ L₃).mapTriangle.obj T) n₀ n₁ h) ≫
        b.app ((P.shift n₁).obj ((F₁₃ ⋙ L₃).obj T.obj₁)) ≫
          K.map ((P.shift n₁).map (a₁₃.app T.obj₁ ≫
            (natTransOfIsRightDerivedFunctorComp e L₁ L₂ L₃ W₁ a₁₂ a₂₃ a₁₃).app
              (L₁.obj T.obj₁))) := by
  exact NatTrans.mapTriangle_connecting_reader_interchange
    (a₁₃ ≫ whiskerLeft L₁
      (natTransOfIsRightDerivedFunctorComp e L₁ L₂ L₃ W₁ a₁₂ a₂₃ a₁₃))
    P T n₀ n₁ h H K b

end CategoryTheory.Functor
