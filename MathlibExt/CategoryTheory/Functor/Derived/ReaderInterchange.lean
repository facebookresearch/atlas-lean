/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Functor.Derived.CompositionCoefficientNaturality
public import Mathlib.CategoryTheory.Whiskering

/-!
# Reader changes and derived coefficient changes

Let $C_i,D_i$ be six categories with independent object and morphism universes.
Localizations $L_i:C_i\to D_i$, right derived units
$a_{ij}:L_j\circ F_{ij}\to R_{ij}\circ L_i$, and identifications
$e:F_{23}\circ F_{12}\cong F_{13}$ give the native comparison
$\kappa:R_{13}\to R_{23}\circ R_{12}$. A primed family gives $\kappa'$.

The coefficient square for $\kappa$ is compatible with a change of reader
$b:H\to K$, where $H,K:D_3\to E$ and $E$ has independently chosen universes.
Both the localized comparison and the original-unit reader retain this interchange.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Functor

namespace CategoryTheory.Functor

private theorem reader_cube {A B E : Type*} [Category* A] [Category* B] [Category* E]
    {F G F' G' : A ⥤ B} (k : F ⟶ G) (k' : F' ⟶ G')
    (s : F ⟶ F') (t : G ⟶ G') (hk : k ≫ t = s ≫ k')
    (H K : B ⥤ E) (b : H ⟶ K) (X : A) :
    H.map (k.app X) ≫ H.map (t.app X) ≫ b.app (G'.obj X) =
      H.map (s.app X) ≫ b.app (F'.obj X) ≫ K.map (k'.app X) := by
  have hx := congrArg (fun u => u.app X) hk
  change k.app X ≫ t.app X = s.app X ≫ k'.app X at hx
  calc
    _ = H.map (k.app X ≫ t.app X) ≫ b.app (G'.obj X) :=
      (H.map_comp_assoc _ _ _).symm
    _ = H.map (s.app X ≫ k'.app X) ≫ b.app (G'.obj X) :=
      congrArg (fun u => H.map u ≫ b.app (G'.obj X)) hx
    _ = H.map (s.app X) ≫ H.map (k'.app X) ≫ b.app (G'.obj X) :=
      H.map_comp_assoc _ _ _
    _ = _ :=
      congrArg (fun u => H.map (s.app X) ≫ u) (b.naturality (k'.app X))

universe u₁ v₁ u₂ v₂ u₃ v₃ w₁ z₁ w₂ z₂ w₃ z₃ uE vE

variable {C₁ : Type u₁} [Category.{v₁} C₁]
  {C₂ : Type u₂} [Category.{v₂} C₂] {C₃ : Type u₃} [Category.{v₃} C₃]
  {D₁ : Type w₁} [Category.{z₁} D₁]
  {D₂ : Type w₂} [Category.{z₂} D₂] {D₃ : Type w₃} [Category.{z₃} D₃]
  {E : Type uE} [Category.{vE} E]
  (L₁ : C₁ ⥤ D₁) (L₂ : C₂ ⥤ D₂) (L₃ : C₃ ⥤ D₃)
  (W₁ : MorphismProperty C₁) [L₁.IsLocalization W₁]
  (W₂ : MorphismProperty C₂) [L₂.IsLocalization W₂]
  {F₁₂ F₁₂' : C₁ ⥤ C₂} {F₂₃ F₂₃' : C₂ ⥤ C₃} {F₁₃ F₁₃' : C₁ ⥤ C₃}
  {RF₁₂ RF₁₂' : D₁ ⥤ D₂} {RF₂₃ RF₂₃' : D₂ ⥤ D₃}
  {RF₁₃ RF₁₃' : D₁ ⥤ D₃}
  (e : F₁₂ ⋙ F₂₃ ≅ F₁₃) (e' : F₁₂' ⋙ F₂₃' ≅ F₁₃')
  (a₁₂ : F₁₂ ⋙ L₂ ⟶ L₁ ⋙ RF₁₂) (a₁₂' : F₁₂' ⋙ L₂ ⟶ L₁ ⋙ RF₁₂')
  (a₂₃ : F₂₃ ⋙ L₃ ⟶ L₂ ⋙ RF₂₃) (a₂₃' : F₂₃' ⋙ L₃ ⟶ L₂ ⋙ RF₂₃')
  (a₁₃ : F₁₃ ⋙ L₃ ⟶ L₁ ⋙ RF₁₃) (a₁₃' : F₁₃' ⋙ L₃ ⟶ L₁ ⋙ RF₁₃')
  [RF₁₂.IsRightDerivedFunctor a₁₂ W₁] [RF₁₂'.IsRightDerivedFunctor a₁₂' W₁]
  [RF₂₃.IsRightDerivedFunctor a₂₃ W₂] [RF₂₃'.IsRightDerivedFunctor a₂₃' W₂]
  [RF₁₃.IsRightDerivedFunctor a₁₃ W₁] [RF₁₃'.IsRightDerivedFunctor a₁₃' W₁]
  (p₁₂ : F₁₂ ⟶ F₁₂') (p₂₃ : F₂₃ ⟶ F₂₃')
  (H K : D₃ ⥤ E) (b : H ⟶ K)

/-- **Coefficient and reader interchange.** In the displayed derived-unit context, let
$p_{12},p_{23}$ be source coefficient maps, let $r_{ij}$ be their native derived maps,
and let $b:H\to K$ change the reader. For every $X\in D_1$,
$$
b_{R'_{23}R'_{12}X}\circ H((r_{12}*r_{23})_X)\circ H(\kappa_X)
 =K(\kappa'_X)\circ b_{R'_{13}X}\circ H((r_{13})_X),
$$
where $p_{13}=e'\circ(p_{12}*p_{23})\circ e^{-1}$. Reader functors need no exactness
or preservation assumption.

Source: derived here. -/
theorem nativeCompositionReader_interchange (X : D₁) :
    H.map ((natTransOfIsRightDerivedFunctorComp e L₁ L₂ L₃ W₁ a₁₂ a₂₃ a₁₃).app X) ≫
        H.map ((rightDerivedNatTrans RF₁₂ RF₁₂' a₁₂ a₁₂' W₁
            (whiskerRight p₁₂ L₂) ◫
          rightDerivedNatTrans RF₂₃ RF₂₃' a₂₃ a₂₃' W₂
            (whiskerRight p₂₃ L₃)).app X) ≫
        b.app ((RF₁₂' ⋙ RF₂₃').obj X) =
      H.map ((rightDerivedNatTrans RF₁₃ RF₁₃' a₁₃ a₁₃' W₁
          (whiskerRight (e.inv ≫ (p₁₂ ◫ p₂₃) ≫ e'.hom) L₃)).app X) ≫
        b.app (RF₁₃'.obj X) ≫
        K.map ((natTransOfIsRightDerivedFunctorComp e' L₁ L₂ L₃ W₁
          a₁₂' a₂₃' a₁₃').app X) := by
  exact reader_cube _ _ _ _
    (nativeCompositionCoefficient_naturality L₁ L₂ L₃ W₁ e e'
      a₁₂ a₁₂' a₂₃ a₂₃' a₁₃ a₁₃' W₂ p₁₂ p₂₃) H K b X

/-- **Original-unit reader interchange.** Retain the same units, coefficient maps and reader
change. For $X\in C_1$, the map $H((a_{13})_X)$ followed by the comparison and coefficient
reader equals the original transformed unit reader:
$$
b_{R'_{23}R'_{12}L_1X}\circ H((r_{12}*r_{23})_{L_1X})
 \circ H(\kappa_{L_1X}\circ(a_{13})_X)
 =K(\kappa'_{L_1X}\circ(a'_{13})_X)
 \circ b_{L_3F'_{13}X}\circ H(L_3((p_{13})_X)).
$$
This retains the original source object and its native unit.

Source: derived here. -/
theorem nativeCompositionSourceReader_interchange (X : C₁) :
    H.map (a₁₃.app X ≫
        (natTransOfIsRightDerivedFunctorComp e L₁ L₂ L₃ W₁ a₁₂ a₂₃ a₁₃).app
          (L₁.obj X)) ≫
        H.map ((rightDerivedNatTrans RF₁₂ RF₁₂' a₁₂ a₁₂' W₁
            (whiskerRight p₁₂ L₂) ◫
          rightDerivedNatTrans RF₂₃ RF₂₃' a₂₃ a₂₃' W₂
            (whiskerRight p₂₃ L₃)).app (L₁.obj X)) ≫
        b.app ((RF₁₂' ⋙ RF₂₃').obj (L₁.obj X)) =
      H.map (L₃.map ((e.inv ≫ (p₁₂ ◫ p₂₃) ≫ e'.hom).app X)) ≫
        b.app (L₃.obj (F₁₃'.obj X)) ≫
        K.map (a₁₃'.app X ≫
          (natTransOfIsRightDerivedFunctorComp e' L₁ L₂ L₃ W₁
            a₁₂' a₂₃' a₁₃').app (L₁.obj X)) := by
  let s := whiskerRight (e.inv ≫ (p₁₂ ◫ p₂₃) ≫ e'.hom) L₃
  let t := whiskerLeft L₁
    (rightDerivedNatTrans RF₁₂ RF₁₂' a₁₂ a₁₂' W₁ (whiskerRight p₁₂ L₂) ◫
      rightDerivedNatTrans RF₂₃ RF₂₃' a₂₃ a₂₃' W₂ (whiskerRight p₂₃ L₃))
  let k := a₁₃ ≫ whiskerLeft L₁
    (natTransOfIsRightDerivedFunctorComp e L₁ L₂ L₃ W₁ a₁₂ a₂₃ a₁₃)
  let k' := a₁₃' ≫ whiskerLeft L₁
    (natTransOfIsRightDerivedFunctorComp e' L₁ L₂ L₃ W₁ a₁₂' a₂₃' a₁₃')
  have hk : k ≫ t = s ≫ k' := by
    ext Y
    change (a₁₃.app Y ≫
        (natTransOfIsRightDerivedFunctorComp e L₁ L₂ L₃ W₁ a₁₂ a₂₃ a₁₃).app
          (L₁.obj Y)) ≫ t.app Y =
      s.app Y ≫ (a₁₃'.app Y ≫
        (natTransOfIsRightDerivedFunctorComp e' L₁ L₂ L₃ W₁
          a₁₂' a₂₃' a₁₃').app (L₁.obj Y))
    simpa only [Category.assoc] using
      nativeCompositionCoefficient_sourceReader L₁ L₂ L₃ W₁ e e'
        a₁₂ a₁₂' a₂₃ a₂₃' a₁₃ a₁₃' W₂ p₁₂ p₂₃ Y
  exact reader_cube k k' s t hk H K b X

end CategoryTheory.Functor
