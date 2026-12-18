/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.CategoryTheory.Functor.Derived.RightDerivedComposition
public import Mathlib.CategoryTheory.Whiskering

/-!
# Coefficients in composition of right derived functors

Let $C_i,D_i$ be six categories, with independently chosen object and morphism universes.
Write $L_i:C_i\to D_i$, with $L_1,L_2$ localizing classes $W_1,W_2$. Units
$a_{ij}:L_j\circ F_{ij}\to R_{ij}\circ L_i$ and an identification
$e:F_{23}\circ F_{12}\cong F_{13}$ give the native comparison
$\kappa:R_{13}\to R_{23}\circ R_{12}$ whenever $a_{13}$ is a right derived unit.
A primed family consists of $F'_{ij},R'_{ij},a'_{ij},e'$ with the same categories and
localizations, and has comparison $\kappa'$. Each unit used to define a derived coefficient
map is a right derived unit along the corresponding $L_i$.

Compatible coefficient maps between two sets of these units give a commuting square for
$\kappa$. The square concerns the original comparison morphism and imposes no invertibility
condition on that morphism. Canonical coefficient maps are the native maps obtained from the
universal right derived units.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory

namespace CategoryTheory.Functor

universe u₁ v₁ u₂ v₂ u₃ v₃ w₁ z₁ w₂ z₂ w₃ z₃

variable {C₁ : Type u₁} [Category.{v₁} C₁]
  {C₂ : Type u₂} [Category.{v₂} C₂] {C₃ : Type u₃} [Category.{v₃} C₃]
  {D₁ : Type w₁} [Category.{z₁} D₁]
  {D₂ : Type w₂} [Category.{z₂} D₂] {D₃ : Type w₃} [Category.{z₃} D₃]
  (L₁ : C₁ ⥤ D₁) (L₂ : C₂ ⥤ D₂) (L₃ : C₃ ⥤ D₃)
  (W₁ : MorphismProperty C₁) [L₁.IsLocalization W₁]
  {F₁₂ F₁₂' : C₁ ⥤ C₂} {F₂₃ F₂₃' : C₂ ⥤ C₃} {F₁₃ F₁₃' : C₁ ⥤ C₃}
  {RF₁₂ RF₁₂' : D₁ ⥤ D₂} {RF₂₃ RF₂₃' : D₂ ⥤ D₃}
  {RF₁₃ RF₁₃' : D₁ ⥤ D₃}
  (e : F₁₂ ⋙ F₂₃ ≅ F₁₃) (e' : F₁₂' ⋙ F₂₃' ≅ F₁₃')
  (a₁₂ : F₁₂ ⋙ L₂ ⟶ L₁ ⋙ RF₁₂) (a₁₂' : F₁₂' ⋙ L₂ ⟶ L₁ ⋙ RF₁₂')
  (a₂₃ : F₂₃ ⋙ L₃ ⟶ L₂ ⋙ RF₂₃) (a₂₃' : F₂₃' ⋙ L₃ ⟶ L₂ ⋙ RF₂₃')
  (a₁₃ : F₁₃ ⋙ L₃ ⟶ L₁ ⋙ RF₁₃) (a₁₃' : F₁₃' ⋙ L₃ ⟶ L₁ ⋙ RF₁₃')
  [RF₁₃.IsRightDerivedFunctor a₁₃ W₁] [RF₁₃'.IsRightDerivedFunctor a₁₃' W₁]

private theorem compositionComparison_unit_coefficient
    (p₁₂ : F₁₂ ⟶ F₁₂') (p₂₃ : F₂₃ ⟶ F₂₃') (p₁₃ : F₁₃ ⟶ F₁₃')
    (r₁₂ : RF₁₂ ⟶ RF₁₂') (r₂₃ : RF₂₃ ⟶ RF₂₃') (r₁₃ : RF₁₃ ⟶ RF₁₃')
    (h₁₂ : a₁₂ ≫ whiskerLeft L₁ r₁₂ = whiskerRight p₁₂ L₂ ≫ a₁₂')
    (h₂₃ : a₂₃ ≫ whiskerLeft L₂ r₂₃ = whiskerRight p₂₃ L₃ ≫ a₂₃')
    (h₁₃ : a₁₃ ≫ whiskerLeft L₁ r₁₃ = whiskerRight p₁₃ L₃ ≫ a₁₃')
    (he : p₁₃ ≫ e'.inv = e.inv ≫ (p₁₂ ◫ p₂₃)) :
    natTransOfIsRightDerivedFunctorComp e L₁ L₂ L₃ W₁ a₁₂ a₂₃ a₁₃ ≫ (r₁₂ ◫ r₂₃) =
      r₁₃ ≫ natTransOfIsRightDerivedFunctorComp e' L₁ L₂ L₃ W₁ a₁₂' a₂₃' a₁₃' := by
  let k := natTransOfIsRightDerivedFunctorComp e L₁ L₂ L₃ W₁ a₁₂ a₂₃ a₁₃
  let k' := natTransOfIsRightDerivedFunctorComp e' L₁ L₂ L₃ W₁ a₁₂' a₂₃' a₁₃'
  rw [NatTrans.hcomp_eq_whiskerRight_comp_whiskerLeft]
  refine RF₁₃.rightDerived_ext a₁₃ W₁ _ _ _ ?_
  ext X
  have h₁₂X := congrArg (fun t => t.app X) h₁₂
  change a₁₂.app X ≫ r₁₂.app (L₁.obj X) =
    L₂.map (p₁₂.app X) ≫ a₁₂'.app X at h₁₂X
  have h₂₃X := congrArg (fun t => t.app (F₁₂'.obj X)) h₂₃
  change a₂₃.app (F₁₂'.obj X) ≫ r₂₃.app (L₂.obj (F₁₂'.obj X)) =
    L₃.map (p₂₃.app (F₁₂'.obj X)) ≫ a₂₃'.app (F₁₂'.obj X) at h₂₃X
  have h₁₃X := congrArg (fun t => t.app X) h₁₃
  change a₁₃.app X ≫ r₁₃.app (L₁.obj X) =
    L₃.map (p₁₃.app X) ≫ a₁₃'.app X at h₁₃X
  have heX := congrArg (fun t => t.app X) he
  rw [NatTrans.hcomp_eq_whiskerRight_comp_whiskerLeft] at heX
  change p₁₃.app X ≫ e'.inv.app X =
    e.inv.app X ≫ F₂₃.map (p₁₂.app X) ≫ p₂₃.app (F₁₂'.obj X) at heX
  have hn := a₂₃.naturality (p₁₂.app X)
  change L₃.map (F₂₃.map (p₁₂.app X)) ≫ a₂₃.app (F₁₂'.obj X) =
    a₂₃.app (F₁₂.obj X) ≫ RF₂₃.map (L₂.map (p₁₂.app X)) at hn
  change a₁₃.app X ≫ k.app (L₁.obj X) ≫
      RF₂₃.map (r₁₂.app (L₁.obj X)) ≫ r₂₃.app (RF₁₂'.obj (L₁.obj X)) =
    a₁₃.app X ≫ r₁₃.app (L₁.obj X) ≫ k'.app (L₁.obj X)
  calc
    _ = L₃.map (e.inv.app X) ≫ a₂₃.app (F₁₂.obj X) ≫ RF₂₃.map (a₁₂.app X) ≫
        RF₂₃.map (r₁₂.app (L₁.obj X)) ≫ r₂₃.app (RF₁₂'.obj (L₁.obj X)) := by
      simpa only [Category.assoc] using congrArg
        (fun f => f ≫ RF₂₃.map (r₁₂.app (L₁.obj X)) ≫
          r₂₃.app (RF₁₂'.obj (L₁.obj X)))
        (comp_natTransOfIsRightDerivedFunctorComp_app e L₁ L₂ L₃ W₁ a₁₂ a₂₃ a₁₃ X)
    _ = L₃.map (e.inv.app X) ≫ a₂₃.app (F₁₂.obj X) ≫
        RF₂₃.map (a₁₂.app X ≫ r₁₂.app (L₁.obj X)) ≫
          r₂₃.app (RF₁₂'.obj (L₁.obj X)) :=
      congrArg (fun f => L₃.map (e.inv.app X) ≫ a₂₃.app (F₁₂.obj X) ≫ f)
        (RF₂₃.map_comp_assoc _ _ _).symm
    _ = L₃.map (e.inv.app X) ≫ a₂₃.app (F₁₂.obj X) ≫
        RF₂₃.map (L₂.map (p₁₂.app X) ≫ a₁₂'.app X) ≫
          r₂₃.app (RF₁₂'.obj (L₁.obj X)) :=
      congrArg (fun f => L₃.map (e.inv.app X) ≫ a₂₃.app (F₁₂.obj X) ≫
        RF₂₃.map f ≫ r₂₃.app (RF₁₂'.obj (L₁.obj X))) h₁₂X
    _ = L₃.map (e.inv.app X) ≫ a₂₃.app (F₁₂.obj X) ≫
        RF₂₃.map (L₂.map (p₁₂.app X)) ≫ RF₂₃.map (a₁₂'.app X) ≫
          r₂₃.app (RF₁₂'.obj (L₁.obj X)) :=
      congrArg (fun f => L₃.map (e.inv.app X) ≫ a₂₃.app (F₁₂.obj X) ≫ f)
        (RF₂₃.map_comp_assoc _ _ _)
    _ = L₃.map (e.inv.app X) ≫ L₃.map (F₂₃.map (p₁₂.app X)) ≫
        a₂₃.app (F₁₂'.obj X) ≫ RF₂₃.map (a₁₂'.app X) ≫
          r₂₃.app (RF₁₂'.obj (L₁.obj X)) := by
      simpa only [Category.assoc] using congrArg (fun f =>
        L₃.map (e.inv.app X) ≫ f ≫ RF₂₃.map (a₁₂'.app X) ≫
          r₂₃.app (RF₁₂'.obj (L₁.obj X))) hn.symm
    _ = L₃.map (e.inv.app X) ≫ L₃.map (F₂₃.map (p₁₂.app X)) ≫
        a₂₃.app (F₁₂'.obj X) ≫ r₂₃.app (L₂.obj (F₁₂'.obj X)) ≫
          RF₂₃'.map (a₁₂'.app X) := by
      simpa only [Category.assoc] using congrArg (fun f =>
        L₃.map (e.inv.app X) ≫ L₃.map (F₂₃.map (p₁₂.app X)) ≫
          a₂₃.app (F₁₂'.obj X) ≫ f) (r₂₃.naturality (a₁₂'.app X))
    _ = L₃.map (e.inv.app X) ≫ L₃.map (F₂₃.map (p₁₂.app X)) ≫
        L₃.map (p₂₃.app (F₁₂'.obj X)) ≫ a₂₃'.app (F₁₂'.obj X) ≫
          RF₂₃'.map (a₁₂'.app X) := by
      simpa only [Category.assoc] using congrArg (fun f =>
        L₃.map (e.inv.app X) ≫ L₃.map (F₂₃.map (p₁₂.app X)) ≫ f ≫
          RF₂₃'.map (a₁₂'.app X)) h₂₃X
    _ = L₃.map (e.inv.app X ≫ F₂₃.map (p₁₂.app X) ≫ p₂₃.app (F₁₂'.obj X)) ≫
        a₂₃'.app (F₁₂'.obj X) ≫ RF₂₃'.map (a₁₂'.app X) := by
      simp only [Functor.map_comp, Category.assoc]
    _ = L₃.map (p₁₃.app X ≫ e'.inv.app X) ≫ a₂₃'.app (F₁₂'.obj X) ≫
        RF₂₃'.map (a₁₂'.app X) :=
      congrArg (fun f => L₃.map f ≫ a₂₃'.app (F₁₂'.obj X) ≫
        RF₂₃'.map (a₁₂'.app X)) heX.symm
    _ = L₃.map (p₁₃.app X) ≫ L₃.map (e'.inv.app X) ≫
        a₂₃'.app (F₁₂'.obj X) ≫ RF₂₃'.map (a₁₂'.app X) :=
      L₃.map_comp_assoc _ _ _
    _ = L₃.map (p₁₃.app X) ≫ a₁₃'.app X ≫ k'.app (L₁.obj X) :=
      congrArg (fun f => L₃.map (p₁₃.app X) ≫ f)
        (comp_natTransOfIsRightDerivedFunctorComp_app
          e' L₁ L₂ L₃ W₁ a₁₂' a₂₃' a₁₃' X).symm
    _ = _ := by
      simpa only [Category.assoc] using
        congrArg (fun f => f ≫ k'.app (L₁.obj X)) h₁₃X.symm

variable (W₂ : MorphismProperty C₂) [L₂.IsLocalization W₂]
  [RF₁₂.IsRightDerivedFunctor a₁₂ W₁] [RF₁₂'.IsRightDerivedFunctor a₁₂' W₁]
  [RF₂₃.IsRightDerivedFunctor a₂₃ W₂] [RF₂₃'.IsRightDerivedFunctor a₂₃' W₂]

/-- **Native coefficient square for derived composition.** For the six categories,
localizations and units in the module context, let $p_{12},p_{23}$ be source coefficient maps.
Transport their horizontal composite by $e,e'$ to obtain
$p_{13}=e'\circ(p_{12}*p_{23})\circ e^{-1}$, where $*$ denotes horizontal composition.
Let $r_{ij}$ be the native derived maps of $L_j(p_{ij})$, with all six units right derived.
Then
$$(r_{12}*r_{23})\circ\kappa=\kappa'\circ r_{13}.$$
Only the original right derived unit properties are required.

Source: derived here. -/
theorem nativeCompositionCoefficient_naturality
    (p₁₂ : F₁₂ ⟶ F₁₂') (p₂₃ : F₂₃ ⟶ F₂₃') :
    natTransOfIsRightDerivedFunctorComp e L₁ L₂ L₃ W₁ a₁₂ a₂₃ a₁₃ ≫
        (rightDerivedNatTrans RF₁₂ RF₁₂' a₁₂ a₁₂' W₁ (whiskerRight p₁₂ L₂) ◫
          rightDerivedNatTrans RF₂₃ RF₂₃' a₂₃ a₂₃' W₂ (whiskerRight p₂₃ L₃)) =
      rightDerivedNatTrans RF₁₃ RF₁₃' a₁₃ a₁₃' W₁
        (whiskerRight (e.inv ≫ (p₁₂ ◫ p₂₃) ≫ e'.hom) L₃) ≫
          natTransOfIsRightDerivedFunctorComp e' L₁ L₂ L₃ W₁ a₁₂' a₂₃' a₁₃' := by
  let p₁₃ : F₁₃ ⟶ F₁₃' := e.inv ≫ (p₁₂ ◫ p₂₃) ≫ e'.hom
  let r₁₂ : RF₁₂ ⟶ RF₁₂' :=
    rightDerivedNatTrans RF₁₂ RF₁₂' a₁₂ a₁₂' W₁ (whiskerRight p₁₂ L₂)
  let r₂₃ : RF₂₃ ⟶ RF₂₃' :=
    rightDerivedNatTrans RF₂₃ RF₂₃' a₂₃ a₂₃' W₂ (whiskerRight p₂₃ L₃)
  let r₁₃ : RF₁₃ ⟶ RF₁₃' :=
    rightDerivedNatTrans RF₁₃ RF₁₃' a₁₃ a₁₃' W₁ (whiskerRight p₁₃ L₃)
  have h₁₂ := rightDerivedNatTrans_fac RF₁₂ RF₁₂' a₁₂ a₁₂' W₁
    (whiskerRight p₁₂ L₂)
  have h₂₃ := rightDerivedNatTrans_fac RF₂₃ RF₂₃' a₂₃ a₂₃' W₂
    (whiskerRight p₂₃ L₃)
  have h₁₃ := rightDerivedNatTrans_fac RF₁₃ RF₁₃' a₁₃ a₁₃' W₁
    (whiskerRight p₁₃ L₃)
  have he : p₁₃ ≫ e'.inv = e.inv ≫ (p₁₂ ◫ p₂₃) := by
    dsimp only [p₁₃]
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  exact compositionComparison_unit_coefficient L₁ L₂ L₃ W₁ e e'
    a₁₂ a₁₂' a₂₃ a₂₃' a₁₃ a₁₃' p₁₂ p₂₃ p₁₃ r₁₂ r₂₃ r₁₃ h₁₂ h₂₃ h₁₃ he

/-- **Original-unit coefficient reader.** Retain the six categories, localizations and
right derived units above. For $p_{12},p_{23}$, set
$p_{13}=e'\circ(p_{12}*p_{23})\circ e^{-1}$, and let $r_{12},r_{23}$ be their native
derived coefficient maps. For every original object $X\in C_1$,
$$
(r_{12}*r_{23})_{L_1X}\circ\kappa_{L_1X}\circ(a_{13})_X
  =\kappa'_{L_1X}\circ(a'_{13})_X\circ L_3((p_{13})_X).
$$
This equality retains the unit on each original source object.

Source: derived here. -/
theorem nativeCompositionCoefficient_sourceReader
    (p₁₂ : F₁₂ ⟶ F₁₂') (p₂₃ : F₂₃ ⟶ F₂₃') (X : C₁) :
    a₁₃.app X ≫
        (natTransOfIsRightDerivedFunctorComp e L₁ L₂ L₃ W₁ a₁₂ a₂₃ a₁₃).app
          (L₁.obj X) ≫
        (rightDerivedNatTrans RF₁₂ RF₁₂' a₁₂ a₁₂' W₁ (whiskerRight p₁₂ L₂) ◫
          rightDerivedNatTrans RF₂₃ RF₂₃' a₂₃ a₂₃' W₂ (whiskerRight p₂₃ L₃)).app
            (L₁.obj X) =
      L₃.map ((e.inv ≫ (p₁₂ ◫ p₂₃) ≫ e'.hom).app X) ≫ a₁₃'.app X ≫
        (natTransOfIsRightDerivedFunctorComp e' L₁ L₂ L₃ W₁ a₁₂' a₂₃' a₁₃').app
          (L₁.obj X) := by
  let p₁₃ : F₁₃ ⟶ F₁₃' := e.inv ≫ (p₁₂ ◫ p₂₃) ≫ e'.hom
  let r₁₃ : RF₁₃ ⟶ RF₁₃' :=
    rightDerivedNatTrans RF₁₃ RF₁₃' a₁₃ a₁₃' W₁ (whiskerRight p₁₃ L₃)
  let k := natTransOfIsRightDerivedFunctorComp e L₁ L₂ L₃ W₁ a₁₂ a₂₃ a₁₃
  let k' := natTransOfIsRightDerivedFunctorComp e' L₁ L₂ L₃ W₁ a₁₂' a₂₃' a₁₃'
  have hn := congrArg (fun t => t.app (L₁.obj X))
    (nativeCompositionCoefficient_naturality L₁ L₂ L₃ W₁ e e'
      a₁₂ a₁₂' a₂₃ a₂₃' a₁₃ a₁₃' W₂ p₁₂ p₂₃)
  change k.app (L₁.obj X) ≫
      (rightDerivedNatTrans RF₁₂ RF₁₂' a₁₂ a₁₂' W₁ (whiskerRight p₁₂ L₂) ◫
        rightDerivedNatTrans RF₂₃ RF₂₃' a₂₃ a₂₃' W₂ (whiskerRight p₂₃ L₃)).app
          (L₁.obj X) =
    r₁₃.app (L₁.obj X) ≫ k'.app (L₁.obj X) at hn
  have hu := rightDerivedNatTrans_app RF₁₃ RF₁₃' a₁₃ a₁₃' W₁
    (whiskerRight p₁₃ L₃) X
  change a₁₃.app X ≫ r₁₃.app (L₁.obj X) =
    L₃.map (p₁₃.app X) ≫ a₁₃'.app X at hu
  calc
    _ = a₁₃.app X ≫ r₁₃.app (L₁.obj X) ≫ k'.app (L₁.obj X) :=
      congrArg (fun f => a₁₃.app X ≫ f) hn
    _ = (a₁₃.app X ≫ r₁₃.app (L₁.obj X)) ≫ k'.app (L₁.obj X) :=
      (Category.assoc _ _ _).symm
    _ = (L₃.map (p₁₃.app X) ≫ a₁₃'.app X) ≫ k'.app (L₁.obj X) :=
      congrArg (fun f => f ≫ k'.app (L₁.obj X)) hu
    _ = _ := Category.assoc _ _ _

end CategoryTheory.Functor
