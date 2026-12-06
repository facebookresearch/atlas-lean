/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

/- Portions adapted from AxiomMath/Stacks, licensed under Apache 2.0. -/

public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.AlgebraicGeometry.Sites.AffineEtale
public import Mathlib.CategoryTheory.Limits.MorphismProperty
public import MathlibExt.AlgebraicGeometry.SmallEtaleGeometry
public import MathlibExt.AlgebraicGeometry.SmallEtaleKummerFunctoriality

/-!
# Base change on small étale sites

A scheme morphism `f : X ⟶ Y` induces the base-change functor
`Y.Etale ⥤ X.Etale`. It is continuous and preserves finite limits. Its object
formula is the pullback, and its compositor is the compositor
for restricted over categories. Direct images of sheaves consequently compose
for arbitrary coefficient categories.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u uA vA

namespace AlgebraicGeometry.Scheme

/-- A morphism `f : X ⟶ Y` induces the base-change functor `Y.Etale ⥤ X.Etale`. -/
def smallEtaleBaseChange {X Y : Scheme.{u}} (f : X ⟶ Y) : Y.Etale ⥤ X.Etale :=
  MathlibExt.AlgebraicGeometry.SmallEtaleGeometry.etaleBaseChange f

/-- The base-change functor is the one used by the small étale geometry API. -/
def smallEtaleBaseChangeGeometryIso {X Y : Scheme.{u}} (f : X ⟶ Y) :
    smallEtaleBaseChange f ≅
      MathlibExt.AlgebraicGeometry.SmallEtaleGeometry.etaleBaseChange f := Iso.refl _

/-- In universe zero, base change agrees with the functor used by the Kummer API. -/
def smallEtaleBaseChangeKummerIso {X Y : Scheme.{0}} (f : X ⟶ Y) :
    smallEtaleBaseChange f ≅
      MathlibExt.AlgebraicGeometry.SmallEtaleKummerFunctoriality.baseChange f :=
  NatIso.ofComponents (fun _ => Iso.refl _) (by
    intro U V a
    simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]
    apply (Scheme.Etale.forget X).map_injective
    rfl)

/-- For an étale morphism `V ⟶ Y`, the scheme underlying its base change
along `f : X ⟶ Y` is isomorphic to `X ×_Y V`. -/
def smallEtaleBaseChangeObjIso {X Y : Scheme.{u}} (f : X ⟶ Y) (V : Y.Etale) :
    ((smallEtaleBaseChange f).obj V).left ≅ pullback f V.hom :=
  pullbackSymmetry V.hom f

/-- The structure map in the object formula is the first pullback projection. -/
@[reassoc]
theorem smallEtaleBaseChangeObjIso_hom_fst {X Y : Scheme.{u}}
    (f : X ⟶ Y) (V : Y.Etale) :
    (smallEtaleBaseChangeObjIso f V).hom ≫ pullback.fst f V.hom =
      ((smallEtaleBaseChange f).obj V).hom :=
  pullbackSymmetry_hom_comp_fst V.hom f

/-- Small étale base change preserves finite limits. -/
instance smallEtaleBaseChange_preservesFiniteLimits {X Y : Scheme.{u}} (f : X ⟶ Y) :
    PreservesFiniteLimits (smallEtaleBaseChange f) := by
  let P : MorphismProperty Scheme.{u} := @AlgebraicGeometry.Etale
  let : P.HasPullbacksAlong f := ⟨fun _ _ ↦ inferInstance⟩
  let : P.IsStableUnderBaseChangeAlong f :=
    ⟨fun pb hg ↦ MorphismProperty.IsStableUnderBaseChange.of_isPullback pb hg⟩
  let F := smallEtaleBaseChange f
  let G := Scheme.Etale.forget Y
  let H := Scheme.Etale.forget X
  have hcomp : G ⋙ Over.pullback f = F ⋙ H := rfl
  let : PreservesLimitsOfShape WalkingCospan (F ⋙ H) := by
    rw [← hcomp]
    infer_instance
  let : PreservesLimitsOfShape WalkingCospan F :=
    preservesLimitsOfShape_of_reflects_of_preserves F H
  let : PreservesLimit (Functor.empty.{0} Y.Etale) (F ⋙ H) := by
    rw [← hcomp]
    infer_instance
  let : PreservesLimit (Functor.empty.{0} Y.Etale) F :=
    preservesLimit_of_reflects_of_preserves F H
  let : PreservesLimitsOfShape (Discrete PEmpty.{1}) F :=
    preservesLimitsOfShape_pempty_of_preservesTerminal F
  exact preservesFiniteLimits_of_preservesTerminal_and_pullbacks F

/-- Small étale base change is representably flat. -/
instance smallEtaleBaseChange_representablyFlat {X Y : Scheme.{u}} (f : X ⟶ Y) :
    RepresentablyFlat (smallEtaleBaseChange f) :=
  flat_of_preservesFiniteLimits _

/-- Small étale base change carries covering sieves to covering sieves. -/
instance smallEtaleBaseChange_isContinuous {X Y : Scheme.{u}} (f : X ⟶ Y) :
    (smallEtaleBaseChange f).IsContinuous Y.smallEtaleTopology X.smallEtaleTopology := by
  let P : MorphismProperty Scheme.{u} := @AlgebraicGeometry.Etale
  let : P.IsMultiplicative := inferInstance
  let : P.IsStableUnderBaseChange := inferInstance
  let : P.HasPullbacksAlong f := ⟨fun _ _ ↦ inferInstance⟩
  let : P.IsStableUnderBaseChangeAlong f :=
    ⟨fun pb hg ↦ MorphismProperty.IsStableUnderBaseChange.of_isPullback pb hg⟩
  let F := smallEtaleBaseChange f
  let G := Scheme.Etale.forget Y
  let H := Scheme.Etale.forget X
  let : G.LocallyCoverDense (Scheme.etaleTopology.over Y) := by
    change (MorphismProperty.Over.forget P ⊤ Y).LocallyCoverDense _
    infer_instance
  let : H.LocallyCoverDense (Scheme.etaleTopology.over X) := by
    change (MorphismProperty.Over.forget P ⊤ X).LocallyCoverDense _
    infer_instance
  have hcomp : G ⋙ Over.pullback f = F ⋙ H := rfl
  let : PreservesFiniteLimits F := smallEtaleBaseChange_preservesFiniteLimits f
  let : RepresentablyFlat F := smallEtaleBaseChange_representablyFlat f
  rw [Functor.isContinuous_iff_coverPreserving]
  refine ⟨?_⟩
  intro U S hS
  have hS0 : S ∈ G.restrictedTopology (Scheme.etaleTopology.over Y) U := by
    change S ∈ (MorphismProperty.Over.forget P ⊤ Y).restrictedTopology
      (Scheme.etaleTopology.over Y) U
    exact hS
  have hS' : S.functorPushforward G ∈ Scheme.etaleTopology.over Y (G.obj U) :=
    (Functor.mem_restrictedTopology_iff (G := G)
      (K := Scheme.etaleTopology.over Y)).1 hS0
  have hS'' : (S.functorPushforward G).functorPushforward (Over.pullback f) ∈
      Scheme.etaleTopology.over X ((Over.pullback f).obj (G.obj U)) :=
    (CoverPreserving.of_isContinuous (F := Over.pullback f)
      (J := Scheme.etaleTopology.over Y) (K := Scheme.etaleTopology.over X)).cover_preserve hS'
  have hS''' : (S.functorPushforward F).functorPushforward H ∈
      Scheme.etaleTopology.over X ((F ⋙ H).obj U) := by
    have hSsingle : S.functorPushforward (G ⋙ Over.pullback f) ∈
        Scheme.etaleTopology.over X ((G ⋙ Over.pullback f).obj U) := by
      rw [Sieve.functorPushforward_comp]
      exact hS''
    rw [hcomp] at hSsingle
    simpa only [Sieve.functorPushforward_comp] using hSsingle
  exact (Functor.mem_restrictedTopology_iff (G := H)
    (K := Scheme.etaleTopology.over X)).2 hS'''

/-- Base change preserves a terminal object of the small étale site. -/
def isTerminalSmallEtaleBaseChangeObj {X Y : Scheme.{u}} (f : X ⟶ Y)
    {T : Y.Etale} (hT : IsTerminal T) : IsTerminal ((smallEtaleBaseChange f).obj T) :=
  hT.isTerminalObj (smallEtaleBaseChange f)

/-- For `f : X ⟶ Y` and `g : Y ⟶ Z`, base change along `f ≫ g`
is isomorphic to base change along `g` followed by base change along `f`. -/
def smallEtaleBaseChangeComp {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    smallEtaleBaseChange (f ≫ g) ≅
      smallEtaleBaseChange g ⋙ smallEtaleBaseChange f := by
  letI : MorphismProperty.HasPullbacksAlong
      (@AlgebraicGeometry.Etale : MorphismProperty Scheme.{u}) f := ⟨fun _ _ ↦ inferInstance⟩
  letI : MorphismProperty.HasPullbacksAlong
      (@AlgebraicGeometry.Etale : MorphismProperty Scheme.{u}) g := ⟨fun _ _ ↦ inferInstance⟩
  letI : MorphismProperty.IsStableUnderBaseChangeAlong
      (@AlgebraicGeometry.Etale : MorphismProperty Scheme.{u}) f :=
    ⟨fun pb hg ↦ MorphismProperty.IsStableUnderBaseChange.of_isPullback pb hg⟩
  letI : MorphismProperty.IsStableUnderBaseChangeAlong
      (@AlgebraicGeometry.Etale : MorphismProperty Scheme.{u}) g :=
    ⟨fun pb hg ↦ MorphismProperty.IsStableUnderBaseChange.of_isPullback pb hg⟩
  exact MorphismProperty.Over.pullbackComp (P := @AlgebraicGeometry.Etale) (Q := ⊤) f g

/-- Direct images of sheaves compose along scheme morphisms for any coefficient
category. No limits or exactness condition on the coefficients is needed. -/
def smallEtaleDirectImageCompIso {A : Type uA} [Category.{vA} A]
    {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (smallEtaleBaseChange f).sheafPushforwardContinuous A
        Y.smallEtaleTopology X.smallEtaleTopology ⋙
      (smallEtaleBaseChange g).sheafPushforwardContinuous A
        Z.smallEtaleTopology Y.smallEtaleTopology ≅
      (smallEtaleBaseChange (f ≫ g)).sheafPushforwardContinuous A
        Z.smallEtaleTopology X.smallEtaleTopology :=
  Functor.sheafPushforwardContinuousComp' (smallEtaleBaseChangeComp f g).symm A _ _ _

end AlgebraicGeometry.Scheme
