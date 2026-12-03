/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

StacksFrontier/Homology/Injectives/KInjective/FunctorialResolution.lean (AxiomMath/Stacks).
Revision: ea58435651f8d008abd1b5ec5e534e75a56957bb
https://github.com/AxiomMath/Stacks
Licensed under the Apache License, Version 2.0.
https://www.apache.org/licenses/LICENSE-2.0
SPDX-License-Identifier: Apache-2.0
Upstream project authors (formalization.yaml): Kenny Lau, Brian Nugent,
Ashvin A. Swaminathan, Yunzhou Xie.
The pinned upstream file contains no file-specific copyright or author notice.
Adapted proof/source and API port by Toskua.
-/

module

public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.ColimCoyoneda
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.Monomorphisms
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
public import Mathlib.CategoryTheory.SmallObject.TransfiniteIteration

/-!
# Transfinite iteration of functorial successor maps

For an endofunctor `F : D ⥤ D` and a natural transformation `η : 𝟭 D ⟶ F`,
`SuccStruct.ofNatTrans η` starts at `𝟭 D` and sends an endofunctor `G` to `G ⋙ F`,
with successor map `Functor.whiskerLeft G η`. Its transfinite iteration takes
colimits in the functor category, so these colimits are computed at each object.

`iterateFunctorialStep F η κ` is the colimit of this tower indexed by
`κ.ord.ToType`. Its definition requires colimits of size `(w, w)` in `D` and a
bottom element of `κ.ord.ToType`. The composite successor of `M` and `N` uses
`F := M ⋙ N` and `η := composeFunctorialInclusions M N ηM ηN`, whose component
at `X` is `ηM.app X ≫ ηN.app (M.obj X)`.

In a Grothendieck abelian category, if every component of `η` is monic, then
all transitions and the inclusion into the final colimit are monic at each
object. If `κ` is regular, the indexing order is `κ`-filtered, and
`HasCardinalLT (Subobject X) κ`, every map from `X` to the iterate at `Y` factors
as a map to one stage followed by that stage's colimit inclusion.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe w v u

namespace CategoryTheory.SmallObject

/-- The transfinite iterate of `F` with successor map `η`, starting at `𝟭 D`.
The tower is indexed by `κ.ord.ToType`, which must have a bottom element, and
`D` must have colimits of size `(w, w)`. Successor stages compose on the right
with `F`, and limit stages are colimits in the functor category. -/
noncomputable def iterateFunctorialStep
    {D : Type*} [Category D] [CategoryTheory.Limits.HasColimitsOfSize.{w, w} D]
    (F : D ⥤ D) (η : 𝟭 D ⟶ F) (κ : Cardinal.{w})
    [OrderBot κ.ord.ToType] : D ⥤ D :=
  (CategoryTheory.SmallObject.SuccStruct.ofNatTrans η).iteration κ.ord.ToType

/-- The natural map from `𝟭 D` to `iterateFunctorialStep F η κ`.
Under the same colimit and bottom-element assumptions as the iterate, this is
the inverse of the zeroth-stage identification followed by its colimit inclusion. -/
noncomputable def iterateFunctorialStepInclusion
    {D : Type*} [Category D] [CategoryTheory.Limits.HasColimitsOfSize.{w, w} D]
    (F : D ⥤ D) (η : 𝟭 D ⟶ F) (κ : Cardinal.{w})
    [OrderBot κ.ord.ToType] : 𝟭 D ⟶ iterateFunctorialStep F η κ :=
  (CategoryTheory.SmallObject.SuccStruct.ofNatTrans η).ιIteration κ.ord.ToType

/-- Combine `ηM : 𝟭 D ⟶ M` and `ηN : 𝟭 D ⟶ N` into a successor map for `M ⋙ N`.
Its component at `X` is `ηM.app X ≫ ηN.app (M.obj X)`. -/
def composeFunctorialInclusions
    {D : Type*} [Category D] (M N : D ⥤ D)
    (ηM : 𝟭 D ⟶ M) (ηN : 𝟭 D ⟶ N) : 𝟭 D ⟶ M ⋙ N :=
  ηM ≫ Functor.whiskerLeft M ηN

/-- If every component of both `ηM` and `ηN` is monic, then
`ηM.app X ≫ ηN.app (M.obj X)` is monic for every object `X`.
This statement requires only a category. -/
theorem composeFunctorialInclusions_mono
    {D : Type*} [Category D] (M N : D ⥤ D)
    (ηM : 𝟭 D ⟶ M) (ηN : 𝟭 D ⟶ N)
    (hM : ∀ X, Mono (ηM.app X)) (hN : ∀ X, Mono (ηN.app X)) (X : D) :
    Mono ((composeFunctorialInclusions M N ηM ηN).app X) := by
  change Mono (ηM.app X ≫ ηN.app (M.obj X))
  exact mono_comp' (hM X) (hN (M.obj X))

namespace SuccStruct

/-- If a morphism property `P` holds on every component of `η : 𝟭 D ⟶ F`,
then every successor map of `ofNatTrans η`, evaluated at `Y`, satisfies `P`.
Indeed, the evaluated successor of `G` is `η.app (G.obj Y)`. -/
theorem ofNatTrans_prop_le_inverseImage {D : Type*} [Category D] {F : D ⥤ D}
    (η : 𝟭 D ⟶ F) (P : MorphismProperty D) (Y : D) (hη : ∀ Z, P (η.app Z)) :
    (CategoryTheory.SmallObject.SuccStruct.ofNatTrans η).prop ≤
      P.inverseImage ((CategoryTheory.evaluation D D).obj Y) := by
  change MorphismProperty.ofHoms (fun G : D ⥤ D => Functor.whiskerLeft G η) ≤ _
  rw [MorphismProperty.ofHoms_le_iff]
  exact fun G => hη (G.obj Y)

end SuccStruct

/-- In a Grothendieck abelian category with colimits of size `(w, w)`,
the inclusion into the transfinite iterate is monic at `X` if every component
of `η` is monic. The indexing order `κ.ord.ToType` must have a bottom element;
regularity of `κ` is not required for this monicity statement. -/
theorem iterateFunctorialStepInclusion_mono
    {D : Type*} [Category D] [Abelian D] [IsGrothendieckAbelian.{w} D]
    [CategoryTheory.Limits.HasColimitsOfSize.{w, w} D]
    (F : D ⥤ D) (η : 𝟭 D ⟶ F) (hη : ∀ X, Mono (η.app X))
    (κ : Cardinal.{w}) [OrderBot κ.ord.ToType] (X : D) :
    Mono ((iterateFunctorialStepInclusion F η κ).app X) := by
  let E := (CategoryTheory.evaluation D D).obj X
  let S := CategoryTheory.SmallObject.SuccStruct.ofNatTrans η
  have hstep : S.prop ≤ (MorphismProperty.monomorphisms D).inverseImage E :=
    SuccStruct.ofNatTrans_prop_le_inverseImage η _ X hη
  have hcomp := (S.transfiniteCompositionOfShapeιIteration κ.ord.ToType).ofLE hstep
  have hmono : MorphismProperty.monomorphisms D
      (E.map (S.ιIteration κ.ord.ToType)) := by
    exact MorphismProperty.transfiniteCompositionsOfShape_le _ _ _ hcomp.map.mem
  change Mono ((iterateFunctorialStepInclusion F η κ).app X)
  simpa [iterateFunctorialStepInclusion, iterateFunctorialStep, E, S,
    CategoryTheory.SmallObject.SuccStruct.ofNatTrans] using hmono

/-- In a Grothendieck abelian category with colimits of size `(w, w)`, every
transition `i ⟶ j` of the transfinite iteration is monic after evaluation at `X`
if every component of `η` is monic. The indexing order `κ.ord.ToType` must have
a bottom element. -/
theorem iterateFunctorialStepMap_mono
    {D : Type*} [Category D] [Abelian D] [IsGrothendieckAbelian.{w} D]
    [CategoryTheory.Limits.HasColimitsOfSize.{w, w} D]
    (F : D ⥤ D) (η : 𝟭 D ⟶ F) (hη : ∀ X, Mono (η.app X))
    (κ : Cardinal.{w}) [OrderBot κ.ord.ToType]
    (i j : κ.ord.ToType) (f : i ⟶ j) (X : D) :
    Mono ((((CategoryTheory.SmallObject.SuccStruct.ofNatTrans η).iterationFunctor
      κ.ord.ToType).map f).app X) := by
  let E := (CategoryTheory.evaluation D D).obj X
  let S := CategoryTheory.SmallObject.SuccStruct.ofNatTrans η
  have hstep : S.prop ≤ (MorphismProperty.monomorphisms D).inverseImage E :=
    SuccStruct.ofNatTrans_prop_le_inverseImage η _ X hη
  let hcomp := (S.transfiniteCompositionOfShapeιIteration κ.ord.ToType).ofLE hstep
  let hcompD := hcomp.map
  have hmono := hcompD.mem_map f
  change Mono (E.map ((S.iterationFunctor κ.ord.ToType).map f)) at hmono
  simpa [E] using hmono

/-- Let `D` be a Grothendieck abelian category with colimits of size `(w, w)`,
and assume every component of `η` is monic. If `κ` is regular,
`κ.ord.ToType` has a bottom element and is `κ`-filtered, and
`HasCardinalLT (Subobject X) κ`, then each map from `X` to the iterate at `Y`
factors through one stage. The equation uses that stage's actual colimit inclusion. -/
theorem factor_through_iterateFunctorialStep
    {D : Type*} [Category D] [Abelian D] [IsGrothendieckAbelian.{w} D]
    [CategoryTheory.Limits.HasColimitsOfSize.{w, w} D]
    (F : D ⥤ D) (η : 𝟭 D ⟶ F) (hη : ∀ X, Mono (η.app X))
    (κ : Cardinal.{w}) [Fact κ.IsRegular] [OrderBot κ.ord.ToType]
    [IsCardinalFiltered κ.ord.ToType κ] (X Y : D)
    (hX : HasCardinalLT (Subobject X) κ)
    (f : X ⟶ (iterateFunctorialStep F η κ).obj Y) :
    ∃ (i : κ.ord.ToType) (g : X ⟶
      (((CategoryTheory.SmallObject.SuccStruct.ofNatTrans η).iterationFunctor
        κ.ord.ToType).obj i).obj Y),
      f = g ≫ (((CategoryTheory.SmallObject.SuccStruct.ofNatTrans η).iterationCocone
        κ.ord.ToType).ι.app i).app Y := by
  let S := CategoryTheory.SmallObject.SuccStruct.ofNatTrans η
  let E := (CategoryTheory.evaluation D D).obj Y
  let T := S.iterationFunctor κ.ord.ToType ⋙ E
  let c : Cocone T := E.mapCocone (S.iterationCocone κ.ord.ToType)
  have hc : IsColimit c := isColimitOfPreserves E (S.isColimitIterationCocone κ.ord.ToType)
  have hmono : ∀ (i j : κ.ord.ToType) (u : i ⟶ j), Mono (T.map u) := by
    intro i j u
    dsimp [T, E]
    exact iterateFunctorialStepMap_mono F η hη κ i j u Y
  have hF : ∀ (i j : κ.ord.ToType) (u : i ⟶ j), Mono (T.map u) := hmono
  let : ∀ (i j : κ.ord.ToType) (u : i ⟶ j), Mono (T.map u) := hF
  let : IsGrothendieckAbelian.{w} D := inferInstance
  have hfactor :=
    CategoryTheory.IsGrothendieckAbelian.IsPresentable.surjectivity hc hX f
  simpa [T, E, c, S, iterateFunctorialStep] using hfactor

end CategoryTheory.SmallObject
