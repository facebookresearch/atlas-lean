/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Sites.DisjointPointwiseSheafCoproducts

/-!
# Pullback stability of pointwise sheaf coproducts

For a morphism into a pointwise coproduct, pulling back each summand inclusion gives a
coproduct presentation of the source. At each site object, the first projections identify
the sum of the pullbacks with the partition of the source sections by their image tags.
-/

@[expose] public section

noncomputable section

universe u v w

namespace CategoryTheory.Sheaf

open Limits

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {I : Type w}
  [J.IsLocallyConnectedSite] {F : I → Sheaf J (Type w)} {X : Sheaf J (Type w)}

/-- The cofan of the chosen pullbacks along the tagged inclusions, with first projections as
its legs. -/
def pointwiseSumPullbackCofan (f : X ⟶ pointwiseSum F) :
    Cofan (fun i ↦ pullback f (pointwiseSumι F i)) :=
  Cofan.mk X (fun i ↦ pullback.fst f (pointwiseSumι F i))

/-- The first projections of the chosen pullbacks exhibit the source as a coproduct in sheaves.
Pointwise, the tag-selection equivalences identify these projections with the inclusions of the
fibers of the image tag function. -/
def pointwiseSumPullbackCofanIsColimit (f : X ⟶ pointwiseSum F) :
    IsColimit (pointwiseSumPullbackCofan f) := by
  refine isColimitOfReflects (sheafToPresheaf J (Type w)) ?_
  apply evaluationJointlyReflectsColimits
  intro U
  let E := sheafToPresheaf J (Type w) ⋙ (evaluation Cᵒᵖ (Type w)).obj U
  change IsColimit (E.mapCocone (pointwiseSumPullbackCofan f))
  let e := Discrete.compNatIsoDiscrete (fun i ↦ pullback f (pointwiseSumι F i)) E
  let c : Cofan (fun i ↦ (pullback f (pointwiseSumι F i)).obj.obj U) :=
    (Cocone.precompose e.inv).obj (E.mapCocone (pointwiseSumPullbackCofan f))
  apply (IsColimit.precomposeHomEquiv e.symm _).1
  change IsColimit c
  let classify : X.obj.obj U → I := fun s ↦ (f.hom.app U s).1
  let sections := (Equiv.sigmaCongrRight (pullbackPointwiseSumιSectionsEquiv f · U)).trans
    (Equiv.sigmaFiberEquiv classify)
  exact ((Cofan.nonempty_isColimit_iff_bijective_fromSigma c).2
    (show Function.Bijective c.cofanTypes.fromSigma from sections.bijective)).some

/-- The canonical comparison from the literal pointwise coproduct of the chosen pullbacks to
the source sheaf. -/
def pointwiseSumPullbackIso (f : X ⟶ pointwiseSum F) :
    pointwiseSum (fun i ↦ pullback f (pointwiseSumι F i)) ≅ X :=
  (pointwiseSumCofanIsColimit _).coconePointUniqueUpToIso (pointwiseSumPullbackCofanIsColimit f)

/-- On each pullback summand the comparison is its actual first projection. -/
@[reassoc (attr := simp)]
theorem pointwiseSumι_pointwiseSumPullbackIso_hom (f : X ⟶ pointwiseSum F) (i : I) :
    pointwiseSumι (fun j ↦ pullback f (pointwiseSumι F j)) i ≫
      (pointwiseSumPullbackIso f).hom = pullback.fst f (pointwiseSumι F i) :=
  (pointwiseSumCofanIsColimit _).comp_coconePointUniqueUpToIso_hom
    (pointwiseSumPullbackCofanIsColimit f) (Discrete.mk i)

/-- The inverse comparison sends the image of each first projection to the corresponding
pointwise summand inclusion. -/
@[reassoc (attr := simp)]
theorem pullbackFst_pointwiseSumPullbackIso_inv (f : X ⟶ pointwiseSum F) (i : I) :
    pullback.fst f (pointwiseSumι F i) ≫ (pointwiseSumPullbackIso f).inv =
      pointwiseSumι (fun j ↦ pullback f (pointwiseSumι F j)) i :=
  (pointwiseSumCofanIsColimit _).comp_coconePointUniqueUpToIso_inv
    (pointwiseSumPullbackCofanIsColimit f) (Discrete.mk i)

end CategoryTheory.Sheaf
