/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/

module

public import MathlibExt.Algebra.Homology.ResolutionProductTail
public import Mathlib.Algebra.Homology.Single

/-!
# A single resolution layer of a chosen total

The layer retains the entire integer-indexed row and places it at the
original resolution degree. Its map into the corresponding tail is a native
chain map, and the next cutoff kills that map. Existence of the layer total
is derived from the given full total by an actual pointwise retract of each
diagonal family.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits Opposite

universe u v

namespace HomologicalComplex

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- The original component at the cutoff maps into the actual truncated
complex. The outgoing differential vanishes because its target lies below
the original cutoff. -/
def singleToResolutionStupidTrunc (K : ChainComplex C ℤ) (a : ℤ) :
    (single C (ComplexShape.down ℤ) a).obj (K.X a) ⟶
      K.stupidTrunc (ComplexShape.embeddingUpIntGE a).op :=
  mkHomFromSingle
    ((K.πStupidTrunc (ComplexShape.embeddingUpIntGE a).op).f a)
    (by
      intro k hak
      have hk : k < a := by
        change k + 1 = a at hak
        omega
      exact (K.isZero_stupidTrunc_X (ComplexShape.embeddingUpIntGE a).op k
        (fun n hn => by
          change a + (n : ℤ) = k at hn
          omega)).eq_of_tgt _ _)

/-- The cutoff component is the original single-object identification
followed by the actual truncation projection. -/
@[simp]
theorem singleToResolutionStupidTrunc_f_self (K : ChainComplex C ℤ) (a : ℤ) :
    (K.singleToResolutionStupidTrunc a).f a =
      (singleObjXSelf (ComplexShape.down ℤ) a (K.X a)).hom ≫
        (K.πStupidTrunc (ComplexShape.embeddingUpIntGE a).op).f a :=
  mkHomFromSingle_f _ _

end HomologicalComplex

namespace HomologicalComplex₂

variable {C : Type u} [Category.{v} C] [Abelian C]
  (K : HomologicalComplex₂ C (ComplexShape.down ℤ) (ComplexShape.down ℤ))

/-- The actual row at resolution degree `a`, placed at that same degree
in the second coordinate; all horizontal degrees remain integers. -/
def resolutionSingleLayer (a : ℤ) :
    HomologicalComplex₂ C (ComplexShape.down ℤ) (ComplexShape.down ℤ) :=
  ((HomologicalComplex.single C (ComplexShape.down ℤ) a).mapHomologicalComplex
    (ComplexShape.down ℤ)).obj (K.flip.X a)

/-- The layer maps into the actual resolution tail, using the original
component maps of the bicomplex and the native truncation projection. -/
def resolutionSingleLayerToTail (a : ℤ) :
    K.resolutionSingleLayer a ⟶ K.resolutionTail a where
  f q := (K.X q).singleToResolutionStupidTrunc a
  comm' q q' hqq' := by
    apply HomologicalComplex.from_single_hom_ext
    change ((HomologicalComplex.single C (ComplexShape.down ℤ) a).map
        ((K.d q q').f a)).f a ≫
        ((K.X q').singleToResolutionStupidTrunc a).f a =
      ((K.X q).singleToResolutionStupidTrunc a).f a ≫
        (HomologicalComplex.stupidTruncMap (K.d q q')
          (ComplexShape.embeddingUpIntGE a).op).f a
    rw [HomologicalComplex.single_map_f_self,
      HomologicalComplex.singleToResolutionStupidTrunc_f_self,
      HomologicalComplex.singleToResolutionStupidTrunc_f_self]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    apply (cancel_epi
      (HomologicalComplex.singleObjXSelf (ComplexShape.down ℤ) a ((K.X q).X a)).hom).2
    simpa only [HomologicalComplex.comp_f] using
      (congrArg (fun φ => φ.f a)
        (HomologicalComplex.πStupidTrunc_naturality (K.d q q')
          (ComplexShape.embeddingUpIntGE a).op)).symm

/-- The next cutoff kills the actual single-layer map. -/
@[reassoc]
theorem resolutionSingleLayerToTail_comp_nextCut (a : ℤ) :
    K.resolutionSingleLayerToTail a ≫
        K.resolutionTailMap a (a + 1) (by omega) = 0 := by
  ext q
  apply HomologicalComplex.from_single_hom_ext
  change ((K.X q).singleToResolutionStupidTrunc a).f a ≫
      ((K.X q).resolutionStupidTruncCut a (a + 1) (by omega)).f a = 0
  exact ((K.X q).isZero_stupidTrunc_X
    (ComplexShape.embeddingUpIntGE (a + 1)).op a (fun n hn => by
      change a + 1 + (n : ℤ) = a at hn
      omega)).eq_of_tgt _ _

/-- The objectwise inclusion of a single layer into the original graded
bicomplex. It is only used for the diagonal coproduct retract. -/
def resolutionSingleLayerInclusionf (a q r : ℤ) :
    ((K.resolutionSingleLayer a).X q).X r ⟶ (K.X q).X r := by
  by_cases hr : r = a
  · subst r
    exact (HomologicalComplex.singleObjXSelf (ComplexShape.down ℤ) a
      ((K.X q).X a)).hom
  · exact 0

/-- The matching objectwise projection from the original graded
bicomplex, retaining the original resolution degree. -/
def resolutionSingleLayerProjectionf (a q r : ℤ) :
    (K.X q).X r ⟶ ((K.resolutionSingleLayer a).X q).X r := by
  by_cases hr : r = a
  · subst r
    exact (HomologicalComplex.singleObjXSelf (ComplexShape.down ℤ) a
      ((K.X q).X a)).inv
  · exact 0

/-- Each actual layer object is a retract of the original component. -/
theorem resolutionSingleLayer_retraction (a q r : ℤ) :
    K.resolutionSingleLayerInclusionf a q r ≫
        K.resolutionSingleLayerProjectionf a q r =
      𝟙 (((K.resolutionSingleLayer a).X q).X r) := by
  by_cases hr : r = a
  · subst r
    simp only [resolutionSingleLayerInclusionf, resolutionSingleLayerProjectionf,
      dif_pos rfl, Iso.hom_inv_id]
  · exact (HomologicalComplex.isZero_single_obj_X (ComplexShape.down ℤ) a
      ((K.X q).X a) r hr).eq_of_src _ _

/-- Every single-layer total exists from the actual original total,
without an additional infinite-coproduct or convergence premise. -/
theorem hasTotal_resolutionSingleLayer [K.HasTotal (ComplexShape.down ℤ)] (a : ℤ) :
    (K.resolutionSingleLayer a).HasTotal (ComplexShape.down ℤ) := by
  intro n
  let F := K.toGradedObject.mapObjFun
    (ComplexShape.π (ComplexShape.down ℤ) (ComplexShape.down ℤ) (ComplexShape.down ℤ)) n
  let G := (K.resolutionSingleLayer a).toGradedObject.mapObjFun
    (ComplexShape.π (ComplexShape.down ℤ) (ComplexShape.down ℤ) (ComplexShape.down ℤ)) n
  letI : HasCoproduct F := inferInstance
  exact hasCoproduct_of_pointwiseRetract F G
    (fun x => K.resolutionSingleLayerInclusionf a x.1.1 x.1.2)
    (fun x => K.resolutionSingleLayerProjectionf a x.1.1 x.1.2)
    (fun x => K.resolutionSingleLayer_retraction a x.1.1 x.1.2)

end HomologicalComplex₂
