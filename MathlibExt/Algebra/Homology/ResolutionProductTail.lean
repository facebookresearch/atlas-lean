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

public import Mathlib.Algebra.Homology.TotalComplex
public import Mathlib.Algebra.Homology.Opposite
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.Embedding.StupidTrunc
public import MathlibExt.Algebra.Homology.TensorSignsDownInt
public import MathlibExt.CategoryTheory.Limits.Shapes.CoproductPointwiseRetract

/-!
# Resolution tails of a chosen product total

Truncating the second coordinate of an integer chain bicomplex preserves
existence of its given coproduct total. Each truncated diagonal is a pointwise
retract of the original diagonal. Passing to the opposite category gives
actual product-total tail complexes and their monomorphisms into the same
original product total.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits Opposite

universe u v

namespace ComplexShape.Embedding

/-- Stupid truncation preserves zero morphisms by restriction and extension. -/
instance stupidTruncFunctor_preservesZeroMorphisms
    {I J : Type*} {c : ComplexShape I} {c' : ComplexShape J}
    {C : Type u} [Category.{v} C] [HasZeroMorphisms C] [HasZeroObject C]
    (e : c.Embedding c') [e.IsRelIff] :
    (e.stupidTruncFunctor C).PreservesZeroMorphisms where
  map_zero K L :=
    (congrArg (fun f => (e.extendFunctor C).map f)
      ((e.restrictionFunctor C).map_zero K L)).trans
        ((e.extendFunctor C).map_zero _ _)

end ComplexShape.Embedding

namespace HomologicalComplex

/-- Relation reflection for this same native opposite embedding is the
native opposite transport of the existing integer-embedding structure. -/
instance resolutionTailEmbedding_opIsRelIff (p : ℤ) :
    (show ((ComplexShape.up ℕ).symm).Embedding (ComplexShape.down ℤ) from
      (ComplexShape.embeddingUpIntGE p).op).IsRelIff := by
  letI : (ComplexShape.embeddingUpIntGE p).IsRelIff :=
    ComplexShape.instIsRelIffNatIntEmbeddingUpIntGE p
  exact ComplexShape.Embedding.instIsRelIffOp (e := ComplexShape.embeddingUpIntGE p)

/-- The actual opposite of the native lower integer embedding carries the
native upper-truncation structure. The explicit native transport avoids
inferring the source embedding through the opposite-shape expression. -/
instance resolutionTailEmbedding_opIsTruncLE (p : ℤ) :
    (show ((ComplexShape.up ℕ).symm).Embedding (ComplexShape.down ℤ) from
      (ComplexShape.embeddingUpIntGE p).op).IsTruncLE := by
  letI : (ComplexShape.embeddingUpIntGE p).IsTruncGE :=
    ComplexShape.instIsTruncGENatIntEmbeddingUpIntGE p
  exact ComplexShape.Embedding.instIsTruncLEOpOfIsTruncGE
    (e := ComplexShape.embeddingUpIntGE p)

/-- The native shifted opposite embedding, transported through the
native equality of the opposite up shape with the down shape. -/
def resolutionTailEmbedding (p : ℤ) :
    ((ComplexShape.up ℕ).symm).Embedding (ComplexShape.down ℤ) :=
  Eq.mp (congrArg
    (fun c : ComplexShape ℤ => ((ComplexShape.up ℕ).symm).Embedding c)
    (show (ComplexShape.up ℤ).symm = ComplexShape.down ℤ from rfl))
      (ComplexShape.embeddingUpIntGE p).op

/-- The typed view is the same native embedding, with no change to its data. -/
theorem resolutionTailEmbedding_eq_op (p : ℤ) :
    resolutionTailEmbedding p =
      (show ((ComplexShape.up ℕ).symm).Embedding (ComplexShape.down ℤ) from
        (ComplexShape.embeddingUpIntGE p).op) := rfl

@[simp]
lemma resolutionTailEmbedding_f (p : ℤ) (n : ℕ) :
    (resolutionTailEmbedding p).f n = p + (n : ℤ) := rfl

instance resolutionTailEmbedding_isRelIff (p : ℤ) :
    (resolutionTailEmbedding p).IsRelIff := resolutionTailEmbedding_opIsRelIff p

instance resolutionTailEmbedding_isTruncLE (p : ℤ) :
    (resolutionTailEmbedding p).IsTruncLE := resolutionTailEmbedding_opIsTruncLE p

/-- The native resolution truncation projection is epic in each chain degree. -/
instance resolutionStupidTruncProjection_f_epi
    {C : Type u} [Category.{v} C] [Abelian C]
    (K : ChainComplex C ℤ) (a p : ℤ) :
    Epi ((K.πStupidTrunc (HomologicalComplex.resolutionTailEmbedding a)).f p) :=
  HomologicalComplex.instEpiFπStupidTrunc (K := K)
    (e := (show ((ComplexShape.up ℕ).symm).Embedding (ComplexShape.down ℤ) from
      (HomologicalComplex.resolutionTailEmbedding a))) p

/-- The same native projection is an epimorphism of chain complexes. -/
instance resolutionStupidTruncProjection_epi
    {C : Type u} [Category.{v} C] [Abelian C]
    (K : ChainComplex C ℤ) (a : ℤ) :
    Epi (K.πStupidTrunc (HomologicalComplex.resolutionTailEmbedding a)) :=
  HomologicalComplex.instEpiπStupidTrunc (K := K)
    (e := (show ((ComplexShape.up ℕ).symm).Embedding (ComplexShape.down ℤ) from
      (HomologicalComplex.resolutionTailEmbedding a)))

/-- In an actual retained chain degree, the native projection and its
objectwise section also compose to the original identity. -/
theorem resolutionStupidTruncf_projection_section
    {C : Type u} [Category.{v} C] [Abelian C]
    (K : ChainComplex C ℤ) (a : ℤ) (m : ℕ) :
    K.πStupidTruncf (HomologicalComplex.resolutionTailEmbedding a)
        ((HomologicalComplex.resolutionTailEmbedding a).f m) ≫
      K.ιStupidTruncf (HomologicalComplex.resolutionTailEmbedding a)
        ((HomologicalComplex.resolutionTailEmbedding a).f m) = 𝟙 _ := by
  let e : ((ComplexShape.up ℕ).symm).Embedding (ComplexShape.down ℤ) :=
    (HomologicalComplex.resolutionTailEmbedding a)
  change K.πStupidTruncf e (e.f m) ≫ K.ιStupidTruncf e (e.f m) = 𝟙 _
  exact (congrArg₂
    (fun (f : K.X (e.f m) ⟶ (K.stupidTrunc e).X (e.f m))
      (g : (K.stupidTrunc e).X (e.f m) ⟶ K.X (e.f m)) => f ≫ g)
    (K.πStupidTruncf_eq e m) (K.ιStupidTruncf_eq e m)).trans
      (Iso.inv_hom_id ((K.restriction e).extendXIso e rfl))

/-- The native objectwise inclusion retracts the native projection to a
stupid truncation, even when that inclusion is not a chain map. -/
theorem stupidTruncSection_retraction {C : Type u} [Category.{v} C] [Abelian C]
    {I J : Type*} {c : ComplexShape I} {c' : ComplexShape J}
    (K : HomologicalComplex C c') (e : c.Embedding c') [e.IsRelIff] (j : J) :
    K.ιStupidTruncf e j ≫ K.πStupidTruncf e j = 𝟙 ((K.stupidTrunc e).X j) := by
  by_cases hj : ∃ i, e.f i = j
  · obtain ⟨i, rfl⟩ := hj
    rw [ιStupidTruncf_eq, πStupidTruncf_eq]
    exact Iso.hom_inv_id _
  · exact (K.isZero_stupidTrunc_X e j (fun i hi => hj ⟨i, hi⟩)).eq_of_src _ _

/-- For nested integer tails, the native objectwise inclusion into the
original complex followed by the later projection factors the earlier projection. -/
theorem stupidTruncProjection_cut_factor {C : Type u} [Category.{v} C] [Abelian C]
    (K : ChainComplex C ℤ) (a b : ℤ) (hab : a ≤ b) (p : ℤ) :
    ((K.πStupidTrunc (HomologicalComplex.resolutionTailEmbedding a)).f p) ≫
        (K.ιStupidTruncf (HomologicalComplex.resolutionTailEmbedding a) p ≫
          ((K.πStupidTrunc (HomologicalComplex.resolutionTailEmbedding b)).f p)) =
      (K.πStupidTrunc (HomologicalComplex.resolutionTailEmbedding b)).f p := by
  by_cases ha : a ≤ p
  · obtain ⟨k, rfl⟩ := Int.le.dest ha
    change K.πStupidTruncf (HomologicalComplex.resolutionTailEmbedding a)
        ((HomologicalComplex.resolutionTailEmbedding a).f k) ≫
      (K.ιStupidTruncf (HomologicalComplex.resolutionTailEmbedding a)
        ((HomologicalComplex.resolutionTailEmbedding a).f k) ≫ _) = _
    have hπι := resolutionStupidTruncf_projection_section K a k
    exact (Category.assoc
      (K.πStupidTruncf (HomologicalComplex.resolutionTailEmbedding a)
        ((HomologicalComplex.resolutionTailEmbedding a).f k))
      (K.ιStupidTruncf (HomologicalComplex.resolutionTailEmbedding a)
        ((HomologicalComplex.resolutionTailEmbedding a).f k))
      ((K.πStupidTrunc (HomologicalComplex.resolutionTailEmbedding b)).f (a + (k : ℤ)))).symm.trans
        ((congrArg (fun f => f ≫
          (K.πStupidTrunc (HomologicalComplex.resolutionTailEmbedding b)).f (a + (k : ℤ))) hπι).trans
            (Category.id_comp _))
  · exact (K.isZero_stupidTrunc_X (HomologicalComplex.resolutionTailEmbedding b) p (fun k hk => by
      change b + (k : ℤ) = p at hk
      omega)).eq_of_tgt _ _

/-- The actual chain-map quotient between two nested integer resolution tails. -/
def resolutionStupidTruncCut {C : Type u} [Category.{v} C] [Abelian C]
    (K : ChainComplex C ℤ) (a b : ℤ) (hab : a ≤ b) :
    K.stupidTrunc (HomologicalComplex.resolutionTailEmbedding a) ⟶
      K.stupidTrunc (HomologicalComplex.resolutionTailEmbedding b) where
  f p := K.ιStupidTruncf (HomologicalComplex.resolutionTailEmbedding a) p ≫
    (K.πStupidTrunc (HomologicalComplex.resolutionTailEmbedding b)).f p
  comm' p p' h := by
    apply (cancel_epi ((K.πStupidTrunc (HomologicalComplex.resolutionTailEmbedding a)).f p)).1
    symm
    calc
      (K.πStupidTrunc (HomologicalComplex.resolutionTailEmbedding a)).f p ≫
          ((K.stupidTrunc (HomologicalComplex.resolutionTailEmbedding a)).d p p' ≫
            (K.ιStupidTruncf (HomologicalComplex.resolutionTailEmbedding a) p' ≫
              (K.πStupidTrunc (HomologicalComplex.resolutionTailEmbedding b)).f p')) =
        ((K.πStupidTrunc (HomologicalComplex.resolutionTailEmbedding a)).f p ≫
          (K.stupidTrunc (HomologicalComplex.resolutionTailEmbedding a)).d p p') ≫ _ :=
            (Category.assoc _ _ _).symm
      _ = (K.d p p' ≫ (K.πStupidTrunc (HomologicalComplex.resolutionTailEmbedding a)).f p') ≫ _ := by
            rw [(K.πStupidTrunc (HomologicalComplex.resolutionTailEmbedding a)).comm]
      _ = K.d p p' ≫
          ((K.πStupidTrunc (HomologicalComplex.resolutionTailEmbedding a)).f p' ≫ _) :=
            Category.assoc _ _ _
      _ = K.d p p' ≫ (K.πStupidTrunc (HomologicalComplex.resolutionTailEmbedding b)).f p' := by
            rw [stupidTruncProjection_cut_factor K a b hab p']
      _ = (K.πStupidTrunc (HomologicalComplex.resolutionTailEmbedding b)).f p ≫
          (K.stupidTrunc (HomologicalComplex.resolutionTailEmbedding b)).d p p' :=
            ((K.πStupidTrunc (HomologicalComplex.resolutionTailEmbedding b)).comm p p').symm
      _ = ((K.πStupidTrunc (HomologicalComplex.resolutionTailEmbedding a)).f p ≫ _) ≫
          (K.stupidTrunc (HomologicalComplex.resolutionTailEmbedding b)).d p p' := by
            rw [stupidTruncProjection_cut_factor K a b hab p]
      _ = (K.πStupidTrunc (HomologicalComplex.resolutionTailEmbedding a)).f p ≫
          (_ ≫ (K.stupidTrunc (HomologicalComplex.resolutionTailEmbedding b)).d p p') :=
            Category.assoc _ _ _

/-- The nested-tail quotient preserves the actual original truncation projections. -/
@[reassoc]
theorem πStupidTrunc_resolutionStupidTruncCut
    {C : Type u} [Category.{v} C] [Abelian C]
    (K : ChainComplex C ℤ) (a b : ℤ) (hab : a ≤ b) :
    K.πStupidTrunc (HomologicalComplex.resolutionTailEmbedding a) ≫
        K.resolutionStupidTruncCut a b hab =
      K.πStupidTrunc (HomologicalComplex.resolutionTailEmbedding b) := by
  ext p
  change (K.πStupidTrunc (HomologicalComplex.resolutionTailEmbedding a)).f p ≫
      (K.ιStupidTruncf (HomologicalComplex.resolutionTailEmbedding a) p ≫
        (K.πStupidTrunc (HomologicalComplex.resolutionTailEmbedding b)).f p) =
    (K.πStupidTrunc (HomologicalComplex.resolutionTailEmbedding b)).f p
  exact stupidTruncProjection_cut_factor K a b hab p

instance resolutionStupidTruncCut_f_epi
    {C : Type u} [Category.{v} C] [Abelian C]
    (K : ChainComplex C ℤ) (a b : ℤ) (hab : a ≤ b) (p : ℤ) :
    Epi ((K.resolutionStupidTruncCut a b hab).f p) :=
  epi_of_epi_fac (stupidTruncProjection_cut_factor K a b hab p)

/-- The nested-tail quotient is an epimorphism of the actual complexes. -/
instance resolutionStupidTruncCut_epi
    {C : Type u} [Category.{v} C] [Abelian C]
    (K : ChainComplex C ℤ) (a b : ℤ) (hab : a ≤ b) :
    Epi (K.resolutionStupidTruncCut a b hab) :=
  HomologicalComplex.epi_of_epi_f _ (fun p => inferInstance)

/-- Identity cuts are identities, by cancellation of the native quotient projection. -/
@[simp]
theorem resolutionStupidTruncCut_refl
    {C : Type u} [Category.{v} C] [Abelian C] (K : ChainComplex C ℤ) (a : ℤ) :
    K.resolutionStupidTruncCut a a le_rfl = 𝟙 _ := by
  apply (cancel_epi (K.πStupidTrunc (HomologicalComplex.resolutionTailEmbedding a))).1
  rw [πStupidTrunc_resolutionStupidTruncCut, Category.comp_id]

/-- Successive cuts compose to the same direct quotient, with the actual projections. -/
@[reassoc]
theorem resolutionStupidTruncCut_comp
    {C : Type u} [Category.{v} C] [Abelian C] (K : ChainComplex C ℤ)
    (a b c : ℤ) (hab : a ≤ b) (hbc : b ≤ c) :
    K.resolutionStupidTruncCut a b hab ≫ K.resolutionStupidTruncCut b c hbc =
      K.resolutionStupidTruncCut a c (hab.trans hbc) := by
  apply (cancel_epi (K.πStupidTrunc (HomologicalComplex.resolutionTailEmbedding a))).1
  rw [← Category.assoc, πStupidTrunc_resolutionStupidTruncCut,
    πStupidTrunc_resolutionStupidTruncCut, πStupidTrunc_resolutionStupidTruncCut]

end HomologicalComplex

namespace HomologicalComplex₂

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- The actual second-coordinate stupid truncation to resolution degrees at
least `a`, using the native shifted integer embedding. -/
@[implicit_reducible]
def resolutionTail (K : HomologicalComplex₂ C (ComplexShape.down ℤ)
    (ComplexShape.down ℤ)) (a : ℤ) :
    HomologicalComplex₂ C (ComplexShape.down ℤ) (ComplexShape.down ℤ) :=
  (((HomologicalComplex.resolutionTailEmbedding a).stupidTruncFunctor C).mapHomologicalComplex
    (ComplexShape.down ℤ)).obj K

/-- The native truncation-functor entry retains the prior restriction–extension model. -/
private theorem resolutionTail_eq_restriction_extend
    (K : HomologicalComplex₂ C (ComplexShape.down ℤ) (ComplexShape.down ℤ)) (a : ℤ) :
    K.resolutionTail a =
      ((((HomologicalComplex.resolutionTailEmbedding a).restrictionFunctor C) ⋙
        ((HomologicalComplex.resolutionTailEmbedding a).extendFunctor C)).mapHomologicalComplex
          (ComplexShape.down ℤ)).obj K := rfl

/-- The actual quotient to the second-coordinate resolution tail. -/
def resolutionTailProjection (K : HomologicalComplex₂ C (ComplexShape.down ℤ)
    (ComplexShape.down ℤ)) (a : ℤ) : K ⟶ K.resolutionTail a where
  f q := (K.X q).πStupidTrunc (HomologicalComplex.resolutionTailEmbedding a)
  comm' q q' h := by
    change (K.X q).πStupidTrunc (HomologicalComplex.resolutionTailEmbedding a) ≫
        HomologicalComplex.stupidTruncMap (K.d q q') (HomologicalComplex.resolutionTailEmbedding a) =
      K.d q q' ≫ (K.X q').πStupidTrunc (HomologicalComplex.resolutionTailEmbedding a)
    exact HomologicalComplex.πStupidTrunc_naturality (K.d q q')
      (show ((ComplexShape.up ℕ).symm).Embedding (ComplexShape.down ℤ) from
        (HomologicalComplex.resolutionTailEmbedding a))

/-- The actual projection to an integer resolution tail is epic as a
morphism of bicomplexes. -/
instance resolutionTailProjection_epi
    (K : HomologicalComplex₂ C (ComplexShape.down ℤ) (ComplexShape.down ℤ)) (a : ℤ) :
    Epi (K.resolutionTailProjection a) := by
  apply HomologicalComplex.epi_of_epi_f
  intro q
  change Epi ((K.X q).πStupidTrunc (HomologicalComplex.resolutionTailEmbedding a))
  infer_instance

/-- The actual quotient between two nested resolution-tail bicomplexes. -/
def resolutionTailMap
    (K : HomologicalComplex₂ C (ComplexShape.down ℤ) (ComplexShape.down ℤ))
    (a b : ℤ) (hab : a ≤ b) : K.resolutionTail a ⟶ K.resolutionTail b where
  f q := (K.X q).resolutionStupidTruncCut a b hab
  comm' q q' h := by
    apply (cancel_epi ((K.X q).πStupidTrunc (HomologicalComplex.resolutionTailEmbedding a))).1
    symm
    change (K.X q).πStupidTrunc (HomologicalComplex.resolutionTailEmbedding a) ≫
        (HomologicalComplex.stupidTruncMap (K.d q q') (HomologicalComplex.resolutionTailEmbedding a) ≫
          (K.X q').resolutionStupidTruncCut a b hab) =
      (K.X q).πStupidTrunc (HomologicalComplex.resolutionTailEmbedding a) ≫
        ((K.X q).resolutionStupidTruncCut a b hab ≫
          HomologicalComplex.stupidTruncMap (K.d q q') (HomologicalComplex.resolutionTailEmbedding b))
    calc
      _ = ((K.X q).πStupidTrunc (HomologicalComplex.resolutionTailEmbedding a) ≫
          HomologicalComplex.stupidTruncMap (K.d q q') (HomologicalComplex.resolutionTailEmbedding a)) ≫
            (K.X q').resolutionStupidTruncCut a b hab := (Category.assoc _ _ _).symm
      _ = (K.d q q' ≫ (K.X q').πStupidTrunc (HomologicalComplex.resolutionTailEmbedding a)) ≫
          (K.X q').resolutionStupidTruncCut a b hab := by
            rw [HomologicalComplex.πStupidTrunc_naturality]
      _ = K.d q q' ≫ (K.X q').πStupidTrunc (HomologicalComplex.resolutionTailEmbedding b) := by
            rw [Category.assoc, HomologicalComplex.πStupidTrunc_resolutionStupidTruncCut]
      _ = (K.X q).πStupidTrunc (HomologicalComplex.resolutionTailEmbedding b) ≫
          HomologicalComplex.stupidTruncMap (K.d q q') (HomologicalComplex.resolutionTailEmbedding b) :=
            (HomologicalComplex.πStupidTrunc_naturality (K.d q q') _).symm
      _ = ((K.X q).πStupidTrunc (HomologicalComplex.resolutionTailEmbedding a) ≫
          (K.X q).resolutionStupidTruncCut a b hab) ≫
            HomologicalComplex.stupidTruncMap (K.d q q') (HomologicalComplex.resolutionTailEmbedding b) := by
            rw [HomologicalComplex.πStupidTrunc_resolutionStupidTruncCut]
      _ = _ := Category.assoc _ _ _

/-- The direct quotient and successive tail quotient are the same actual map. -/
@[reassoc]
theorem resolutionTailProjection_map
    (K : HomologicalComplex₂ C (ComplexShape.down ℤ) (ComplexShape.down ℤ))
    (a b : ℤ) (hab : a ≤ b) :
    K.resolutionTailProjection a ≫ K.resolutionTailMap a b hab = K.resolutionTailProjection b := by
  apply HomologicalComplex.Hom.ext
  funext q
  change (K.X q).πStupidTrunc (HomologicalComplex.resolutionTailEmbedding a) ≫
      (K.X q).resolutionStupidTruncCut a b hab =
    (K.X q).πStupidTrunc (HomologicalComplex.resolutionTailEmbedding b)
  exact HomologicalComplex.πStupidTrunc_resolutionStupidTruncCut (K.X q) a b hab

instance resolutionTailMap_epi
    (K : HomologicalComplex₂ C (ComplexShape.down ℤ) (ComplexShape.down ℤ))
    (a b : ℤ) (hab : a ≤ b) : Epi (K.resolutionTailMap a b hab) :=
  epi_of_epi_fac (K.resolutionTailProjection_map a b hab)

@[simp]
theorem resolutionTailMap_refl
    (K : HomologicalComplex₂ C (ComplexShape.down ℤ) (ComplexShape.down ℤ)) (a : ℤ) :
    K.resolutionTailMap a a le_rfl = 𝟙 _ := by
  apply (cancel_epi (K.resolutionTailProjection a)).1
  rw [resolutionTailProjection_map, Category.comp_id]

@[reassoc]
theorem resolutionTailMap_comp
    (K : HomologicalComplex₂ C (ComplexShape.down ℤ) (ComplexShape.down ℤ))
    (a b c : ℤ) (hab : a ≤ b) (hbc : b ≤ c) :
    K.resolutionTailMap a b hab ≫ K.resolutionTailMap b c hbc =
      K.resolutionTailMap a c (hab.trans hbc) := by
  apply (cancel_epi (K.resolutionTailProjection a)).1
  rw [← Category.assoc, resolutionTailProjection_map,
    resolutionTailProjection_map, resolutionTailProjection_map]

/-- Each actual tail has a total whenever the original bicomplex has its
chosen total. No ambient infinite-coproduct assumption is added. -/
theorem hasTotal_resolutionTail (K : HomologicalComplex₂ C (ComplexShape.down ℤ)
    (ComplexShape.down ℤ)) [K.HasTotal (ComplexShape.down ℤ)] (a : ℤ) :
    (K.resolutionTail a).HasTotal (ComplexShape.down ℤ) := by
  intro n
  let F := K.toGradedObject.mapObjFun
    (ComplexShape.π (ComplexShape.down ℤ) (ComplexShape.down ℤ) (ComplexShape.down ℤ)) n
  let G := (K.resolutionTail a).toGradedObject.mapObjFun
    (ComplexShape.π (ComplexShape.down ℤ) (ComplexShape.down ℤ) (ComplexShape.down ℤ)) n
  letI : HasCoproduct F := inferInstance
  exact hasCoproduct_of_pointwiseRetract F G
    (fun x => (K.X x.1.1).ιStupidTruncf (HomologicalComplex.resolutionTailEmbedding a) x.1.2)
    (fun x => (K.X x.1.1).πStupidTruncf (HomologicalComplex.resolutionTailEmbedding a) x.1.2)
    (fun x => HomologicalComplex.stupidTruncSection_retraction _ _ _)

/-- A morphism whose components are epimorphisms remains an epimorphism
under its actual existing totalization. -/
theorem epi_totalMap_of_epi_components
    {I₁ I₂ I₁₂ : Type*} {c₁ : ComplexShape I₁} {c₂ : ComplexShape I₂}
    {c₁₂ : ComplexShape I₁₂} [TotalComplexShape c₁ c₂ c₁₂] [DecidableEq I₁₂]
    {K L : HomologicalComplex₂ C c₁ c₂} [K.HasTotal c₁₂] [L.HasTotal c₁₂]
    (φ : K ⟶ L) (hφ : ∀ i j, Epi ((φ.f i).f j)) : Epi (total.map φ c₁₂) := by
  apply HomologicalComplex.epi_of_epi_f
  intro n
  apply Preadditive.epi_of_cancel_zero
  intro T f hf
  apply total.hom_ext c₁₂
  intro i j hij
  letI := hφ i j
  simp only [comp_zero]
  apply (cancel_epi ((φ.f i).f j)).1
  rw [comp_zero]
  calc
    (φ.f i).f j ≫ (L.ιTotal c₁₂ i j n hij ≫ f) =
        (K.ιTotal c₁₂ i j n hij ≫ (total.map φ c₁₂).f n) ≫ f := by
          rw [ιTotal_map]
          exact (Category.assoc _ _ _).symm
    _ = K.ιTotal c₁₂ i j n hij ≫ ((total.map φ c₁₂).f n ≫ f) := Category.assoc _ _ _
    _ = 0 := by rw [hf, comp_zero]

/-- The total quotient to a resolution tail is an epimorphism. -/
theorem epi_totalResolutionTailProjection
    (K : HomologicalComplex₂ C (ComplexShape.down ℤ) (ComplexShape.down ℤ))
    [K.HasTotal (ComplexShape.down ℤ)] (a : ℤ) :
    letI := K.hasTotal_resolutionTail a
    Epi (total.map (K.resolutionTailProjection a) (ComplexShape.down ℤ)) := by
  letI := K.hasTotal_resolutionTail a
  apply epi_totalMap_of_epi_components
  intro q p
  change Epi (((K.X q).πStupidTrunc (HomologicalComplex.resolutionTailEmbedding a)).f p)
  infer_instance

variable {D : Type u} [Category.{v} D] [Abelian D]

/-- The original chosen opposite-category total, expressed as a cochain
complex in the original category. -/
def dualResolutionTotal
    (K : HomologicalComplex₂ Dᵒᵖ (ComplexShape.down ℤ) (ComplexShape.down ℤ))
    [K.HasTotal (ComplexShape.down ℤ)] : CochainComplex D ℤ :=
  (K.total (ComplexShape.down ℤ)).unop

/-- The actual product-total tail, computed using the truncation of that
same bicomplex and the derived total-existence proof. -/
def dualResolutionTail
    (K : HomologicalComplex₂ Dᵒᵖ (ComplexShape.down ℤ) (ComplexShape.down ℤ))
    [K.HasTotal (ComplexShape.down ℤ)] (a : ℤ) : CochainComplex D ℤ := by
  letI := K.hasTotal_resolutionTail a
  exact ((K.resolutionTail a).total (ComplexShape.down ℤ)).unop

/-- The actual map of the product-total tail into the original chosen total. -/
def dualResolutionTailInclusion
    (K : HomologicalComplex₂ Dᵒᵖ (ComplexShape.down ℤ) (ComplexShape.down ℤ))
    [K.HasTotal (ComplexShape.down ℤ)] (a : ℤ) :
    K.dualResolutionTail a ⟶ K.dualResolutionTotal := by
  letI := K.hasTotal_resolutionTail a
  exact (HomologicalComplex.unopFunctor D (ComplexShape.down ℤ)).map
    (total.map (K.resolutionTailProjection a) (ComplexShape.down ℤ)).op

/-- The product-total tail map is monic, by the proved epimorphism of the
same opposite-category total quotient. -/
instance dualResolutionTailInclusion_mono
    (K : HomologicalComplex₂ Dᵒᵖ (ComplexShape.down ℤ) (ComplexShape.down ℤ))
    [K.HasTotal (ComplexShape.down ℤ)] (a : ℤ) : Mono (K.dualResolutionTailInclusion a) := by
  letI := K.hasTotal_resolutionTail a
  letI := K.epi_totalResolutionTailProjection a
  letI : (HomologicalComplex.unopFunctor D (ComplexShape.down ℤ)).IsEquivalence :=
    (HomologicalComplex.unopEquivalence D (ComplexShape.down ℤ)).isEquivalence_functor
  dsimp only [dualResolutionTailInclusion]
  exact inferInstanceAs (Mono
    ((HomologicalComplex.unopFunctor D (ComplexShape.down ℤ)).map
      (total.map (K.resolutionTailProjection a) (ComplexShape.down ℤ)).op))

/-- The actual monic map from a later product-total tail to an earlier one. -/
def dualResolutionTailMap
    (K : HomologicalComplex₂ Dᵒᵖ (ComplexShape.down ℤ) (ComplexShape.down ℤ))
    [K.HasTotal (ComplexShape.down ℤ)] (a b : ℤ) (hab : a ≤ b) :
    K.dualResolutionTail b ⟶ K.dualResolutionTail a := by
  letI := K.hasTotal_resolutionTail a
  letI := K.hasTotal_resolutionTail b
  exact (HomologicalComplex.unopFunctor D (ComplexShape.down ℤ)).map
    (total.map (K.resolutionTailMap a b hab) (ComplexShape.down ℤ)).op

/-- The actual tail cutoff maps commute with inclusion into the original chosen total. -/
@[reassoc]
theorem dualResolutionTailMap_inclusion
    (K : HomologicalComplex₂ Dᵒᵖ (ComplexShape.down ℤ) (ComplexShape.down ℤ))
    [K.HasTotal (ComplexShape.down ℤ)] (a b : ℤ) (hab : a ≤ b) :
    K.dualResolutionTailMap a b hab ≫ K.dualResolutionTailInclusion a =
      K.dualResolutionTailInclusion b := by
  letI := K.hasTotal_resolutionTail a
  letI := K.hasTotal_resolutionTail b
  have h : total.map (K.resolutionTailProjection a) (ComplexShape.down ℤ) ≫
      total.map (K.resolutionTailMap a b hab) (ComplexShape.down ℤ) =
      total.map (K.resolutionTailProjection b) (ComplexShape.down ℤ) := by
    rw [← total.map_comp, resolutionTailProjection_map]
  change (HomologicalComplex.unopFunctor D (ComplexShape.down ℤ)).map
      (total.map (K.resolutionTailMap a b hab) (ComplexShape.down ℤ)).op ≫
    (HomologicalComplex.unopFunctor D (ComplexShape.down ℤ)).map
      (total.map (K.resolutionTailProjection a) (ComplexShape.down ℤ)).op =
    (HomologicalComplex.unopFunctor D (ComplexShape.down ℤ)).map
      (total.map (K.resolutionTailProjection b) (ComplexShape.down ℤ)).op
  rw [← Functor.map_comp, ← CategoryTheory.op_comp, h]

instance dualResolutionTailMap_mono
    (K : HomologicalComplex₂ Dᵒᵖ (ComplexShape.down ℤ) (ComplexShape.down ℤ))
    [K.HasTotal (ComplexShape.down ℤ)] (a b : ℤ) (hab : a ≤ b) :
    Mono (K.dualResolutionTailMap a b hab) :=
  mono_of_mono_fac (K.dualResolutionTailMap_inclusion a b hab)

@[simp]
theorem dualResolutionTailMap_refl
    (K : HomologicalComplex₂ Dᵒᵖ (ComplexShape.down ℤ) (ComplexShape.down ℤ))
    [K.HasTotal (ComplexShape.down ℤ)] (a : ℤ) :
    K.dualResolutionTailMap a a le_rfl = 𝟙 _ := by
  apply (cancel_mono (K.dualResolutionTailInclusion a)).1
  rw [dualResolutionTailMap_inclusion, Category.id_comp]

@[reassoc]
theorem dualResolutionTailMap_comp
    (K : HomologicalComplex₂ Dᵒᵖ (ComplexShape.down ℤ) (ComplexShape.down ℤ))
    [K.HasTotal (ComplexShape.down ℤ)] (a b c : ℤ) (hab : a ≤ b) (hbc : b ≤ c) :
    K.dualResolutionTailMap b c hbc ≫ K.dualResolutionTailMap a b hab =
      K.dualResolutionTailMap a c (hab.trans hbc) := by
  apply (cancel_mono (K.dualResolutionTailInclusion a)).1
  rw [Category.assoc, dualResolutionTailMap_inclusion,
    dualResolutionTailMap_inclusion, dualResolutionTailMap_inclusion]

/-- The increasing integer diagram of the actual product-total tails uses
cutoff `-i` at index `i`. It imposes no boundedness on the complex coordinate. -/
def dualResolutionTailFunctor
    (K : HomologicalComplex₂ Dᵒᵖ (ComplexShape.down ℤ) (ComplexShape.down ℤ))
    [K.HasTotal (ComplexShape.down ℤ)] : ℤ ⥤ CochainComplex D ℤ where
  obj i := K.dualResolutionTail (-i)
  map {i j} f := K.dualResolutionTailMap (-j) (-i) (by have h := leOfHom f; omega)
  map_id i := K.dualResolutionTailMap_refl (-i)
  map_comp {i j k} f g :=
    (K.dualResolutionTailMap_comp (-k) (-j) (-i)
      (by have h := leOfHom g; omega) (by have h := leOfHom f; omega)).symm

/-- Every actual integer-tail diagram map is a monomorphism. -/
instance dualResolutionTailFunctor_map_mono
    (K : HomologicalComplex₂ Dᵒᵖ (ComplexShape.down ℤ) (ComplexShape.down ℤ))
    [K.HasTotal (ComplexShape.down ℤ)] {i j : ℤ} (f : i ⟶ j) :
    Mono (K.dualResolutionTailFunctor.map f) := by
  dsimp only [dualResolutionTailFunctor]
  infer_instance

/-- A product-total tail projects to every original diagonal coordinate
through the actual truncation projection and original total coproduct map. -/
def dualResolutionTailDegreeProjection
    (K : HomologicalComplex₂ Dᵒᵖ (ComplexShape.down ℤ) (ComplexShape.down ℤ))
    [K.HasTotal (ComplexShape.down ℤ)] (p q r n : ℤ) (h : q + r = n) :
    (K.dualResolutionTail p).X n ⟶ Opposite.unop ((K.X q).X r) := by
  letI := K.hasTotal_resolutionTail p
  exact (((K.resolutionTailProjection p).f q).f r ≫
    (K.resolutionTail p).ιTotal (ComplexShape.down ℤ) q r n h).unop

/-- Coordinates below the actual cutoff vanish by the original
stupid-truncation support statement. -/
theorem dualResolutionTailDegreeProjection_eq_zero
    (K : HomologicalComplex₂ Dᵒᵖ (ComplexShape.down ℤ) (ComplexShape.down ℤ))
    [K.HasTotal (ComplexShape.down ℤ)] (p q r n : ℤ) (h : q + r = n) (hr : r < p) :
    K.dualResolutionTailDegreeProjection p q r n h = 0 := by
  letI := K.hasTotal_resolutionTail p
  have hz : IsZero (((K.resolutionTail p).X q).X r) :=
    (K.X q).isZero_stupidTrunc_X (HomologicalComplex.resolutionTailEmbedding p) r (by
      intro m hm
      change p + (m : ℤ) = r at hm
      omega)
  dsimp only [dualResolutionTailDegreeProjection]
  rw [hz.eq_of_tgt (((K.resolutionTailProjection p).f q).f r) 0, zero_comp] <;> rfl

/-- Every actual later-tail inclusion retains the same original
diagonal coordinate projection. -/
@[reassoc]
theorem dualResolutionTailDegreeProjection_naturality
    (K : HomologicalComplex₂ Dᵒᵖ (ComplexShape.down ℤ) (ComplexShape.down ℤ))
    [K.HasTotal (ComplexShape.down ℤ)] (p s q r n : ℤ)
    (hps : p ≤ s) (h : q + r = n) :
    (K.dualResolutionTailMap p s hps).f n ≫
        K.dualResolutionTailDegreeProjection p q r n h =
      K.dualResolutionTailDegreeProjection s q r n h := by
  letI := K.hasTotal_resolutionTail p
  letI := K.hasTotal_resolutionTail s
  change ((total.map (K.resolutionTailMap p s hps) (ComplexShape.down ℤ)).f n).unop ≫
      ((((K.resolutionTailProjection p).f q).f r) ≫
        (K.resolutionTail p).ιTotal (ComplexShape.down ℤ) q r n h).unop =
    ((((K.resolutionTailProjection s).f q).f r) ≫
      (K.resolutionTail s).ιTotal (ComplexShape.down ℤ) q r n h).unop
  rw [← unop_comp]
  congr 1
  rw [Category.assoc, ιTotal_map, ← Category.assoc]
  have hπ := congrArg (fun φ => (φ.f q).f r)
    (K.resolutionTailProjection_map p s hps)
  exact congrArg (fun f => f ≫ (K.resolutionTail s).ιTotal (ComplexShape.down ℤ) q r n h) hπ

/-- The actual diagonal projections jointly determine a morphism into
the original product-total tail; uniqueness is the native total coproduct property. -/
theorem dualResolutionTailDegree_hom_ext
    (K : HomologicalComplex₂ Dᵒᵖ (ComplexShape.down ℤ) (ComplexShape.down ℤ))
    [K.HasTotal (ComplexShape.down ℤ)] (p n : ℤ) {A : D}
    {f g : A ⟶ (K.dualResolutionTail p).X n}
    (hfg : ∀ q r : ℤ, ∀ h : q + r = n,
      f ≫ K.dualResolutionTailDegreeProjection p q r n h =
        g ≫ K.dualResolutionTailDegreeProjection p q r n h) : f = g := by
  letI := K.hasTotal_resolutionTail p
  have hop : f.op = g.op := by
    apply total.hom_ext (ComplexShape.down ℤ)
    intro q r h
    letI : Epi (((K.resolutionTailProjection p).f q).f r) := by
      change Epi (((K.X q).πStupidTrunc (HomologicalComplex.resolutionTailEmbedding p)).f r)
      infer_instance
    apply (cancel_epi (((K.resolutionTailProjection p).f q).f r)).1
    have hop := congrArg Quiver.Hom.op (hfg q r h)
    change
      (((K.resolutionTailProjection p).f q).f r ≫
        (K.resolutionTail p).ιTotal (ComplexShape.down ℤ) q r n h) ≫ f.op =
      (((K.resolutionTailProjection p).f q).f r ≫
        (K.resolutionTail p).ιTotal (ComplexShape.down ℤ) q r n h) ≫ g.op at hop
    exact (Category.assoc (((K.resolutionTailProjection p).f q).f r)
      ((K.resolutionTail p).ιTotal (ComplexShape.down ℤ) q r n h) f.op).symm.trans
        (hop.trans (Category.assoc (((K.resolutionTailProjection p).f q).f r)
          ((K.resolutionTail p).ιTotal (ComplexShape.down ℤ) q r n h) g.op))
  exact congrArg Quiver.Hom.unop hop

/-- The countable diagonal row family of the actual tail in degree `n`. -/
def dualResolutionTailDegreeRowFamily
    (K : HomologicalComplex₂ Dᵒᵖ (ComplexShape.down ℤ) (ComplexShape.down ℤ))
    (p n : ℤ) (m : ℕ) : D :=
  Opposite.unop ((K.X (n - (p + (m : ℤ)))).X (p + (m : ℤ)))

/-- The actual chosen product-total tail with its original diagonal
coordinate maps is a fan over its countable row family. -/
def dualResolutionTailDegreeFan
    (K : HomologicalComplex₂ Dᵒᵖ (ComplexShape.down ℤ) (ComplexShape.down ℤ))
    [K.HasTotal (ComplexShape.down ℤ)] (p n : ℤ) :
    Fan (K.dualResolutionTailDegreeRowFamily p n) :=
  Fan.mk ((K.dualResolutionTail p).X n)
    (fun m => K.dualResolutionTailDegreeProjection
      p (n - (p + (m : ℤ))) (p + (m : ℤ)) n (by omega))

/-- The fan of the same chosen product-total tail is a limit by the
original opposite-category total coproduct universal property. No product
model is supplied as an input. -/
def dualResolutionTailDegreeFanIsLimit
    (K : HomologicalComplex₂ Dᵒᵖ (ComplexShape.down ℤ) (ComplexShape.down ℤ))
    [K.HasTotal (ComplexShape.down ℤ)] (p n : ℤ) :
    IsLimit (K.dualResolutionTailDegreeFan p n) := by
  letI := K.hasTotal_resolutionTail p
  let μ (s : Fan (K.dualResolutionTailDegreeRowFamily p n))
      (q r : ℤ) (h : q + r = n) : ((K.resolutionTail p).X q).X r ⟶ Opposite.op s.pt :=
    if hr : p ≤ r then
      let m := (r - p).toNat
      let e := (K.X q).XIsoOfEq (show r = p + (m : ℤ) by dsimp only [m]; omega) ≪≫
        (HomologicalComplex.eval Dᵒᵖ (ComplexShape.down ℤ) (p + (m : ℤ))).mapIso
          (K.XIsoOfEq (show q = n - (p + (m : ℤ)) by dsimp only [m]; omega))
      (K.X q).ιStupidTruncf (HomologicalComplex.resolutionTailEmbedding p) r ≫
        e.hom ≫ (s.π.app (Discrete.mk m)).op
    else 0
  let lift (s : Fan (K.dualResolutionTailDegreeRowFamily p n)) :
      s.pt ⟶ (K.dualResolutionTail p).X n :=
    (((K.resolutionTail p).totalDesc (μ s) :
      ((K.resolutionTail p).total (ComplexShape.down ℤ)).X n ⟶ Opposite.op s.pt)).unop
  have hfac (s : Fan (K.dualResolutionTailDegreeRowFamily p n)) (m : ℕ) :
      lift s ≫ K.dualResolutionTailDegreeProjection
        p (n - (p + (m : ℤ))) (p + (m : ℤ)) n (by omega) =
      s.π.app (Discrete.mk m) := by
    let q := n - (p + (m : ℤ))
    let r := p + (m : ℤ)
    have hr : p ≤ r := by dsimp only [r]; omega
    have hm : (r - p).toNat = m := by dsimp only [r]; omega
    have hπι : ((K.resolutionTailProjection p).f q).f r ≫
        (K.X q).ιStupidTruncf (HomologicalComplex.resolutionTailEmbedding p) r = 𝟙 _ := by
      change (K.X q).πStupidTruncf (HomologicalComplex.resolutionTailEmbedding p)
          ((HomologicalComplex.resolutionTailEmbedding p).f m) ≫
        (K.X q).ιStupidTruncf (HomologicalComplex.resolutionTailEmbedding p)
          ((HomologicalComplex.resolutionTailEmbedding p).f m) = 𝟙 _
      exact HomologicalComplex.resolutionStupidTruncf_projection_section (K.X q) p m
    have hqr : q + r = n := by dsimp only [q, r]; omega
    let ρ : (K.X q).X r ⟶ Opposite.op s.pt := (s.proj m).op

    have hμ : μ s q r hqr =
        (K.X q).ιStupidTruncf (HomologicalComplex.resolutionTailEmbedding p) r ≫ ρ := by
      let ν (i : {j : ℕ // j = m}) :
          ((K.resolutionTail p).X q).X r ⟶ Opposite.op s.pt :=
        (K.X q).ιStupidTruncf (HomologicalComplex.resolutionTailEmbedding p) r ≫
          ((K.X q).XIsoOfEq
              (congrArg (fun j : ℕ => p + (j : ℤ)) i.property).symm ≪≫
            (HomologicalComplex.eval Dᵒᵖ (ComplexShape.down ℤ) (p + (i.val : ℤ))).mapIso
              (K.XIsoOfEq
                (congrArg (fun j : ℕ => n - (p + (j : ℤ))) i.property).symm)).hom ≫
            (s.proj i.val).op
      have hν : ν ⟨(r - p).toNat, hm⟩ = ν ⟨m, rfl⟩ :=
        congrArg ν (Subtype.ext hm)
      dsimp only [μ]
      rw [dite_eq_left hr]
      change ν ⟨(r - p).toNat, hm⟩ =
        (K.X q).ιStupidTruncf (HomologicalComplex.resolutionTailEmbedding p) r ≫ ρ
      refine hν.trans ?_
      change (K.X q).ιStupidTruncf (HomologicalComplex.resolutionTailEmbedding p) r ≫
        ((𝟙 ((K.X q).X r) ≫ 𝟙 ((K.X q).X r)) ≫ ρ) =
          (K.X q).ιStupidTruncf (HomologicalComplex.resolutionTailEmbedding p) r ≫ ρ
      rw [Category.id_comp (𝟙 ((K.X q).X r)),
        Category.id_comp ρ]

    have hdesc :
        (((K.resolutionTailProjection p).f q).f r ≫
          (K.resolutionTail p).ιTotal (ComplexShape.down ℤ) q r n hqr) ≫
          (K.resolutionTail p).totalDesc (μ s) = ρ := by
      rw [Category.assoc, ι_totalDesc, hμ]
      exact (Category.assoc (((K.resolutionTailProjection p).f q).f r)
        ((K.X q).ιStupidTruncf (HomologicalComplex.resolutionTailEmbedding p) r)
        ρ).symm.trans
          ((congrArg (fun f => f ≫ ρ) hπι).trans
            (Category.id_comp ρ))
    change
      ((((K.resolutionTailProjection p).f q).f r ≫
        (K.resolutionTail p).ιTotal (ComplexShape.down ℤ) q r n hqr) ≫
        (K.resolutionTail p).totalDesc (μ s)).unop = _
    exact congrArg Quiver.Hom.unop hdesc
  refine
    { lift := lift
      fac := ?_
      uniq := ?_ }
  · intro s j
    cases j with
    | mk m => exact hfac s m
  · intro s f hf
    apply K.dualResolutionTailDegree_hom_ext p n
    intro q r h
    by_cases hr : p ≤ r
    · obtain ⟨m, rfl⟩ := Int.le.dest hr
      obtain rfl : q = n - (p + (m : ℤ)) := by omega
      exact (hf (Discrete.mk m)).trans (hfac s m).symm
    · have hz := K.dualResolutionTailDegreeProjection_eq_zero p q r n h (by omega)
      rw [hz]
      exact (CategoryTheory.Limits.comp_zero (C := D) (f := f)).trans
        (CategoryTheory.Limits.comp_zero (C := D) (f := lift s)).symm

/-- The actual product-coordinate fan gives a degreewise retraction
onto any later product tail. It is a morphism in the original target
category at the specified degree; no chain-map retraction is asserted. -/
def dualResolutionTailDegreeRetraction
    (K : HomologicalComplex₂ Dᵒᵖ (ComplexShape.down ℤ) (ComplexShape.down ℤ))
    [K.HasTotal (ComplexShape.down ℤ)] (p s n : ℤ) :
    (K.dualResolutionTail p).X n ⟶ (K.dualResolutionTail s).X n :=
  (K.dualResolutionTailDegreeFanIsLimit s n).lift
    (Fan.mk ((K.dualResolutionTail p).X n)
      (fun m => K.dualResolutionTailDegreeProjection
        p (n - (s + (m : ℤ))) (s + (m : ℤ)) n (by omega)))

/-- The degreewise retraction retains every actual later-tail coordinate. -/
@[reassoc]
theorem dualResolutionTailDegreeRetraction_projection
    (K : HomologicalComplex₂ Dᵒᵖ (ComplexShape.down ℤ) (ComplexShape.down ℤ))
    [K.HasTotal (ComplexShape.down ℤ)] (p s n : ℤ) (m : ℕ) :
    K.dualResolutionTailDegreeRetraction p s n ≫
        K.dualResolutionTailDegreeProjection
          s (n - (s + (m : ℤ))) (s + (m : ℤ)) n (by omega) =
      K.dualResolutionTailDegreeProjection
        p (n - (s + (m : ℤ))) (s + (m : ℤ)) n (by omega) :=
  (K.dualResolutionTailDegreeFanIsLimit s n).fac _ (Discrete.mk m)

/-- The original later-tail inclusion followed by its actual
degreewise coordinate retraction is the identity. -/
@[reassoc]
theorem dualResolutionTailDegreeRetraction_inclusion
    (K : HomologicalComplex₂ Dᵒᵖ (ComplexShape.down ℤ) (ComplexShape.down ℤ))
    [K.HasTotal (ComplexShape.down ℤ)] (p s n : ℤ) (hps : p ≤ s) :
    (K.dualResolutionTailMap p s hps).f n ≫ K.dualResolutionTailDegreeRetraction p s n =
      𝟙 ((K.dualResolutionTail s).X n) := by
  apply K.dualResolutionTailDegree_hom_ext s n
  intro q r h
  by_cases hr : s ≤ r
  · obtain ⟨m, rfl⟩ := Int.le.dest hr
    obtain rfl : q = n - (s + (m : ℤ)) := by omega
    rw [Category.assoc, dualResolutionTailDegreeRetraction_projection,
      dualResolutionTailDegreeProjection_naturality, Category.id_comp]
  · rw [dualResolutionTailDegreeProjection_eq_zero _ _ _ _ _ _ (by omega),
      comp_zero, comp_zero]

end HomologicalComplex₂
