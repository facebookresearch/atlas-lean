/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import Mathlib.Algebra.Homology.Embedding.StupidTrunc
public import Mathlib.Algebra.Homology.Embedding.AreComplementary
public import Mathlib.Algebra.Homology.Embedding.CochainComplex
public import Mathlib.Algebra.Homology.Opposite
public import Mathlib.CategoryTheory.Abelian.Opposite
public import Mathlib.CategoryTheory.Preadditive.Injective.Basic
public import Mathlib.CategoryTheory.Preadditive.Projective.Basic
public import Lean.Elab.Tactic.Omega

/-!
# Complementary stupid cuts of integer cochain complexes

The lower cut retains degrees at least `a`, and the upper quotient retains degrees below `a`.
Restriction and extension in the opposite chain convention give their natural inclusion and
projection maps.

The cuts have the corresponding strict term bounds. A lower cut of a termwise injective
complex has injective terms, and additive functors preserve the upper bound of the upper
quotient.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe u v uD vD

namespace ComplexShape

/-- The chain embeddings defining complementary cuts of integer cochain complexes. -/
def integerOppositeRowCuts_areComplementary (a : ℤ) :
    Embedding.AreComplementary (embeddingUpIntLE (a - 1)).op (embeddingUpIntGE a).op :=
  let h := embeddingUpInt_areComplementary (a - 1) a (by omega)
  { disjoint := h.disjoint
    union := h.union }

end ComplexShape

namespace CochainComplex

variable {C : Type u} [Category.{v} C] [Abelian C]
  (A : CochainComplex C ℤ)

/-- The lower cut retains the terms in degrees at least `a` and the differentials between
them. -/
def stupidLowerRowCut (a : ℤ) : CochainComplex C ℤ :=
  (A.op.stupidTrunc (ComplexShape.embeddingUpIntGE a).op).unop

/-- The upper quotient retains the terms in degrees below `a`. -/
def stupidUpperRowCut (a : ℤ) : CochainComplex C ℤ :=
  (A.op.stupidTrunc (ComplexShape.embeddingUpIntLE (a - 1)).op).unop

/-- The lower-cut inclusion, obtained from the opposite-chain projection. -/
def stupidLowerRowInclusion (a : ℤ) : A.stupidLowerRowCut a ⟶ A :=
  (HomologicalComplex.unopFunctor C (.down ℤ)).map
    (A.op.πStupidTrunc (ComplexShape.embeddingUpIntGE a).op).op

/-- The upper-quotient projection, obtained from the opposite-chain inclusion. -/
def stupidUpperRowProjection (a : ℤ) : A ⟶ A.stupidUpperRowCut a :=
  (HomologicalComplex.unopFunctor C (.down ℤ)).map
    (A.op.ιStupidTrunc (ComplexShape.embeddingUpIntLE (a - 1)).op).op

theorem stupidLowerRowCut_isStrictlyGE (a : ℤ) : (A.stupidLowerRowCut a).IsStrictlyGE a := by
  apply ((A.stupidLowerRowCut a).isStrictlyGE_iff a).mpr
  intro q hq
  exact (A.op.isZero_stupidTrunc_X (ComplexShape.embeddingUpIntGE a).op q
    ((ComplexShape.notMem_range_embeddingUpIntGE_iff a q).mpr hq)).unop

theorem stupidUpperRowCut_isStrictlyLE (a : ℤ) :
    (A.stupidUpperRowCut a).IsStrictlyLE (a - 1) := by
  apply ((A.stupidUpperRowCut a).isStrictlyLE_iff (a - 1)).mpr
  intro q hq
  exact (A.op.isZero_stupidTrunc_X (ComplexShape.embeddingUpIntLE (a - 1)).op q
    ((ComplexShape.notMem_range_embeddingUpIntLE_iff (a - 1) q).mpr hq)).unop

/-- The lower cut of a termwise injective complex has injective terms. -/
theorem stupidLowerRowCut_injective_terms (a : ℤ) [∀ q : ℤ, Injective (A.X q)] (q : ℤ) :
    Injective ((A.stupidLowerRowCut a).X q) := by
  apply CategoryTheory.Injective.injective_iff_projective_op.mpr
  change Projective ((A.op.stupidTrunc (ComplexShape.embeddingUpIntGE a).op).X q)
  by_cases hq : ∃ i, (ComplexShape.embeddingUpIntGE a).op.f i = q
  · obtain ⟨i, hi⟩ := hq
    exact Projective.of_iso
      (A.op.stupidTruncXIso (ComplexShape.embeddingUpIntGE a).op hi).symm
      (CategoryTheory.Injective.injective_iff_projective_op.mp inferInstance)
  · exact (A.op.isZero_stupidTrunc_X (ComplexShape.embeddingUpIntGE a).op q
      (by simpa using hq)).projective

variable {D : Type uD} [Category.{vD} D] [Abelian D]
  (F : C ⥤ D) [F.Additive]

/-- An additive coefficient functor preserves the strict upper term bound of the upper
quotient. -/
theorem mappedStupidUpperRowCut_isStrictlyLE (a : ℤ) :
    ((F.mapHomologicalComplex (.up ℤ)).obj (A.stupidUpperRowCut a)).IsStrictlyLE (a - 1) := by
  apply (((F.mapHomologicalComplex (.up ℤ)).obj
    (A.stupidUpperRowCut a)).isStrictlyLE_iff (a - 1)).mpr
  letI := A.stupidUpperRowCut_isStrictlyLE a
  intro q hq
  exact F.map_isZero ((A.stupidUpperRowCut a).isZero_of_isStrictlyLE (a - 1) q hq)

end CochainComplex
