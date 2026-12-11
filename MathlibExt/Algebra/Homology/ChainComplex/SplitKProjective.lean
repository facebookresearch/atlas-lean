/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.HomologicalComplex.SplitKProjective
public import Mathlib.Algebra.Homology.CochainComplexOpposite
public import Mathlib.Algebra.Homology.Embedding.RestrictionHomology
public meta import Mathlib.Tactic.Abel

/-!
# Native K-projectivity of integer chain complexes

The native chain-to-cochain equivalence reads the chain term in degree `-n`
at cochain degree `n`, retaining its actual differential. A splitting pulls
back along this native shape embedding. The native restriction-homology
isomorphism compares the original adjacent degrees and transports homology
projectivity.

Thus a split integer chain complex with projective homology has a genuinely
K-projective native cochain model, without truncating the original degrees.
No additional chain-complex K-projectivity class is introduced.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe u v uI uJ

namespace ChainComplex

variable {C : Type u} [Category.{v} C] [Abelian C]

private def restrictedSplitting {I : Type uI} {J : Type uJ}
    {c : ComplexShape I} {c' : ComplexShape J} {K : HomologicalComplex C c'}
    (s : HomologicalComplex.Splitting K) (e : c.Embedding c') [e.IsRelIff] :
    HomologicalComplex.Splitting (K.restriction e) where
  hom i j := s.hom (e.f i) (e.f j)
  zero i j hij := s.zero _ _ (by simpa only [← e.rel_iff] using hij)
  d_h_d i j := s.d_h_d _ _

/-- The original chain homology in degree `-n` is the homology of the
actual native cochain model in degree `n`. -/
def cochainReindexHomologyIso (K : ChainComplex C ℤ) (n : ℤ) :
    (((ChainComplex.cochainComplexEquivalence C).functor.obj K).homology n) ≅
      K.homology (-n) := by
  change (K.restriction ComplexShape.embeddingUpIntDownInt).homology n ≅ K.homology (-n)
  exact K.restrictionHomologyIso ComplexShape.embeddingUpIntDownInt
    (n - 1) n (n + 1) (by simp) (by simp)
    (i' := -n + 1) (j' := -n) (k' := -n - 1)
    (by change -(n - 1) = -n + 1; abel)
    rfl (by change -(n + 1) = -n - 1; abel) (by simp) (by simp)

/-- Actual split projective homology of a chain complex yields native
K-projectivity after the native integer chain-to-cochain equivalence. -/
theorem isKProjective_cochainModel_of_splitHomology (K : ChainComplex C ℤ)
    (s : HomologicalComplex.Splitting K) [∀ i : ℤ, Projective (K.homology i)] :
    ((ChainComplex.cochainComplexEquivalence C).functor.obj K).IsKProjective := by
  letI : ∀ n : ℤ,
      Projective (((ChainComplex.cochainComplexEquivalence C).functor.obj K).homology n) :=
    fun n => Projective.of_iso (cochainReindexHomologyIso K n).symm inferInstance
  exact CochainComplex.isKProjective_of_splitHomology _
    (restrictedSplitting s ComplexShape.embeddingUpIntDownInt)

/-- Projective terms suffice for the native cochain model after an actual
chain splitting is supplied; no original-degree bound is required. -/
theorem isKProjective_cochainModel_of_splitProjectiveTerms (K : ChainComplex C ℤ)
    (s : HomologicalComplex.Splitting K) [∀ i : ℤ, Projective (K.X i)] :
    ((ChainComplex.cochainComplexEquivalence C).functor.obj K).IsKProjective := by
  letI : ∀ i : ℤ, Projective (K.homology i) :=
    fun i => s.projective_homology_of_projective_term i
  exact isKProjective_cochainModel_of_splitHomology K s

end ChainComplex
