/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Author: @toskua -/

module

public import MathlibExt.Algebra.Homology.FirstQuadrantStageZeroRepresentative
public import MathlibExt.Algebra.Homology.FirstQuadrantCollapse
public import MathlibExt.Algebra.Homology.FirstQuadrantDegreeTwo
public import MathlibExtTest.Algebra.Homology.FirstQuadrantConvergenceNaturalityClients

/-!
# Actual zero-column representatives on a nonzero second-page model

Use the integer doubling bicomplex. Negative filtration stages are zero by the canonical
support API, so the zero-column representative and its edge map apply without a support
certificate supplied by the caller. The native representative identity is checked on the
actual model, and the second-page-to-graded vanishing law detects its nonzero bidegree (0,0).
The coefficient maps retain their actual tripling and squaring values.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.ComposableArrows HomologicalComplex₂
open MathlibExtTest.Algebra.Homology.FirstQuadrantFirstPageFocusedClients
open MathlibExtTest.Algebra.Homology.FirstQuadrantFiltrationHomotopyBoundary
open MathlibExtTest.Algebra.Homology.FirstQuadrantConvergenceNaturalityClients

namespace MathlibExtTest.Algebra.Homology.FirstQuadrantZeroEdgeRepresentativeClients

/-- Negative support is earned from the actual complete filtration stages. -/
lemma negativeSupport (n a : ℤ) (ha : a < 0) :
    IsZero (((horizontalCompleteFiltrationSpectralObject K).H n).obj
      (mk₁ (homOfLE (bot_le : (⊥ : EInt) ≤ (a : EInt))))) :=
  horizontalCompleteFiltrationSpectralObject_H_isZero_of_obj_isZero K bot_le
    (horizontalCompleteFiltrationCochainDiagram_obj_isZero_bot K)
    (horizontalCompleteFiltrationCochainDiagram_obj_isZero_of_neg K a ha) n

example : (horizontalCompleteFiltrationSpectralObject K).nativeZeroColumnStageZeroRepresentative
    negativeSupport 0 ≫
      (horizontalCompleteFiltrationSpectralObject K).nativeZeroColumnEdge negativeSupport 0 =
        (horizontalCompleteFiltrationSpectralObject K).stableIntervalStepToAbutment
          (-(0 : ℤ)) ((0 : ℤ) : EInt) :=
  CategoryTheory.Abelian.SpectralObject.nativeZeroColumnEdge_representation
    (horizontalCompleteFiltrationSpectralObject K) negativeSupport 0

example :
    let E := horizontalCompleteFiltrationSpectralObject K
    let F₀ := horizontalCompleteFilteredTotalComplex K ((0 : ℤ) : EInt)
    let V := K.verticalHomologyComplex 0
    let n : ℤ := -(0 : ℤ)
    let m : ℤ := -((0 : ℕ) : ℤ) - (0 : ℤ)
    let hDegree : n = m := by simp [n, m]
    let uCol : F₀.extend ComplexShape.embeddingDownNat ⟶
        horizontalDirectColumnCochain K 0 := horizontalCompleteDirectColumnProjectionMap K 0
    let eExt : (F₀.extend ComplexShape.embeddingDownNat).homology n ≅ F₀.homology 0 :=
      F₀.extendHomologyIso ComplexShape.embeddingDownNat (j := 0) (j' := n)
        (by simp [n, ComplexShape.embeddingDownNat_f])
    let castCol : (horizontalDirectColumnCochain K 0).homology n ⟶
        (horizontalDirectColumnCochain K 0).homology m :=
      eqToHom (congrArg (fun d : ℤ => (horizontalDirectColumnCochain K 0).homology d) hDegree)
    let r₀ : F₀.homology 0 ⟶ (K.X 0).homology 0 :=
      eExt.inv ≫ HomologicalComplex.homologyMap uCol n ≫ castCol ≫
        (horizontalDirectColumnHomologyIso K 0 0).hom
    (horizontalBottomRelativeHomologyStageIso K ((0 : ℤ) : EInt) 0).inv ≫
      E.nativeZeroColumnStageZeroRepresentative negativeSupport 0 ≫
      (horizontalSecondPageVerticalHorizontalHomologyIso K 0 0).hom =
      r₀ ≫ V.pOpcycles 0 ≫ (ChainComplex.isoHomologyι₀ V).inv :=
  horizontalSecondPageZeroColumnStageRepresentative K negativeSupport 0

example : ¬ IsZero (((horizontalFirstQuadrantSpectralSequence K).page 2).X (0, 0)) := by
  intro h
  exact graded_piece_nonzero
    (isZero_horizontalTotalHomologyGradedPiece_of_secondPage K 0 0 h)

example : ((triple.f 1).f 0).hom (1 : ℤ) = (3 : ℤ) := rfl

example : (((triple ≫ triple).f 1).f 0).hom (1 : ℤ) = (9 : ℤ) := rfl

example : IsZero (((horizontalCompleteFiltrationSpectralObject K).H (0 : ℤ)).obj
    (mk₁ (homOfLE (bot_le : (⊥ : EInt) ≤ ((-1 : ℤ) : EInt))))) :=
  negativeSupport 0 (-1) (by decide)

example : IsZero (((horizontalCompleteFiltrationSpectralObject K).H (1 : ℤ)).obj
    (mk₁ (homOfLE (bot_le : (⊥ : EInt) ≤ ((-2 : ℤ) : EInt))))) :=
  negativeSupport 1 (-2) (by decide)

example : IsZero (((horizontalCompleteFiltrationSpectralObject K).H (-1 : ℤ)).obj
    (mk₁ (homOfLE (bot_le : (⊥ : EInt) ≤ ((-3 : ℤ) : EInt))))) :=
  negativeSupport (-1) (-3) (by decide)

example : Nonempty (horizontalFirstQuadrantCanonicalAbutmentTerm K 0 0 ≅
    horizontalTotalHomologyGradedPiece K 0 0) :=
  ⟨horizontalCanonicalAbutmentGradedIso K 0 0⟩

example : ¬ IsZero (horizontalTotalHomologyGradedPiece K 0 0) := graded_piece_nonzero

end MathlibExtTest.Algebra.Homology.FirstQuadrantZeroEdgeRepresentativeClients
