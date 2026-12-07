/-
Copyright (c) 2026 Toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Toskua
-/

module

public import MathlibExt.Algebra.Homology.CartanEilenberg.IntRowComparisonExactness

/-!
# Constructed strict comparison maps of integer CE resolutions

The original column and cycle projective resolutions provide exactness of
the vertical row sequences on terms and horizontal cycles. Every source
resolution row is split and projective on terms and homology. The strict
CE lifting step therefore builds successive horizontal chain maps, with
their exact vertical compatibility equations.

The native chain-map constructor assembles these rows in the nonnegative
resolution coordinate. The original negative rows are zero, so the native
extension projections recover a strict map on the full original integer
bicomplex. Its degree-zero row retains the original augmentation square.
No comparison map, page isomorphism or model isomorphism is an input.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u v

open CategoryTheory CategoryTheory.Limits HomologicalComplex HomologicalComplex₂

namespace CategoryTheory.CartanEilenbergResolutionInt

variable {C : Type u} [Category.{v} C] [Abelian C]
  {A B : ChainComplex C ℤ}

/-- The first positive resolution-row map is lifted through the original augmentation sequence. -/
def comparisonRowOne (P : CartanEilenbergResolutionInt A)
    (Q : CartanEilenbergResolutionInt B) (f : A ⟶ B) : P.rowsNat.X 1 ⟶ Q.rowsNat.X 1 := by
  haveI (q : ℤ) : Projective ((P.rowsNat.X 1).X q) := P.projective q 1
  haveI (q : ℤ) : Projective ((P.rowsNat.X 1).homology q) := row_homology_projective P 1 q
  refine liftFromSplitProjectiveExact Q.augmentationRowSequence
    Q.augmentationRowSequence_term_exact Q.augmentationRowSequence_cycles_exact
    (P.rowSplittingNat 1) (P.rowsNat.d 1 0 ≫ augmentationRowComparison P Q f) ?_
  rw [Category.assoc, augmentationRowComparison_augmentation,
    ← Category.assoc, P.augmentationRowSequence.zero, Category.zero_comp]

/-- The first actual vertical compatibility equation. -/
@[reassoc]
theorem comparisonRowOne_comm (P : CartanEilenbergResolutionInt A)
    (Q : CartanEilenbergResolutionInt B) (f : A ⟶ B) :
    comparisonRowOne P Q f ≫ Q.rowsNat.d 1 0 =
      P.rowsNat.d 1 0 ≫ augmentationRowComparison P Q f := by
  haveI (q : ℤ) : Projective ((P.rowsNat.X 1).X q) := P.projective q 1
  haveI (q : ℤ) : Projective ((P.rowsNat.X 1).homology q) := row_homology_projective P 1 q
  exact liftFromSplitProjectiveExact_comp Q.augmentationRowSequence
    Q.augmentationRowSequence_term_exact Q.augmentationRowSequence_cycles_exact
    (P.rowSplittingNat 1) _ _

/-- Construct the next strict row map using the actual later exact row sequence. -/
def comparisonRowSuccessor (P : CartanEilenbergResolutionInt A)
    (Q : CartanEilenbergResolutionInt B) (n : ℕ)
    (g : P.rowsNat.X n ⟶ Q.rowsNat.X n)
    (g' : P.rowsNat.X (n + 1) ⟶ Q.rowsNat.X (n + 1))
    (w : g' ≫ Q.rowsNat.d (n + 1) n = P.rowsNat.d (n + 1) n ≫ g) :
    P.rowsNat.X (n + 2) ⟶ Q.rowsNat.X (n + 2) := by
  haveI (q : ℤ) : Projective ((P.rowsNat.X (n + 2)).X q) := P.projective q (n + 2 : ℕ)
  haveI (q : ℤ) : Projective ((P.rowsNat.X (n + 2)).homology q) :=
    row_homology_projective P (n + 2) q
  refine liftFromSplitProjectiveExact (Q.successorRowSequence n)
    (Q.successorRowSequence_term_exact n) (Q.successorRowSequence_cycles_exact n)
    (P.rowSplittingNat (n + 2)) (P.rowsNat.d (n + 2) (n + 1) ≫ g') ?_
  rw [Category.assoc, w, ← Category.assoc, P.rowsNat.d_comp_d, Category.zero_comp]

/-- Every constructed successor map satisfies its strict original vertical square. -/
@[reassoc]
theorem comparisonRowSuccessor_comm (P : CartanEilenbergResolutionInt A)
    (Q : CartanEilenbergResolutionInt B) (n : ℕ)
    (g : P.rowsNat.X n ⟶ Q.rowsNat.X n)
    (g' : P.rowsNat.X (n + 1) ⟶ Q.rowsNat.X (n + 1))
    (w : g' ≫ Q.rowsNat.d (n + 1) n = P.rowsNat.d (n + 1) n ≫ g) :
    comparisonRowSuccessor P Q n g g' w ≫ Q.rowsNat.d (n + 2) (n + 1) =
      P.rowsNat.d (n + 2) (n + 1) ≫ g' := by
  haveI (q : ℤ) : Projective ((P.rowsNat.X (n + 2)).X q) := P.projective q (n + 2 : ℕ)
  haveI (q : ℤ) : Projective ((P.rowsNat.X (n + 2)).homology q) :=
    row_homology_projective P (n + 2) q
  exact liftFromSplitProjectiveExact_comp (Q.successorRowSequence n)
    (Q.successorRowSequence_term_exact n) (Q.successorRowSequence_cycles_exact n)
    (P.rowSplittingNat (n + 2)) _ _

/-- The native map constructor assembles the actual strict CE row comparisons. -/
def rowsComparisonNat (P : CartanEilenbergResolutionInt A)
    (Q : CartanEilenbergResolutionInt B) (f : A ⟶ B) : P.rowsNat ⟶ Q.rowsNat :=
  ChainComplex.mkHom P.rowsNat Q.rowsNat (augmentationRowComparison P Q f)
    (comparisonRowOne P Q f) (comparisonRowOne_comm P Q f)
    (fun n ⟨g, g', w⟩ =>
      ⟨comparisonRowSuccessor P Q n g g' w, comparisonRowSuccessor_comm P Q n g g' w⟩)

/-- Its original resolution-degree-zero row is the actual constructed augmentation-row map. -/
@[simp]
theorem rowsComparisonNat_f_zero (P : CartanEilenbergResolutionInt A)
    (Q : CartanEilenbergResolutionInt B) (f : A ⟶ B) :
    (rowsComparisonNat P Q f).f 0 = augmentationRowComparison P Q f := rfl

/-- All negative original resolution rows are zero, so the native extension projection is invertible. -/
instance rows_strictlySupported (P : CartanEilenbergResolutionInt A) :
    P.bicomplex.flip.IsStrictlySupported ComplexShape.embeddingDownNatToInt where
  isZero r hr := by
    have hneg : r < 0 := by
      by_contra h
      exact hr r.toNat (by change (r.toNat : ℤ) = r; exact Int.toNat_of_nonneg (by omega))
    apply (IsZero.iff_id_eq_zero _).2
    ext q
    exact (P.vanishes q r hneg).eq_of_src _ _

/-- The original integer rows are the native extension of those same nonnegative rows. -/
def rowsExtensionIso (P : CartanEilenbergResolutionInt A) :
    P.bicomplex.flip ≅
      (ComplexShape.embeddingDownNatToInt.extendFunctor (ChainComplex C ℤ)).obj P.rowsNat :=
  asIso (P.bicomplex.flip.πStupidTrunc ComplexShape.embeddingDownNatToInt)

/-- Recover the comparison on the complete original integer resolution grid. -/
def rowsComparisonInt (P : CartanEilenbergResolutionInt A)
    (Q : CartanEilenbergResolutionInt B) (f : A ⟶ B) :
    P.bicomplex.flip ⟶ Q.bicomplex.flip :=
  (rowsExtensionIso P).hom ≫
    (ComplexShape.embeddingDownNatToInt.extendFunctor (ChainComplex C ℤ)).map
      (rowsComparisonNat P Q f) ≫ (rowsExtensionIso Q).inv

/-- Its degree-zero row is unchanged by the native extension projections. -/
@[simp]
theorem rowsComparisonInt_f_zero (P : CartanEilenbergResolutionInt A)
    (Q : CartanEilenbergResolutionInt B) (f : A ⟶ B) :
    (rowsComparisonInt P Q f).f 0 = augmentationRowComparison P Q f := by
  dsimp only [rowsComparisonInt, rowsExtensionIso, asIso_hom, asIso_inv]
  simp only [HomologicalComplex.comp_f, HomologicalComplex.inv_f_apply]
  change (P.bicomplex.flip.πStupidTrunc ComplexShape.embeddingDownNatToInt).f 0 ≫
    (HomologicalComplex.extendMap (rowsComparisonNat P Q f)
      ComplexShape.embeddingDownNatToInt).f 0 ≫
      inv ((Q.bicomplex.flip.πStupidTrunc ComplexShape.embeddingDownNatToInt).f 0) = _
  rw [HomologicalComplex.extendMap_f _ _ (i := 0) rfl,
    HomologicalComplex.πStupidTrunc_f, HomologicalComplex.πStupidTruncf_eq _ _ 0,
    HomologicalComplex.πStupidTrunc_f, HomologicalComplex.πStupidTruncf_eq _ _ 0]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, IsIso.hom_inv_id,
    Category.comp_id, rowsComparisonNat_f_zero]

/-- The strict original bicomplex map, constructed for an arbitrary input chain map. -/
def strictComparisonLift (P : CartanEilenbergResolutionInt A)
    (Q : CartanEilenbergResolutionInt B) (f : A ⟶ B) : P.bicomplex ⟶ Q.bicomplex :=
  (HomologicalComplex₂.flipFunctor C (.down ℤ) (.down ℤ)).map (rowsComparisonInt P Q f)

/-- The constructed bicomplex comparison satisfies the literal original CE augmentation equation. -/
@[reassoc]
theorem strictComparisonLift_augmentation (P : CartanEilenbergResolutionInt A)
    (Q : CartanEilenbergResolutionInt B) (f : A ⟶ B) :
    colZeroMap (strictComparisonLift P Q f) ≫ Q.aug = P.aug ≫ f := by
  change (rowsComparisonInt P Q f).f 0 ≫ Q.aug = P.aug ≫ f
  rw [rowsComparisonInt_f_zero, augmentationRowComparison_augmentation]

end CategoryTheory.CartanEilenbergResolutionInt
