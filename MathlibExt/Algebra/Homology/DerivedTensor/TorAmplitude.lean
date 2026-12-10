/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.DerivedTensor.TorModelCoherence

/-!
# Cohomological bounds from actual projective resolutions

An actual projective resolution controls the cohomological support of the
tensor model for every coefficient module. Positive cohomology vanishes.
If its projective terms vanish beyond a bound b, model cohomology vanishes
below -b as well. The assertions follow from actual tensor-with-single and
extension comparisons, without coefficient flatness or preservation of
homology by the coefficient tensor functor.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

universe u

namespace ModuleCat.DerivedTensor.KFlatReplacement

variable {R : Type u} [CommRing R] [HasDerivedCategory (ModuleCat.{u} R)]
  (P : KFlatReplacement R)

/-- A zero actual projective-cochain term gives zero model tensor homology,
with arbitrary coefficients. -/
theorem isZero_tensorHomology_of_projectiveCochain_X_isZero {M : ModuleCat.{u} R}
    (Q : ProjectiveResolution M) (N : ModuleCat.{u} R) (j : ℤ)
    (hj : IsZero ((projectiveCochain Q).X j)) :
    IsZero (((P.tensorHomology j).obj M).obj N) := by
  letI : IsKFlat (projectiveCochain Q) := P.isKFlat_extend_projective Q.complex
  let e : ((P.tensorHomology j).obj M).obj N ≅
      ((coefficientCochainFunctor N).obj (projectiveCochain Q)).homology j :=
    P.homologyComputationIso (projectiveAugmentation Q) N j ≪≫
      (HomologicalComplex.homologyFunctor (ModuleCat.{u} R) (ComplexShape.up ℤ) j).mapIso
        (tensorSingleIso (projectiveCochain Q) N)
  have hterm : IsZero (((coefficientCochainFunctor N).obj (projectiveCochain Q)).X j) :=
    ((curriedTensor (ModuleCat.{u} R)).flip.obj N).map_isZero hj
  have hexact : ((coefficientCochainFunctor N).obj (projectiveCochain Q)).ExactAt j :=
    ShortComplex.exact_of_isZero_X₂ _ hterm
  exact IsZero.of_iso hexact.isZero_homology e

/-- The actual degree-n projective term controls model degree -n homology. -/
theorem isZero_tensorHomology_of_projectiveResolution_X_isZero {M : ModuleCat.{u} R}
    (Q : ProjectiveResolution M) (N : ModuleCat.{u} R) (n : ℕ)
    (hn : IsZero (Q.complex.X n)) :
    IsZero (((P.tensorHomology (-(n : ℤ))).obj M).obj N) :=
  P.isZero_tensorHomology_of_projectiveCochain_X_isZero Q N (-(n : ℤ))
    (IsZero.of_iso hn (Q.complex.extendXIso ComplexShape.embeddingDownNat rfl))

/-- Every actual module tensor model has zero positive cohomology. -/
theorem isZero_tensorHomology_of_pos (M N : ModuleCat.{u} R) (j : ℤ) (hj : 0 < j) :
    IsZero (((P.tensorHomology j).obj M).obj N) := by
  let Q := projectiveResolution M
  apply P.isZero_tensorHomology_of_projectiveCochain_X_isZero Q N j
  apply HomologicalComplex.isZero_extend_X Q.complex ComplexShape.embeddingDownNat j
  intro n hn
  change -(n : ℤ) = j at hn
  have hnonpos : j ≤ 0 := hn ▸ neg_nonpos.mpr (Int.natCast_nonneg n)
  exact (not_le_of_gt hj) hnonpos

/-- A bound on the actual projective resolution terms gives the lower
cohomological bound on the model, for arbitrary coefficient modules. -/
theorem isZero_tensorHomology_of_lt_neg_projective_bound {M : ModuleCat.{u} R}
    (Q : ProjectiveResolution M) (b : ℤ)
    (hbound : ∀ n : ℕ, b < (n : ℤ) → IsZero (Q.complex.X n))
    (N : ModuleCat.{u} R) (j : ℤ) (hj : j < -b) :
    IsZero (((P.tensorHomology j).obj M).obj N) := by
  apply P.isZero_tensorHomology_of_projectiveCochain_X_isZero Q N j
  by_cases himage : ∃ n, ComplexShape.embeddingDownNat.f n = j
  · obtain ⟨n, hn⟩ := himage
    have hneg : -(n : ℤ) < -b := by
      change -(n : ℤ) = j at hn
      exact hn.symm ▸ hj
    have hbn : b < (n : ℤ) := neg_lt_neg_iff.mp hneg
    exact IsZero.of_iso (hbound n hbn)
      (Q.complex.extendXIso ComplexShape.embeddingDownNat hn)
  · exact HomologicalComplex.isZero_extend_X Q.complex ComplexShape.embeddingDownNat j
      (by simpa only [not_exists] using himage)

/-- The actual projective bound controls both ends of the cohomological support interval. -/
theorem isZero_tensorHomology_outside_projective_interval {M : ModuleCat.{u} R}
    (Q : ProjectiveResolution M) (b : ℤ)
    (hbound : ∀ n : ℕ, b < (n : ℤ) → IsZero (Q.complex.X n))
    (N : ModuleCat.{u} R) (j : ℤ) (hj : j < -b ∨ 0 < j) :
    IsZero (((P.tensorHomology j).obj M).obj N) := by
  rcases hj with hj | hj
  · exact P.isZero_tensorHomology_of_lt_neg_projective_bound Q b hbound N j hj
  · exact P.isZero_tensorHomology_of_pos M N j hj

/-- Tor above a displayed projective-term bound vanishes in the actual tensor model. -/
theorem isZero_tensorHomology_above_projective_bound {M : ModuleCat.{u} R}
    (Q : ProjectiveResolution M) (b : ℤ)
    (hbound : ∀ n : ℕ, b < (n : ℤ) → IsZero (Q.complex.X n))
    (N : ModuleCat.{u} R) (n : ℕ) (hn : b < (n : ℤ)) :
    IsZero (((P.tensorHomology (-(n : ℤ))).obj M).obj N) :=
  P.isZero_tensorHomology_of_projectiveResolution_X_isZero Q N n (hbound n hn)

end ModuleCat.DerivedTensor.KFlatReplacement
