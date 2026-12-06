/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicTopology.CosimplicialObject.PairwiseNeighbourFirstOrderRebaseSplit

/-!
For the face omitting vertex zero, the selected retraction sends triangle vertices 0 and 1
to edge vertex 0 and triangle vertex 2 to edge vertex 1. The face sends an edge input
with scalar `7` and displacement coefficient `3` to scalar `7` and displacements `−3, 3`.
-/

noncomputable section

open CategoryTheory PairwiseNeighbour
open scoped Simplicial

namespace PairwiseNeighbourFirstOrderRebaseSplitTest

private abbrev Edge := ⦋1⦌
private abbrev Triangle := ⦋2⦌
private abbrev face : Edge ⟶ Triangle := SimplexCategory.δ 0
private abbrev retractFace : Triangle ⟶ Edge := greatestPreimageRetraction face

private theorem face_injective : Function.Injective face.toOrderHom :=
  SimplexCategory.mono_iff_injective.mp inferInstance

private theorem omittedVertex : retractFace.toOrderHom 0 = 0 := by
  rw [greatestPreimageRetraction_apply]
  change ((Finset.univ : Finset (Fin 2)).filter
    (fun i ↦ face.toOrderHom i ≤ (0 : Fin 3))).sup id = 0
  have h₀ : ¬ face.toOrderHom 0 ≤ 0 := by decide
  have h₁ : ¬ face.toOrderHom 1 ≤ 0 := by decide
  rw [Finset.univ_fin2, Finset.filter_insert, ite_eq_right h₀, Finset.filter_singleton,
    ite_eq_right h₁, Finset.sup_empty]
  rfl

private theorem firstImageVertex : retractFace.toOrderHom 1 = 0 := by
  rw [greatestPreimageRetraction_apply]
  change ((Finset.univ : Finset (Fin 2)).filter
    (fun i ↦ face.toOrderHom i ≤ (1 : Fin 3))).sup id = 0
  have h₀ : face.toOrderHom 0 ≤ 1 := by decide
  have h₁ : ¬ face.toOrderHom 1 ≤ 1 := by decide
  simp [Finset.univ_fin2, h₀, h₁]

private theorem lastImageVertex : retractFace.toOrderHom 2 = 1 := by
  rw [greatestPreimageRetraction_apply]
  change ((Finset.univ : Finset (Fin 2)).filter
    (fun i ↦ face.toOrderHom i ≤ (2 : Fin 3))).sup id = 1
  have h₀ : face.toOrderHom 0 ≤ 2 := by decide
  have h₁ : face.toOrderHom 1 ≤ 2 := by decide
  rw [Finset.univ_fin2, Finset.filter_insert, ite_eq_left h₀, Finset.filter_singleton,
    ite_eq_left h₁, Finset.sup_insert, Finset.sup_singleton]
  rfl

example : retractFace = (SimplexCategory.σ 0 : Triangle ⟶ Edge) := by
  apply SimplexCategory.Hom.ext
  apply OrderHom.ext
  funext v
  fin_cases v
  · exact omittedVertex
  · exact firstImageVertex
  · exact lastImageVertex

private abbrev edgeVector := displacementVector ℤ Unit Edge 1 ()
private abbrev firstVector := displacementVector ℤ Unit Triangle 1 ()

private theorem retraction_first : rebaseLinear ℤ Unit retractFace firstVector = 0 := by
  have h := rebaseLinear_greatestPreimageRetraction_single ℤ Unit face face_injective 0 () 1
  change rebaseLinear ℤ Unit retractFace firstVector =
    (1 : ℤ) • displacementVector ℤ Unit Edge (retractFace.toOrderHom 1) () at h
  simpa only [firstImageVertex, displacementVector_zero, smul_zero] using h

example : rebaseLinear ℤ Unit retractFace (Finsupp.single ((1 : Fin 2), ()) 3) =
    (3 : ℤ) • edgeVector := by
  have h := rebaseLinear_greatestPreimageRetraction_single ℤ Unit face face_injective 1 () 3
  change rebaseLinear ℤ Unit retractFace (Finsupp.single ((1 : Fin 2), ()) 3) =
    (3 : ℤ) • displacementVector ℤ Unit Edge (retractFace.toOrderHom 2) () at h
  rwa [lastImageVertex] at h

private abbrev EdgeQuotient := TruncatedCoordinateRing ℤ Unit 1 Edge
private def edgeCoordinate : EdgeQuotient := truncation ℤ Unit 1 Edge (coord ℤ (0 : Fin 1) ())
private def edgeInput : EdgeQuotient := algebraMap ℤ EdgeQuotient 7 + (3 : ℤ) • edgeCoordinate

example : truncatedReindex ℤ 1 retractFace (truncation ℤ Unit 1 Triangle (coord ℤ 0 ())) = 0 := by
  have h := truncatedReindex_greatestPreimageRetraction_coord ℤ Unit face face_injective 0 ()
  change _ = truncation ℤ Unit 1 Edge (vertex ℤ (retractFace.toOrderHom 1) ()) at h
  rwa [firstImageVertex, vertex_zero, map_zero] at h

private def signedCoefficients : (Fin 2 × Unit) →₀ ℤ :=
  Finsupp.single ((1 : Fin 2), ()) 3 - Finsupp.single ((0 : Fin 2), ()) 3

private theorem intermediate :
    firstOrderSquareZeroEquiv ℤ Unit Triangle (truncatedReindex ℤ 1 face edgeInput) =
      TrivSqZeroExt.inl 7 + TrivSqZeroExt.inr signedCoefficients := by
  have h : truncatedReindex ℤ 1 face edgeCoordinate =
      truncation ℤ Unit 1 Triangle (coord ℤ (1 : Fin 2) ()) -
        truncation ℤ Unit 1 Triangle (coord ℤ (0 : Fin 2) ()) :=
    truncatedReindex_coord ℤ 1 face 0 ()
  simp only [edgeInput, map_add, map_smul, AlgHom.commutes, AlgEquiv.commutes, h, map_sub]
  change TrivSqZeroExt.inl (7 : ℤ) + (3 : ℤ) •
    (firstOrderToSquareZero ℤ Unit Triangle
      (truncation ℤ Unit 1 Triangle (coord ℤ (1 : Fin 2) ())) -
      firstOrderToSquareZero ℤ Unit Triangle
        (truncation ℤ Unit 1 Triangle (coord ℤ (0 : Fin 2) ()))) = _
  rw [firstOrderToSquareZero_coord, firstOrderToSquareZero_coord, ← TrivSqZeroExt.inr_sub]
  change TrivSqZeroExt.inl (7 : ℤ) + (3 : ℤ) •
    TrivSqZeroExt.inrHom ℤ _ (Finsupp.single ((1 : Fin 2), ()) 1 -
      Finsupp.single ((0 : Fin 2), ()) 1) = _
  rw [← (TrivSqZeroExt.inrHom ℤ _).map_smul, smul_sub, Finsupp.smul_single,
    Finsupp.smul_single, smul_eq_mul, mul_one]
  rfl

example : (firstOrderSquareZeroEquiv ℤ Unit Triangle
    (truncatedReindex ℤ 1 face edgeInput)).fst = 7 :=
  congrArg TrivSqZeroExt.fst intermediate

example : (firstOrderSquareZeroEquiv ℤ Unit Triangle
    (truncatedReindex ℤ 1 face edgeInput)).snd (0, ()) = -3 := by
  rw [intermediate, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add]
  simp [signedCoefficients]

example : (firstOrderSquareZeroEquiv ℤ Unit Triangle
    (truncatedReindex ℤ 1 face edgeInput)).snd (1, ()) = 3 := by
  rw [intermediate, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add]
  simp [signedCoefficients]

example : truncatedReindex ℤ 1 retractFace (truncatedReindex ℤ 1 face edgeInput) = edgeInput :=
  AlgHom.congr_fun (truncatedReindex_greatestPreimageRetraction_comp ℤ Unit face face_injective)
    edgeInput

example : rebaseLinear ℤ Unit retractFace (rebaseLinear ℤ Unit face ((3 : ℤ) • edgeVector)) =
    (3 : ℤ) • edgeVector :=
  LinearMap.congr_fun (rebaseLinear_greatestPreimageRetraction_comp ℤ Unit face face_injective) _

example : rebaseLinear ℤ Unit face (rebaseLinear ℤ Unit retractFace firstVector) ≠ firstVector := by
  rw [retraction_first, map_zero]
  intro h
  have hc := congrArg (fun x : (Fin 2 × Unit) →₀ ℤ ↦ x (0, ())) h
  change (0 : (Fin 2 × Unit) →₀ ℤ) (0, ()) = Finsupp.single (0, ()) (1 : ℤ) (0, ()) at hc
  simp at hc

end PairwiseNeighbourFirstOrderRebaseSplitTest
