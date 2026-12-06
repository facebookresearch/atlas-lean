/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicTopology.CosimplicialObject.PairwiseNeighbourFirstOrderRebase

/-!
The face omitting vertex zero sends the edge displacement to the second displacement
minus the first. With scalar `7` and edge coefficient `3`, the target reads `(7, -3, 3)`.
-/

noncomputable section

open CategoryTheory PairwiseNeighbour
open scoped Simplicial

namespace PairwiseNeighbourFirstOrderRebaseTest

private abbrev Edge := ⦋1⦌
private abbrev Triangle := ⦋2⦌
private abbrev dropZero : Edge ⟶ Triangle := SimplexCategory.δ 0
private abbrev skipAgain : Triangle ⟶ ⦋3⦌ := SimplexCategory.δ 0
private abbrev Q := TruncatedCoordinateRing ℤ Unit 1 Edge

private def edgeCoordinate : Q := truncation ℤ Unit 1 Edge (coord ℤ (0 : Fin 1) ())
private def sample : Q := algebraMap ℤ Q 7 + (3 : ℤ) • edgeCoordinate

private def expected : (Fin 2 × Unit) →₀ ℤ :=
  Finsupp.single ((1 : Fin 2), ()) 3 - Finsupp.single ((0 : Fin 2), ()) 3

private theorem linearFace :
    rebaseLinear ℤ Unit dropZero (Finsupp.single ((0 : Fin 1), ()) 3) = expected := by
  rw [rebaseLinear, Finsupp.linearCombination_single]
  change (3 : ℤ) • (Finsupp.single ((1 : Fin 2), ()) 1 - Finsupp.single ((0 : Fin 2), ()) 1) = _
  rw [smul_sub, Finsupp.smul_single, Finsupp.smul_single, smul_eq_mul, mul_one]
  rfl

private def input : TrivSqZeroExt ℤ ((Fin 1 × Unit) →₀ ℤ) :=
  TrivSqZeroExt.inl 7 + TrivSqZeroExt.inr (Finsupp.single ((0 : Fin 1), ()) 3)

private theorem actualInput : firstOrderSquareZeroEquiv ℤ Unit Edge sample = input := by
  have h : firstOrderSquareZeroEquiv ℤ Unit Edge edgeCoordinate =
      TrivSqZeroExt.inr (Finsupp.single ((0 : Fin 1), ()) 1) :=
    firstOrderToSquareZero_coord ℤ Unit Edge 0 ()
  rw [sample, map_add, map_smul, AlgEquiv.commutes, h]
  change TrivSqZeroExt.inl (7 : ℤ) +
    (3 : ℤ) • TrivSqZeroExt.inrHom ℤ _ (Finsupp.single ((0 : Fin 1), ()) 1) = input
  rw [← (TrivSqZeroExt.inrHom ℤ _).map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
  rfl

private theorem nativePath : TrivSqZeroExt.map (rebaseLinear ℤ Unit dropZero) input =
    TrivSqZeroExt.inl 7 + TrivSqZeroExt.inr expected := by
  rw [input, map_add, TrivSqZeroExt.map_inl, TrivSqZeroExt.map_inr, linearFace]

private theorem quotientPath :
    firstOrderSquareZeroEquiv ℤ Unit Triangle (truncatedReindex ℤ 1 dropZero sample) =
      TrivSqZeroExt.inl 7 + TrivSqZeroExt.inr expected := by
  have h : truncatedReindex ℤ 1 dropZero edgeCoordinate =
      truncation ℤ Unit 1 Triangle (coord ℤ (1 : Fin 2) ()) -
        truncation ℤ Unit 1 Triangle (coord ℤ (0 : Fin 2) ()) :=
    truncatedReindex_coord ℤ 1 dropZero 0 ()
  simp only [sample, map_add, map_smul, AlgHom.commutes, AlgEquiv.commutes, h, map_sub]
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

example : firstOrderSquareZeroEquiv ℤ Unit Triangle (truncatedReindex ℤ 1 dropZero sample) =
    TrivSqZeroExt.map (rebaseLinear ℤ Unit dropZero) input :=
  (AlgHom.congr_fun (firstOrderSquareZeroEquiv_comp_reindex ℤ Unit dropZero) sample).trans
    (congrArg (TrivSqZeroExt.map (rebaseLinear ℤ Unit dropZero)) actualInput)

example : (firstOrderSquareZeroEquiv ℤ Unit Triangle
    (truncatedReindex ℤ 1 dropZero sample)).fst = 7 :=
  congrArg TrivSqZeroExt.fst quotientPath

example : (TrivSqZeroExt.map (rebaseLinear ℤ Unit dropZero) input).snd (0, ()) = -3 := by
  rw [nativePath]
  rw [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add]
  simp [expected]

example : (firstOrderSquareZeroEquiv ℤ Unit Triangle
      (truncatedReindex ℤ 1 dropZero sample)).snd (1, ()) = 3 := by
  rw [quotientPath]
  rw [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add]
  simp [expected]

example : (rebaseLinear ℤ Unit (dropZero ≫ skipAgain))
      (Finsupp.single ((0 : Fin 1), ()) 1) =
    rebaseLinear ℤ Unit skipAgain
      (rebaseLinear ℤ Unit dropZero (Finsupp.single ((0 : Fin 1), ()) 1)) :=
  LinearMap.congr_fun (rebaseLinear_comp ℤ Unit dropZero skipAgain) _

end PairwiseNeighbourFirstOrderRebaseTest
