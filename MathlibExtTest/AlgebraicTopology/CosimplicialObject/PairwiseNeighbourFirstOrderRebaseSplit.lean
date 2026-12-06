/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicTopology.CosimplicialObject.PairwiseNeighbourFirstOrderRebaseSplit

/-!
The face `δ 0` omits the base vertex. Its matching degeneracy `σ 0` kills the first
triangle displacement and sends the second to the edge displacement. In this order the
maps compose to the edge identity; in the other order they need not give the identity.
-/

noncomputable section

open CategoryTheory PairwiseNeighbour
open scoped Simplicial

namespace PairwiseNeighbourFirstOrderRebaseSplitTest

private abbrev Edge := ⦋1⦌
private abbrev Triangle := ⦋2⦌
private abbrev face : Edge ⟶ Triangle := SimplexCategory.δ 0
private abbrev degeneracy : Triangle ⟶ Edge := SimplexCategory.σ 0

private theorem face_degeneracy : face ≫ degeneracy = 𝟙 Edge :=
  SimplexCategory.δ_comp_σ_self (i := (0 : Fin 2))

private abbrev edgeVector := displacementVector ℤ Unit Edge 1 ()
private abbrev firstVector := displacementVector ℤ Unit Triangle 1 ()
private abbrev secondVector := displacementVector ℤ Unit Triangle 2 ()

example : rebaseLinear ℤ Unit face edgeVector = secondVector - firstVector :=
  rebaseLinear_displacementVector ℤ Unit face 1 ()

private theorem degeneracy_first : rebaseLinear ℤ Unit degeneracy firstVector = 0 := by
  have h := rebaseLinear_displacementVector ℤ Unit degeneracy (1 : Fin 3) ()
  change rebaseLinear ℤ Unit degeneracy firstVector =
    displacementVector ℤ Unit Edge 0 () - displacementVector ℤ Unit Edge 0 () at h
  exact h.trans (sub_self _)

private theorem degeneracy_second : rebaseLinear ℤ Unit degeneracy secondVector = edgeVector := by
  have h := rebaseLinear_displacementVector ℤ Unit degeneracy (2 : Fin 3) ()
  change rebaseLinear ℤ Unit degeneracy secondVector =
    edgeVector - displacementVector ℤ Unit Edge 0 () at h
  simpa only [displacementVector_zero, sub_zero] using h

private abbrev EdgeExtension := TrivSqZeroExt ℤ ((Fin 1 × Unit) →₀ ℤ)
private abbrev TriangleExtension := TrivSqZeroExt ℤ ((Fin 2 × Unit) →₀ ℤ)

private def edgeInput : EdgeExtension :=
  TrivSqZeroExt.inl 7 + TrivSqZeroExt.inr (3 • edgeVector : (Fin 1 × Unit) →₀ ℤ)

private def triangleInput : TriangleExtension :=
  TrivSqZeroExt.inl 7 + TrivSqZeroExt.inr (5 • firstVector + 3 • secondVector)

example : TrivSqZeroExt.map (rebaseLinear ℤ Unit degeneracy) triangleInput = edgeInput := by
  rw [triangleInput, map_add, TrivSqZeroExt.map_inl, TrivSqZeroExt.map_inr,
    map_add, map_nsmul, map_nsmul, degeneracy_first, degeneracy_second, nsmul_zero, zero_add]
  rfl

example : TrivSqZeroExt.map (rebaseLinear ℤ Unit degeneracy)
    (TrivSqZeroExt.map (rebaseLinear ℤ Unit face) edgeInput) = edgeInput :=
  AlgHom.congr_fun (squareZeroMap_rebaseLinear_split ℤ Unit face_degeneracy) edgeInput

private def edgeQuotientInput : TruncatedCoordinateRing ℤ Unit 1 Edge :=
  (firstOrderSquareZeroEquiv ℤ Unit Edge).symm edgeInput

private theorem quotientRoundTrip : truncatedReindex ℤ 1 degeneracy
    (truncatedReindex ℤ 1 face edgeQuotientInput) = edgeQuotientInput :=
  AlgHom.congr_fun (firstOrderReindex_split ℤ Unit face_degeneracy) edgeQuotientInput

example : (firstOrderSquareZeroEquiv ℤ Unit Edge (truncatedReindex ℤ 1 degeneracy
    (truncatedReindex ℤ 1 face edgeQuotientInput))).fst = 7 := by
  rw [quotientRoundTrip, edgeQuotientInput, AlgEquiv.apply_symm_apply]
  rfl

example : (firstOrderSquareZeroEquiv ℤ Unit Edge (truncatedReindex ℤ 1 degeneracy
    (truncatedReindex ℤ 1 face edgeQuotientInput))).snd (0, ()) = 3 := by
  rw [quotientRoundTrip, edgeQuotientInput, AlgEquiv.apply_symm_apply]
  simp only [edgeInput, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl,
    TrivSqZeroExt.snd_inr, zero_add]
  change (3 • Finsupp.single ((0 : Fin 1), ()) (1 : ℤ)) (0, ()) = 3
  simp [Finsupp.smul_single]

example : rebaseLinear ℤ Unit face (rebaseLinear ℤ Unit degeneracy firstVector) ≠ firstVector := by
  rw [degeneracy_first, map_zero]
  intro h
  have hc := congrArg (fun x : (Fin 2 × Unit) →₀ ℤ ↦ x (0, ())) h
  change (0 : (Fin 2 × Unit) →₀ ℤ) (0, ()) = Finsupp.single (0, ()) (1 : ℤ) (0, ()) at hc
  simp at hc

private theorem face_injective : Function.Injective face.toOrderHom :=
  SimplexCategory.mono_iff_injective.mp inferInstance

private theorem degeneracy_surjective : Function.Surjective degeneracy.toOrderHom :=
  SimplexCategory.epi_iff_surjective.mp inferInstance

example : (rebaseLinear ℤ Unit (rebaseSplitMonoOfInjective face face_injective).retraction).comp
      (rebaseLinear ℤ Unit face) = LinearMap.id :=
  rebaseLinear_split ℤ Unit (rebaseSplitMonoOfInjective face face_injective).id

example : (rebaseLinear ℤ Unit degeneracy).comp
      (rebaseLinear ℤ Unit (rebaseSplitEpiOfSurjective degeneracy degeneracy_surjective).section_) =
    LinearMap.id :=
  rebaseLinear_split ℤ Unit (rebaseSplitEpiOfSurjective degeneracy degeneracy_surjective).id

end PairwiseNeighbourFirstOrderRebaseSplitTest
