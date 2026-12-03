/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.MetricSpace.HausdorffDimension

import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Null images of differentiable maps in finite dimension

Let `E` and `F` be finite-dimensional real normed spaces and `μ` an additive Haar measure on `F`.
This file proves that the image `f '' s` of a set `s ⊆ E` under a map `f : E → F` has
`μ`-measure zero in four situations:

* `f` is differentiable on `s` and `finrank ℝ E < finrank ℝ F`
  (`DifferentiableOn.addHaar_image_eq_zero_of_finrank_lt_finrank`);
* `f` is Lipschitz near every point of `s`, relative to `s`, and `finrank ℝ E < finrank ℝ F`
  (`MeasureTheory.addHaar_image_eq_zero_of_locally_lipschitzOn_of_finrank_lt_finrank`);
* `f` is differentiable on `s` and the Hausdorff dimension of `s` is less than `finrank ℝ F`
  (`DifferentiableOn.addHaar_image_eq_zero_of_dimH_lt_finrank`);
* `finrank ℝ E ≤ finrank ℝ F`, and at every `x ∈ s` the map `f` has a derivative `f' x` within
  `s` that is not surjective
  (`MeasureTheory.addHaar_image_eq_zero_of_hasFDerivWithinAt_of_not_surjective`).

Mathlib proves the fourth statement for maps from a space to itself, phrased with determinants
(`MeasureTheory.addHaar_image_eq_zero_of_det_fderivWithin_eq_zero`). For the first statement it
proves only that the complement of the range of a map differentiable everywhere is dense
(`Differentiable.dense_compl_range_of_finrank_lt_finrank`), and for the third that the
complement of the image is dense (`DifferentiableOn.dense_compl_image_of_dimH_lt_finrank`).
The common tool here is that sets of Hausdorff dimension less than `finrank ℝ F` are `μ`-null
(`MeasureTheory.addHaar_eq_zero_of_dimH_lt_finrank`): Mathlib's instance
`MeasureTheory.isAddHaarMeasure_hausdorffMeasure` makes `μH[finrank ℝ F]` an additive Haar
measure, so `μ` is absolutely continuous with respect to it. The locally Lipschitz statement is
the measure-zero input named in the TODO of Mathlib's
`Mathlib/Geometry/Manifold/WhitneyEmbedding.lean`.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Springer, 2013, Chapter 6; the
  higher-dimension statements generalise the Euclidean case of Corollary 6.11.
* Adapted from a Lean formalization by Tsutomu Okano (toskua).
-/

@[expose] public section

open Set MeasureTheory Measure Module
open scoped NNReal

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F] (μ : Measure F) [μ.IsAddHaarMeasure]

omit [FiniteDimensional ℝ E] in
/-- Images of null sets under a continuous linear equivalence are null for any pair of additive
Haar measures. -/
private theorem addHaar_image_continuousLinearEquiv_eq_zero [MeasurableSpace E] [BorelSpace E]
    (ν : Measure E) [ν.IsAddHaarMeasure] (e : E ≃L[ℝ] F) {A : Set E} (hA : ν A = 0) :
    μ (e '' A) = 0 := by
  have hac : μ ≪ ν.map e := absolutelyContinuous_isAddHaarMeasure μ (ν.map e)
  refine hac ?_
  have h := e.toHomeomorph.toMeasurableEquiv.map_apply (μ := ν) (e '' A)
  have h2 : (e.toHomeomorph.toMeasurableEquiv : E → F) = e := rfl
  rw [h2, preimage_image_eq _ e.injective, hA] at h
  exact h

/-- Let `μ` be an additive Haar measure on a finite-dimensional real normed space `F`. A set
`t ⊆ F` whose Hausdorff dimension is less than `finrank ℝ F` has `μ t = 0`. -/
theorem MeasureTheory.addHaar_eq_zero_of_dimH_lt_finrank {t : Set F}
    (ht : dimH t < finrank ℝ F) : μ t = 0 :=
  measure_zero_of_dimH_lt (d := (finrank ℝ F : ℝ≥0))
    (by simpa using absolutelyContinuous_isAddHaarMeasure μ μH[(finrank ℝ F : ℝ)])
    (by simpa using ht)

omit [FiniteDimensional ℝ E] in
/-- **Images of small sets.** Let `μ` be an additive Haar measure on a finite-dimensional real
normed space `F`, and let `f : E → F` be differentiable on a set `s ⊆ E` whose Hausdorff
dimension is less than `finrank ℝ F`. Then `μ (f '' s) = 0`. -/
theorem DifferentiableOn.addHaar_image_eq_zero_of_dimH_lt_finrank {f : E → F} {s : Set E}
    (hf : DifferentiableOn ℝ f s) (hs : dimH s < finrank ℝ F) : μ (f '' s) = 0 :=
  addHaar_eq_zero_of_dimH_lt_finrank μ (hf.dimH_image_le.trans_lt hs)

omit [FiniteDimensional ℝ F] in
/-- **Images in higher dimension.** Let `E` and `F` be finite-dimensional real normed spaces with
`finrank ℝ E < finrank ℝ F`, and `μ` an additive Haar measure on `F`. If `f : E → F` is
differentiable on a set `s ⊆ E`, then `μ (f '' s) = 0`. -/
theorem DifferentiableOn.addHaar_image_eq_zero_of_finrank_lt_finrank {f : E → F} {s : Set E}
    (hf : DifferentiableOn ℝ f s) (hdim : finrank ℝ E < finrank ℝ F) : μ (f '' s) = 0 :=
  haveI : FiniteDimensional ℝ F := Module.finite_of_finrank_pos (Nat.zero_lt_of_lt hdim)
  hf.addHaar_image_eq_zero_of_dimH_lt_finrank μ <|
    (dimH_mono (subset_univ s)).trans_lt <| by
      rw [Real.dimH_univ_eq_finrank]
      exact_mod_cast hdim

/-- **Images of locally Lipschitz maps in higher dimension.** Let `E` and `F` be
finite-dimensional real normed spaces with `finrank ℝ E < finrank ℝ F`, and `μ` an additive Haar
measure on `F`. If `f : E → F` is Lipschitz on some neighbourhood within `s` of every point of a
set `s ⊆ E`, then `μ (f '' s) = 0`. -/
theorem MeasureTheory.addHaar_image_eq_zero_of_locally_lipschitzOn_of_finrank_lt_finrank
    {f : E → F}
    {s : Set E} (hf : ∀ x ∈ s, ∃ C : ℝ≥0, ∃ t ∈ nhdsWithin x s, LipschitzOnWith C f t)
    (hdim : finrank ℝ E < finrank ℝ F) : μ (f '' s) = 0 :=
  addHaar_eq_zero_of_dimH_lt_finrank μ <| (dimH_image_le_of_locally_lipschitzOn hf).trans_lt <|
    (dimH_mono (subset_univ s)).trans_lt <| by
      rw [Real.dimH_univ_eq_finrank]
      exact_mod_cast hdim

/-- **Images of critical sets, equal or higher dimension.** Let `E` and `F` be finite-dimensional
real normed spaces with `finrank ℝ E ≤ finrank ℝ F`, and `μ` an additive Haar measure on `F`. If
`f : E → F` has derivative `f' x` within `s` at every `x ∈ s`, and no `f' x` with `x ∈ s` is
surjective, then `μ (f '' s) = 0`. -/
theorem MeasureTheory.addHaar_image_eq_zero_of_hasFDerivWithinAt_of_not_surjective {f : E → F}
    {s : Set E} {f' : E → E →L[ℝ] F} (hdim : finrank ℝ E ≤ finrank ℝ F)
    (hf' : ∀ x ∈ s, HasFDerivWithinAt f (f' x) s x)
    (hsurj : ∀ x ∈ s, ¬ Function.Surjective (f' x)) : μ (f '' s) = 0 := by
  rcases hdim.lt_or_eq with hlt | heq
  · exact DifferentiableOn.addHaar_image_eq_zero_of_finrank_lt_finrank μ
      (fun x hx ↦ (hf' x hx).differentiableWithinAt) hlt
  borelize E
  let L : F ≃L[ℝ] E := ContinuousLinearEquiv.ofFinrankEq heq.symm
  have hdet : ∀ x ∈ s, (L.toContinuousLinearMap ∘L f' x).det = 0 := by
    intro x hx
    by_contra hne
    have hinj : Function.Injective (L.toContinuousLinearMap ∘L f' x) :=
      LinearMap.ker_eq_bot.mp (by
        by_contra hk
        exact hne (LinearMap.det_eq_zero_iff_ker_ne_bot.mpr hk))
    exact hsurj x hx ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank heq).mp
      (Function.Injective.of_comp hinj))
  have hnull := addHaar_image_eq_zero_of_det_fderivWithin_eq_zero (addHaar : Measure E)
    (fun x hx ↦ L.toContinuousLinearMap.hasFDerivAt.comp_hasFDerivWithinAt x (hf' x hx)) hdet
  have h := addHaar_image_continuousLinearEquiv_eq_zero μ addHaar L.symm hnull
  have himg : L.symm '' ((L.toContinuousLinearMap : F → E) ∘ f '' s) = f '' s := by
    rw [image_comp]
    exact L.symm_image_image _
  rwa [himg] at h
