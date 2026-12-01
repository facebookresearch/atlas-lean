/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Linear invariance of the Mahler volume product
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.RCLike.Real
public import Mathlib.Analysis.InnerProductSpace.NormDet
public import Mathlib.Geometry.Euclidean.Volume.Measure
public import MathlibExt.Analysis.InnerProductSpace.PolarSetAdjoint
public import WantedExt.Geometry.SymmetricMahlerVolumeWanted

@[expose] public section

namespace MathlibExt.Geometry.SymmetricMahlerVolumeWanted

private theorem det_adjoint_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (f : E →ₗ[ℝ] E) :
    LinearMap.det f.adjoint = LinearMap.det f := by
  classical
  let b := stdOrthonormalBasis ℝ E
  calc
    LinearMap.det f.adjoint = (LinearMap.toMatrix b.toBasis b.toBasis f.adjoint).det :=
      (LinearMap.det_toMatrix b.toBasis f.adjoint).symm
    _ = star (LinearMap.toMatrix b.toBasis b.toBasis f).det := by
      rw [LinearMap.toMatrix_adjoint b b f, Matrix.det_conjTranspose]
    _ = LinearMap.det f := by
      rw [LinearMap.det_toMatrix]
      rfl

open MeasureTheory
open scoped ENNReal

private theorem polar_volume_product_image {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (e : E ≃ₗ[ℝ] E) (K : Set E) :
    volume (e '' K) * volume (MetaMathlibExt.polarSet (e '' K)) =
      volume K * volume (MetaMathlibExt.polarSet K) := by
  classical
  let f : E →ₗ[ℝ] E := e
  have hs : Function.Surjective f.adjoint :=
    (LinearMap.equivOfDetNeZero f.adjoint (by
      rw [det_adjoint_eq]
      exact e.isUnit_det'.ne_zero)).surjective
  have hi : f.adjoint '' MetaMathlibExt.polarSet (f '' K) = MetaMathlibExt.polarSet K := by
    rw [MetaMathlibExt.polarSet_image_eq_preimage_adjoint]
    exact Set.image_preimage_eq _ hs
  have hv (g : E →ₗ[ℝ] E) (S : Set E) :
      volume (g '' S) = ENNReal.ofReal |LinearMap.det g| * volume S := by
    simpa only [InnerProductSpace.euclideanHausdorffMeasure_eq_volume,
      LinearMap.normDet_eq_abs_det] using
      g.euclideanHausdorffMeasure_image_eq_normDet_mul_volume S
  have hp := hv f.adjoint (MetaMathlibExt.polarSet (f '' K))
  rw [hi, det_adjoint_eq] at hp
  change volume (f '' K) * volume (MetaMathlibExt.polarSet (f '' K)) =
    volume K * volume (MetaMathlibExt.polarSet K)
  rw [hv f K]
  calc
    _ = volume K * (ENNReal.ofReal |LinearMap.det f| *
        volume (MetaMathlibExt.polarSet (f '' K))) := by ac_rfl
    _ = volume K * volume (MetaMathlibExt.polarSet K) := by rw [← hp]

/-- The factorial-normalized Mahler volume is invariant under invertible real
linear transformations (optimization catalogue 25a, line 23; FMZ 2023, section 1).
The body hypotheses retain the catalogue's scope; the private measure identity
also holds for arbitrary sets. -/
theorem normalized_volume_product_image (n : ℕ) (_hn : 0 < n)
    (K : Set (AmbientSpace n)) (_hconv : Convex ℝ K) (_hcompact : IsCompact K)
    (_hzero : (0 : AmbientSpace n) ∈ interior K) (_hsymm : MetaMathlibExt.IsOriginSymmetric K)
    (e : AmbientSpace n ≃ₗ[ℝ] AmbientSpace n) :
    (Nat.factorial n : ℝ≥0∞) * volume (e '' K) * volume (MetaMathlibExt.polarSet (e '' K)) =
      (Nat.factorial n : ℝ≥0∞) * volume K * volume (MetaMathlibExt.polarSet K) := by
  simpa only [mul_assoc, MetaMathlibExt.polarSet] using
    congrArg (fun v : ℝ≥0∞ => (Nat.factorial n : ℝ≥0∞) * v)
      (polar_volume_product_image e K)

end MathlibExt.Geometry.SymmetricMahlerVolumeWanted
