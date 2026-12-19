/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.Manifold.Lorentzian.Penrose
public import MathlibExtTest.Geometry.Manifold.Lorentzian.PenroseStatement
public import MathlibExtTest.Geometry.Manifold.Lorentzian.MinkowskiSphere

/-!
# Verification of `PenroseSingularityClaim` and Minkowski sanity checks

This test module verifies that `Lorentzian.Spacetime.penrose_singularity_theorem` proves the
exact statement `PenroseSingularityClaim` declared in
`MathlibExtTest.Geometry.Manifold.Lorentzian.PenroseStatement`, and checks key new definitions
(`wickInner`, `WhiteheadNbhd`, `normalizedNullNormal`) on four-dimensional Minkowski space.
-/

@[expose] public section

open scoped Manifold

namespace MathlibExtTest.Geometry.Manifold.Lorentzian.PenroseSingularity

open MathlibExtTest.Geometry.Manifold.Lorentzian.PenroseStatement
open MathlibExtTest.Geometry.Manifold.Lorentzian.Minkowski
open MathlibExtTest.Geometry.Manifold.Lorentzian.MinkowskiSphere

/-- Proof of the frozen `PenroseSingularityClaim` statement. -/
theorem penrose_singularity_claim : PenroseSingularityClaim := by
  intro M _ _ _ _ _ _ S hric C hC hCnc N _ _ _ _ _ _ ι hι
  exact S.penrose_singularity_theorem (by simp) hric hC hCnc (𝓡 2) ι hι

/-- The Wick-rotated metric on Minkowski space is strictly positive on `e₀`. -/
theorem wickInner_minkowski_pos : 0 < minkowski.wickInner 0 e₀ e₀ :=
  minkowski.wickInner_pos 0 e₀ (by
    intro h0
    have h : minkowski.g 0 e₀ e₀ < 0 := minkowski.timeOrientation_timelike 0
    rw [h0, map_zero] at h
    exact lt_irrefl 0 h)

/-- Minkowski space admits a Whitehead normal convex neighborhood at the origin. -/
theorem exists_whiteheadNbhd_minkowski : Nonempty (minkowski.WhiteheadNbhd 0) :=
  Lorentzian.Spacetime.WhiteheadNbhd.exists_whiteheadNbhd minkowski 0

/-- The normalized future null normal bundle of the Minkowski unit sphere is compact. -/
theorem isCompact_normalizedNullNormal_minkowski_sphere :
    IsCompact (minkowski.normalizedNullNormal (𝓡 2) MinkowskiSphere.ι) := by
  refine minkowski.isCompact_normalizedNullNormal (𝓡 2) (by simp)
    isSpacelikeImmersion_sphere.1 fun y₁ y₂ h ↦ Subtype.ext ?_
  have h1 := congrArg (fun x : F ↦ (splitTimeSpace x).2) h
  simpa [MinkowskiSphere.ι, MinkowskiSphere.j] using h1

end MathlibExtTest.Geometry.Manifold.Lorentzian.PenroseSingularity
