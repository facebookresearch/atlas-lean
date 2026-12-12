/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicGeometry.SmoothProperCurveGenus
import Mathlib.Analysis.Complex.Basic

open CategoryTheory AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries

-- Geometric integrality cannot be weakened to integrality, even for a finite proper scheme:
-- the imaginary unit on Spec ℂ is a global function which is not a real scalar.
example : ¬ HasConstantGlobalSections (Spec.map (CommRingCat.ofHom (algebraMap ℝ ℂ))) := by
  intro h
  let φ := CommRingCat.ofHom (algebraMap ℝ ℂ)
  obtain ⟨r, hr⟩ := h.bijective.2 ((Scheme.ΓSpecIso (.of ℂ)).inv Complex.I)
  have eqv := congrArg (fun z ↦ (Scheme.ΓSpecIso (.of ℂ)).hom z) hr
  change (((Scheme.ΓSpecIso (.of ℝ)).inv ≫ (Spec.map φ).appTop ≫
    (Scheme.ΓSpecIso (.of ℂ)).hom).hom) r = _ at eqv
  rw [Scheme.ΓSpecIso_naturality] at eqv
  have hI : (r : ℂ) = Complex.I := by simpa [φ] using eqv
  have hi := congrArg Complex.im hI
  simp at hi

-- The public genus really computes coherent H¹ and needs neither an algebraic closure
-- assumption nor a rational point (in particular no section argument enters the API).
example {k : Type*} [Field k] (C : Over (Spec (.of k))) [IsProper C.hom]
    [SmoothOfRelativeDimension 1 C.hom] [GeometricallyIrreducible C.hom] :
    MathlibExt.AlgebraicGeometry.JacobianChallengeWanted.AlgebraicGeometry.JacobianChallenge.genus
        C =
      Module.finrank k (cohomology C.hom (structureModule C.left) 1) := rfl
