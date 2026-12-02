/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Distributions.UniformRegion
public import Mathlib.Probability.Distributions.Exponential

/-!
# Tests for uniform laws under conditioning and on the region under a density

A uniform variable on `[0, 2]` conditioned to lie in `[0, 1]`, and the region under the
exponential density, as in the CDIS course's justification of the rejection method
(Probabilités V, "Méthode de rejet").
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set

namespace MathlibExtTest.Probability.Distributions.UniformRegion

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Use: a variable uniform on `[0, 2]`, conditioned to lie in `[0, 1]`, is uniform on `[0, 1]`. -/
example {U : Ω → ℝ} (hU : pdf.IsUniform U (Icc 0 2) P volume) :
    pdf.IsUniform U (Icc 0 1) (P[|U ⁻¹' Icc 0 1]) volume :=
  hU.cond_preimage measurableSet_Icc measurableSet_Icc (Icc_subset_Icc_right one_le_two)
    (by simp)

/-- Use: if `X` is exponential with rate `r` and `U` is uniform on `(0, 1)` and independent of
`X`, then `(X, U r e^{-r X})` is uniform on the region under the exponential density. -/
example [IsProbabilityMeasure P] {r : ℝ} {X U : Ω → ℝ} (hX : HasLaw X (expMeasure r) P)
    (hU : HasLaw U (volume.restrict (Ioo (0 : ℝ) 1)) P) (hXU : IndepFun X U P) :
    pdf.IsUniform (fun ω ↦ (X ω, U ω * exponentialPDFReal r (X ω)))
      (regionBetween 0 (exponentialPDFReal r) univ) P volume :=
  pdf.isUniform_regionBetween (measurable_exponentialPDFReal r) hX hU hXU

end MathlibExtTest.Probability.Distributions.UniformRegion
