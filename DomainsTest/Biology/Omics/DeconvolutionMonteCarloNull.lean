/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Omics.DeconvolutionMonteCarloNull

/-! Tests for the Monte Carlo null of a deconvolution: the reconstruction of a fitted profile is
`B *ᵥ p`, and a profile whose own fit fails has no `P` value. -/

open Matrix
open Domains.Biology.Omics.NuSVRDeconvolution
open Domains.Biology.Omics.DeconvolutionMonteCarloNull
open MathlibExt.Probability.Statistics.RefittedCorrelation

/-- A profile fitted with fractions `p` is reconstructed as `B *ᵥ p`. -/
example {G K : ℕ} (B : Matrix (Fin G) (Fin K) ℝ) (C : ℝ) (hG : 0 < G) (hC : 0 < C)
    (m : Fin G → ℝ) (p : Fin K → ℝ) (h : deconvolve B m C hG hC = some p) :
    reconstruction? B C hG hC m = some (B *ᵥ p) := by
  simp [reconstruction?, h]

/-- When the observed marker profile cannot be fitted, there is no `P` value, whatever the
draws. -/
example {G K T I : ℕ} (B : Matrix (Fin G) (Fin K) ℝ) (C : ℝ) (hG : 0 < G) (hC : 0 < C)
    (hI : 0 < I) (M : Fin T → ℝ) (markers : Fin G ↪ Fin T) (draw : Fin I → Fin G → Fin T)
    (h : deconvolve B (M ∘ markers) C hG hC = none) :
    monteCarloPValue? B C hG hC hI M markers draw = none := by
  simp [monteCarloPValue?, refittedUpperTail?, completeUpperTail?, refittedScore?,
    reconstruction?, h]
