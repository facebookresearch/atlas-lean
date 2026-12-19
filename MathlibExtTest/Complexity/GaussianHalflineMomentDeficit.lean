/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.GaussianHalflineMomentDeficit
import Mathlib.Tactic.NormNum

open MathlibExt.Probability Finset
open scoped BigOperators

open Set MeasureTheory ProbabilityTheory

example (t : ℝ) (S : Set ℝ) (hs : MeasurableSet S)
    (mass : (gaussianReal 0 1).real S = (gaussianReal 0 1).real (Ici t))
    (ne : ¬ S =ᵐ[gaussianReal 0 1] Ici t) :
    (∫ x in S, x ∂gaussianReal 0 1) < gaussianPDFReal 0 1 t := by
  have h := gaussian_halfline_moment_deficit t S hs mass
  exact lt_of_le_of_ne h.2.1 (fun eq => ne (h.2.2.mp eq))
