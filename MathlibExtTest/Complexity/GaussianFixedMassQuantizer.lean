/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.GaussianFixedMassQuantizer
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open MathlibExt.Probability Finset
open scoped BigOperators

open MeasureTheory ProbabilityTheory Set

example (t a b : ℝ) (E : Set ℝ) (he : MeasurableSet E) (ab : a≤b) :
    let G := gaussianReal 0 1
    let H := Ioi t
    let p := G.real H
    let m := fun S : Set ℝ => ∫ x in S,x ∂G
    0<p → p<1 → G.real E=p →
      (∫ x in Hᶜ,(x-m Hᶜ/(1-p))^2 ∂G)+(∫ x in H,(x-m H/p)^2 ∂G) ≤
        (∫ x in Eᶜ,(x-a)^2 ∂G)+(∫ x in E,(x-b)^2 ∂G) := by
  intro G H p m hp h1 mass
  exact ((gaussian_fixed_mass_quantizer t hp h1).2 E he mass).2 a b ab |>.2
