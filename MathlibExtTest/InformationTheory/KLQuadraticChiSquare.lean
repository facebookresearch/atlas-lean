/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.KLQuadraticChiSquare

open InformationTheory Filter MeasureTheory Set
open scoped ENNReal Topology

-- A singular incoming law has no spurious finite quadratic coefficient.
example (R : ℝ → PMF Bool) (hr : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, (R t x).toReal =
    (PMF.pure false x).toReal + t * ((PMF.pure true x).toReal - (PMF.pure false x).toReal)) :
    Tendsto (fun t => klDiv (R t).toMeasure (PMF.pure false).toMeasure / ENNReal.ofReal (t^2))
      (𝓝[>] 0) (𝓝 ⊤) := by
  apply ((kl_mixture_quadratic_limit (PMF.pure true) (PMF.pure false) R hr).2 ?_).2
  intro h; simpa using h true (by simp)
