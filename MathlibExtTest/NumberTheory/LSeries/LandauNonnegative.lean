/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.LSeries.LandauNonnegative

open Filter Topology

-- Landau's theorem as a statement about any non-negative coefficients with real abscissa.
example (a : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n) (L : ℝ)
    (hL : LSeries.abscissaOfAbsConv (fun n => (a n : ℂ)) = L) (g : ℂ → ℂ)
    (hg : DifferentiableOn ℂ g (Metric.ball (L : ℂ) 1)) :
    ¬∀ s ∈ Metric.ball (L : ℂ) 1, L < s.re → g s = LSeries (fun n => (a n : ℂ)) s :=
  fun h => MetaMathlibExt.landau_dirichlet_series a ha hL
    ⟨_, Metric.ball_mem_nhds _ one_pos, g, hg, h⟩

-- `logMul^[2] f m = (log m)² f m`.
example (f : ℕ → ℂ) (m : ℕ) :
    (LSeries.logMul^[2] f) m = ((Real.log m : ℝ) : ℂ) ^ 2 * f m :=
  MetaMathlibExt.Landau.iterate_logMul_apply f 2 m
