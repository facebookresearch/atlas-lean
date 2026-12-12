/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.SpherePacking.Comparison
import MathlibExt.Geometry.SpherePacking.E8.Packing

open MathlibExt.Geometry MathlibExt.Geometry.SpherePacking MathlibExt.EuclideanLattice
open scoped FourierTransform RealInnerProductSpace

-- The E8 lattice is unimodular and its nonzero vectors have norm at least `√2`.
example : ZLattice.covolume E8Lattice = 1 :=
  covolume_E8Lattice

example {v : EuclideanSpace ℝ (Fin 8)} (hv : v ∈ E8Lattice) (h0 : v ≠ 0) : √2 ≤ ‖v‖ :=
  sqrt_two_le_norm_of_mem_E8Lattice v hv h0

-- Its packing has density `π⁴/384`, which bounds the optimal density in dimension 8 below.
example : E8Packing.upperDensity = ENNReal.ofReal (Real.pi ^ 4 / 384) :=
  upperDensity_E8Packing

example : ENNReal.ofReal (Real.pi ^ 4 / 384) ≤ euclideanPackingDensity 8 :=
  upperDensity_E8Packing ▸
    EuclideanPacking.upperDensity_le_euclideanPackingDensity E8Packing.toEuclideanPacking

-- Scaling the `E₈` packing by `2` does not change its density.
example : (E8Packing.toEuclideanPacking.scale (two_pos : (0 : ℝ) < 2)).upperDensity =
    ENNReal.ofReal (Real.pi ^ 4 / 384) := by
  rw [EuclideanPacking.upperDensity_scale]
  exact upperDensity_E8Packing

-- The lattice-packing formula: a lattice whose nonzero vectors have norm at least `r` packs balls
-- of radius `r / 2` with density `vol(ball 0 (r / 2)) / covol`.
example {d : ℕ} (hd : 0 < d) (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin d))) [DiscreteTopology Λ]
    [IsZLattice ℝ Λ] {r : ℝ} (hr : 0 < r) (hΛ : ∀ v ∈ Λ, v ≠ 0 → r ≤ ‖v‖) :
    (latticePacking Λ hr hΛ).upperDensity =
      MeasureTheory.volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (r / 2)) /
        ENNReal.ofReal (ZLattice.covolume Λ) :=
  upperDensity_latticePacking Λ hr hΛ hd

-- The Cohn–Elkies reduction in dimension 8: an admissible function whose bound
-- `fullQuotient g · vol(ball 0 (1 / 2))` equals `π⁴/384`, the density of the `E₈` packing,
-- determines the optimal density.
example (g : PackingBounds.FullAdmissible 8)
    (hg : PackingBounds.fullQuotient g *
      MeasureTheory.volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 8)) (1 / 2)) =
        Real.pi ^ 4 / 384) :
    KeplerPackingComparison.Δ 8 = Real.pi ^ 4 / 384 :=
  optimalDensity_eq_of_linearProgrammingBound (by norm_num) g E8Packing.toEuclideanPacking hg
    upperDensity_E8Packing

-- Poisson summation over the standard lattice `ℤ^d`, which is unimodular and self-dual.
example {d : ℕ} (f : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ) (v : EuclideanSpace ℝ (Fin d)) :
    (∑' ℓ : standardLattice d, f (v + ℓ)) =
      ∑' m : standardLattice d,
        𝓕 (fun x ↦ f x) m * Complex.exp (2 * Real.pi * Complex.I * ⟪v, m⟫_[ℝ]) := by
  have h := poissonSummation_lattice (standardLattice d) f v
  rw [show dualLattice (standardLattice d) = standardLattice d from
    dualSubmodule_standardLattice_eq, covolume_standardLattice] at h
  simpa using h

-- The optimal density in dimension 3 is at most the full Cohn–Elkies program there.
example : KeplerPackingComparison.Δ 3 ≤ PackingBounds.fullLinearProgram 3 :=
  optimalDensity_le_fullLinearProgram (by norm_num)
