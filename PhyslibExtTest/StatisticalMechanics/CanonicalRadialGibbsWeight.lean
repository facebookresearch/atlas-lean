/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.StatisticalMechanics.CanonicalRadialGibbsWeight

/-!

# Tests for the radial Gibbs data

-/

@[expose] public section

open WantedExt.StatisticalMechanics
open scoped NNReal

namespace PhyslibExtTest.StatisticalMechanics.CanonicalRadialGibbsWeight

/-!

## A. Hard cores and finite potentials

-/

/-- With a hard core of radius `r`, two particles closer than `r` give zero weight. -/
example (d : ℕ) (φ : ℝ≥0 → WithTop ℝ) (r : ℝ≥0) (hcore : ∀ s < r, φ s = ⊤) (β : ℝ)
    (hβ : 0 < β) (x : Fin 2 → EuclideanSpace ℝ (Fin d)) (hx : nndist (x 0) (x 1) < r) :
    (canonicalRadialGibbsWeight.1 d).weight φ β 2 x = 0 :=
  canonicalRadialGibbsWeight.2.2.2.2.1 d φ r hcore β hβ 2 x ⟨0, 1, by decide, hx⟩

/-- For a finite potential the weight is positive. -/
example (d : ℕ) (v : ℝ≥0 → ℝ) (β : ℝ) (hβ : 0 < β) (N : ℕ)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) :
    0 < (canonicalRadialGibbsWeight.1 d).weight (fun r => (v r : WithTop ℝ)) β N x := by
  rw [canonicalRadialGibbsWeight.2.2.2.2.2.2.1 d v β hβ N x]
  exact Real.exp_pos _

/-- On the cube of side `L ≥ 0` the particle count is `⌊ρ L ^ d⌋₊`. -/
example (d : ℕ) (ρ L : ℝ) (hL : 0 ≤ L) :
    (canonicalRadialGibbsWeight.1 d).particleCount ρ 0 (WithLp.toLp 2 (fun _ : Fin d => L)) =
      ⌊ρ * L ^ d⌋₊ :=
  canonicalRadialGibbsWeight.2.2.2.2.2.2.2.2.2.1 d ρ L hL

end PhyslibExtTest.StatisticalMechanics.CanonicalRadialGibbsWeight
