/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.ComputerScience.DiscreteGaussian
import Mathlib.LinearAlgebra.Basis.Basic

/-!
# Tests for the discrete Gaussian on a lattice

The integer lattice in `ℝ` with unit width and center at the origin has positive finite mass
and a discrete Gaussian probability mass function summing to one; the width-two Gaussian
centered at `1 / 2` takes positive values everywhere.
-/

@[expose] public section

namespace MathlibExtTest.ComputerScience.DiscreteGaussian

set_option autoImplicit false

open Cslib.Crypto.DiscreteGaussian

/-- The integer lattice in `ℝ`, as the `ℤ`-span of the standard basis. -/
private noncomputable abbrev L : Submodule ℤ ℝ :=
  Submodule.span ℤ (Set.range (Module.Basis.singleton Unit ℝ))

private theorem mass_pos : 0 < gaussianMass 1 0 (L : Set ℝ) :=
  (discreteGaussian_exists L 1 one_pos 0).1

private theorem mass_ne_top : gaussianMass 1 0 (L : Set ℝ) ≠ ⊤ :=
  (discreteGaussian_exists L 1 one_pos 0).2.1

private theorem pmf_tsum_one :
    ∃ D : PMF L, (∀ x : L, D x = ENNReal.ofReal (gaussianFunction 1 0 (x : ℝ)) /
      gaussianMass 1 0 (L : Set ℝ)) ∧ ∑' x : L, D x = 1 := by
  obtain ⟨-, -, D, hD⟩ := discreteGaussian_exists L 1 one_pos 0
  exact ⟨D, hD, D.tsum_coe⟩

private theorem pmf_apply_pos (D : PMF L)
    (hD : ∀ x : L, D x = ENNReal.ofReal (gaussianFunction 2 (1 / 2) (x : ℝ)) /
      gaussianMass 2 (1 / 2) (L : Set ℝ)) (x : L) : 0 < D x := by
  rw [hD x]
  refine ENNReal.div_pos (ne_of_gt (ENNReal.ofReal_pos.mpr (Real.exp_pos _))) ?_
  exact (discreteGaussian_exists L 2 zero_lt_two (1 / 2)).2.1

end MathlibExtTest.ComputerScience.DiscreteGaussian
