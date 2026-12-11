/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import WantedExt.NumberTheory.ReverseMinkowskiWanted
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import MathlibExt.ComputerScience.DiscreteGaussian

@[expose] public section

namespace Cslib.Crypto.DiscreteGaussian

set_option autoImplicit false

open scoped ENNReal

/-- **Zero-centered Gaussian mass equals the real lattice mass.**
For summable weights, zero-centered mass agrees with the real lattice mass. -/
theorem gaussianMass_zero {n : ℕ} (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) (s : ℝ)
    (h : Summable (fun x : L => gaussianFunction s 0 (x : EuclideanSpace ℝ (Fin n)))) :
    gaussianMass s 0 (L : Set (EuclideanSpace ℝ (Fin n))) =
      ENNReal.ofReal (MathlibExt.NumberTheory.ReverseMinkowskiWanted.ReverseMinkowski.ρ s L) := by
  change (∑' x : L, ENNReal.ofReal (gaussianFunction s 0 (x : EuclideanSpace ℝ (Fin n)))) = _
  simpa only [gaussianFunction, sub_zero, Submodule.norm_coe,
    MathlibExt.NumberTheory.ReverseMinkowskiWanted.ReverseMinkowski.ρ] using
    (ENNReal.ofReal_tsum_of_nonneg (fun x : L => (Real.exp_pos _).le) h).symm

end Cslib.Crypto.DiscreteGaussian
