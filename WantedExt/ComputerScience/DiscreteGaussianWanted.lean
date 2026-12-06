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

@[expose] public section

namespace Cslib.Crypto.DiscreteGaussian

set_option autoImplicit false

open scoped ENNReal

/-- Gaussian weight of `x` with width `s` and center `c`. -/
noncomputable def gaussianFunction {E : Type*} [NormedAddCommGroup E]
    (s : ℝ) (c x : E) : ℝ :=
  Real.exp (-Real.pi * ‖x - c‖ ^ 2 / s ^ 2)

/-- Gaussian mass of a countable set, allowing infinite mass. -/
noncomputable def gaussianMass {E : Type*} [NormedAddCommGroup E]
    (s : ℝ) (c : E) (A : Set E) : ℝ≥0∞ :=
  ∑' x : A, ENNReal.ofReal (gaussianFunction s c x)

/-- For summable weights, zero-centered mass agrees with the existing real lattice mass. -/
theorem gaussianMass_zero {n : ℕ} (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) (s : ℝ)
    (h : Summable (fun x : L => gaussianFunction s 0 (x : EuclideanSpace ℝ (Fin n)))) :
    gaussianMass s 0 (L : Set (EuclideanSpace ℝ (Fin n))) =
      ENNReal.ofReal (MathlibExt.NumberTheory.ReverseMinkowskiWanted.ReverseMinkowski.ρ s L) := by
  change (∑' x : L, ENNReal.ofReal (gaussianFunction s 0 (x : EuclideanSpace ℝ (Fin n)))) = _
  simpa only [gaussianFunction, sub_zero, Submodule.norm_coe,
    MathlibExt.NumberTheory.ReverseMinkowskiWanted.ReverseMinkowski.ρ] using
    (ENNReal.ofReal_tsum_of_nonneg (fun x : L => (Real.exp_pos _).le) h).symm

/-- **Discrete Gaussian on a lattice.** Let `L` be a full-rank lattice in a finite-dimensional
real inner-product space, let `s > 0`, and let `c` be any center. The Gaussian function is
`gaussianFunction s c x = exp (-π ‖x - c‖² / s²)`, and the Gaussian mass of a countable set is
its sum over that set. The lattice mass is positive and finite, and there is a probability
mass function on `L` assigning to each point its Gaussian weight divided by the lattice mass.

Set mass takes values in the extended nonnegative reals since a countable set can have infinite
mass. Discreteness and full rank are expressed by `DiscreteTopology L` and `IsZLattice ℝ L`;
finite-dimensionality supplies the ambient dimension. No convergence hypothesis is imposed on
`L`: finiteness of its mass is part of the wanted statement.

Sources: D. Micciancio and O. Regev, "Worst-Case to Average-Case Reductions Based on Gaussian
Measures", SIAM Journal on Computing 37(1), 2007; O. Regev, "On Lattices, Learning with Errors,
Random Linear Codes, and Cryptography", Journal of the ACM 56(6), 2009. -/
public theorem_wanted discreteGaussian_exists {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L] (s : ℝ) (hs : 0 < s) (c : E) :
    0 < gaussianMass s c (L : Set E) ∧ gaussianMass s c (L : Set E) ≠ ⊤ ∧
      ∃ D : PMF L, ∀ x : L,
        D x = ENNReal.ofReal (gaussianFunction s c (x : E)) / gaussianMass s c (L : Set E)

end Cslib.Crypto.DiscreteGaussian
