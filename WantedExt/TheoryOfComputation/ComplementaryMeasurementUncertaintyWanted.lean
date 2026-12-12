/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Complexity.QuantumGates.StateCircuitDepth
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Uncertainty for complementary projective measurements
-/

@[expose] public section

open scoped ComplexOrder

set_option autoImplicit false

namespace Cslib.ComplementaryMeasurementUncertaintyWanted

/-- The basis vector given by column `i` of a unitary matrix `U`. -/
noncomputable def basisVector {D : ℕ} (U : Matrix.unitaryGroup (Fin D) ℂ) (i : Fin D) :
    Fin D → ℂ :=
  fun r => (U : Matrix (Fin D) (Fin D) ℂ) r i

/-- The Born-rule probability of outcome `i` when the density matrix `ρ` is measured in the
orthonormal basis formed by the columns of `U`. -/
noncomputable def outcomeProbability {D : ℕ} (ρ : Matrix (Fin D) (Fin D) ℂ)
    (U : Matrix.unitaryGroup (Fin D) ℂ) (i : Fin D) : ℝ :=
  (star (basisVector U i) ⬝ᵥ ρ.mulVec (basisVector U i)).re

/-- The inner product between column `i` of `E` and column `j` of `F`. -/
noncomputable def basisOverlap {D : ℕ} (E F : Matrix.unitaryGroup (Fin D) ℂ)
    (i j : Fin D) : ℂ :=
  star (basisVector E i) ⬝ᵥ basisVector F j

/-- **Uncertainty relation for mutually unbiased projective measurements.** Let `E` and `F` be
orthonormal bases of a nonzero `D`-dimensional complex register, represented by unitary matrices,
and assume they are mutually unbiased: every squared overlap is `1 / D`. For every positive
semidefinite trace-one density matrix `ρ`, the probabilities of any outcome `i` in basis `E` and
any outcome `j` in basis `F` sum to at most `1 + 1 / √D`.

The conclusion is the pointwise form of the page's maximum-probability inequality. Since both
finite outcome sets are nonempty, choosing an outcome attaining each maximum shows the two forms
are equivalent. In particular, the logical X- and Z-bases of a CSS code cannot both have an
outcome of probability close to one when their logical dimension is large.

Sources: Hans Maassen and J. B. M. Uffink, "Generalized entropic uncertainty relations",
*Physical Review Letters* 60 (1988); Anurag Anshu, Nikolas P. Breuckmann and Chinmay Nirkhe,
"NLTS Hamiltonians from good quantum codes", STOC (2023), arXiv:2206.13228. -/
public theorem_wanted complementary_measurement_uncertainty {D : ℕ} (hD : 0 < D)
    (ρ : Matrix (Fin D) (Fin D) ℂ) (hρ : ρ.PosSemidef) (htrace : ρ.trace = 1)
    (E F : Matrix.unitaryGroup (Fin D) ℂ)
    (hMUB : ∀ i j, Complex.normSq (basisOverlap E F i j) = 1 / (D : ℝ)) :
    ∀ i j, outcomeProbability ρ E i + outcomeProbability ρ F j ≤
      1 + 1 / Real.sqrt (D : ℝ)

end Cslib.ComplementaryMeasurementUncertaintyWanted
