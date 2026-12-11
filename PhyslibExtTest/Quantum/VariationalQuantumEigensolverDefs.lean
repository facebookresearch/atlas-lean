/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.Quantum.VariationalQuantumEigensolverDefs

/-!

# Tests for `PhyslibExt.Quantum.VariationalQuantumEigensolverDefs`

The experiment on no batches and on one batch, the zero-shot convention of the Pauli estimate, and
the sampled energy as the weighted sum of the Pauli estimates.

-/

@[expose] public section

namespace Quantum.VariationalQuantumEigensolver.Test

open Matrix Quantum.VariationalQuantumEigensolver

variable {q m L : ℕ} (M : Model q m L) (shots : Fin L → ℕ)

/-- With no batches the experiment returns the empty history with mass one. -/
example (θ₀ : Fin m → ℝ) (update : List ((Fin m → ℝ) × ℝ) → (Fin m → ℝ)) :
    experiment M shots θ₀ update [] = ([], 1) := rfl

/-- One batch is measured at the initial parameters, and its mass is the batch mass there. -/
example (θ₀ : Fin m → ℝ) (update : List ((Fin m → ℝ) × ℝ) → (Fin m → ℝ))
    (x : Samples q L shots) :
    experiment M shots θ₀ update [x] =
      ([(θ₀, sampledEnergy M shots x)], batchMass M shots θ₀ x) := by
  simp [experiment]

/-- A term with no shots has estimate zero. -/
example (x : Samples q L shots) (l : Fin L) (h : shots l = 0) :
    pauliEstimate M shots x l = 0 := by
  simp [pauliEstimate, h]

/-- The sampled energy weights each Pauli estimate by its coefficient. -/
example (x : Samples q L shots) :
    sampledEnergy M shots x = ∑ l, M.weights l * pauliEstimate M shots x l := rfl

/-- The prepared state is the circuit applied to the reference vector. -/
example (θ : Fin m → ℝ) :
    prepared M θ = WithLp.toLp 2 ((M.circuit θ : Matrix _ _ ℂ) *ᵥ M.reference.ofLp) := rfl

end Quantum.VariationalQuantumEigensolver.Test
