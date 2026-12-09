/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Topology.Instances.Matrix

@[expose] public section

namespace MathlibExt.Economics.LeontiefInverseSmallerWanted

/-- **Leontief inverse of a smaller input matrix.** Let `α` and `β` be `n × n` real matrices
with `0 ≤ β i j ≤ α i j` for all `i, j`. Let `θ < 1` and `ε ≥ 0` satisfy, for every row `i`,
`∑ j, α i j ≤ θ` and `∑ j, (α i j - β i j) ≤ ε`. Then `1 - α` and `1 - β` are invertible,
and with `A = (1 - α)⁻¹` and `B = (1 - β)⁻¹`, every row `i` satisfies
`∑ j, B i j ≥ ∑ j, A i j - ε / (1 - θ) ^ 2`.

Finite dimension is modelled by `Fin n`. The orientation follows the input-output convention:
`α i j` is the input of sector `i` per unit of sector `j`'s output, and the bounds are on row sums.

Source: D. Acemoglu and P. D. Azar, "Endogenous production networks", Econometrica
88(1):33–82, 2020, https://doi.org/10.3982/ECTA15899, Appendix A, Lemma A2 and its proof,
within the proof of Theorem 6, pp. 74–75. -/
theorem_wanted leontiefInverseSmaller_rowSum_ge
    (n : ℕ) (α β : Matrix (Fin n) (Fin n) ℝ) (θ ε : ℝ)
    (hβ0 : ∀ i j, 0 ≤ β i j)
    (hle : ∀ i j, β i j ≤ α i j)
    (hθ : θ < 1)
    (hα : ∀ i, ∑ j, α i j ≤ θ)
    (hε : 0 ≤ ε)
    (hdiff : ∀ i, ∑ j, (α i j - β i j) ≤ ε) :
    IsUnit (1 - α) ∧ IsUnit (1 - β) ∧
      ∀ i, ∑ j, (1 - β)⁻¹ i j ≥ ∑ j, (1 - α)⁻¹ i j - ε / (1 - θ) ^ 2

end MathlibExt.Economics.LeontiefInverseSmallerWanted
