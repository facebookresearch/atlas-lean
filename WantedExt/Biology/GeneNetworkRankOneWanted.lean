/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.FiniteMarkovChainConvergence
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

@[expose] public section

namespace WantedExt.Biology.GeneNetworkRankOneWanted

open Matrix
open MathlibExt.Probability.FiniteMarkovChainConvergence

/-- The fundamental matrix `(I - P + e πᵀ)⁻¹` of a square matrix `P` and a row vector `π`
(row-vector convention): `e πᵀ` is the matrix each of whose rows is `π`, and `⁻¹` is Lean's matrix
inverse, which is `0` when `I - P + e πᵀ` is singular. -/
noncomputable def fundamentalMatrix {S : Type*} [Fintype S] [DecidableEq S]
    (P : Matrix S S ℝ) (π : S → ℝ) : Matrix S S ℝ :=
  (1 - P + vecMulVec (fun _ => 1) π)⁻¹

/-- **Stationary distribution and fundamental matrix under a rank-one perturbation.**
For a finite nonempty state space, let `P` and `P + a bᵀ` be irreducible row-stochastic
matrices, with `∑ b = 0`. If `π` is the stationary distribution of `P`, the perturbed
stationary distribution is `π + ((πᵀ a) / (1 - bᵀ Z a)) bᵀ Z`, where
`Z = (I - P + e πᵀ)⁻¹`. Both stationary distributions are unique, both defining
matrices are nonsingular, and the denominator is nonzero. The perturbed fundamental
matrix is the product of the two displayed corrections. Aperiodicity is not assumed.

For Boolean states `Fin n → Bool`, control at state `x` that flips gene `g : Fin n`
is the instance `a = Pi.single x 1` and
`b y = P (Function.update x g (!(x g))) y - P x y`, assuming the controlled chain
is irreducible. This replaces row `x` by the flipped state's row, and specializes
`πᵀ a` to `π x` and `Z a` to column `x` of `Z`.

Source: X. Qian, I. Ivanov, N. Ghaffari and E. R. Dougherty,
"Intervention in gene regulatory networks via greedy control policies based on
long-run behavior", BMC Systems Biology 3 (2009), 61, Theorems 1–3, Equation (12)
and the gene-flipping specialization, https://doi.org/10.1186/1752-0509-3-61. -/
public theorem_wanted stationaryDistribution_rankOne
    {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S]
    (P : Matrix S S ℝ) (a b π : S → ℝ)
    (hP : P ∈ rowStochastic ℝ S) (hPirr : P.IsIrreducible)
    (hb : ∑ y, b y = 0)
    (hQ : P + vecMulVec a b ∈ rowStochastic ℝ S)
    (hQirr : (P + vecMulVec a b).IsIrreducible)
    (hπ0 : ∀ y, 0 ≤ π y) (hπ1 : ∑ y, π y = 1) (hπP : π ᵥ* P = π) :
    let Q := P + vecMulVec a b
    let π' := (exists_stationary hQ).choose
    let Z := fundamentalMatrix P π
    let d := 1 - b ⬝ᵥ (Z *ᵥ a)
    (∀ μ : S → ℝ, (∑ y, μ y = 1) → μ ᵥ* P = μ → μ = π) ∧
    (∀ μ : S → ℝ, (∑ y, μ y = 1) → μ ᵥ* Q = μ → μ = π') ∧
    (1 - P + vecMulVec (fun _ => 1) π).det ≠ 0 ∧
    d ≠ 0 ∧
    π' = π + ((π ⬝ᵥ a) / d) • (b ᵥ* Z) ∧
    (1 - Q + vecMulVec (fun _ => 1) π').det ≠ 0 ∧
    fundamentalMatrix Q π' =
      (1 - ((π ⬝ᵥ a) / d) • vecMulVec (fun _ => 1) (b ᵥ* Z)) *
        (Z + (1 / d) • vecMulVec (Z *ᵥ a) (b ᵥ* Z))

end WantedExt.Biology.GeneNetworkRankOneWanted
