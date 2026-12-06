/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.Stochastic
public import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.RateMatrix

/-!
# Mutation in neutral multitype branching diffusions

Burden and Griffiths (2023, Section 2; equations and sections are numbered as in
arXiv:2107.13197v3 throughout) model a population of `d` allele types, with `Xᵢ(t) ≥ 0` the scaled
size of type `i`, by the neutral multitype Feller diffusion
(`MathlibExt.Probability.MultitypeFellerDiffusion`) with diffusion coefficient `1/2`, Malthusian
growth parameter `α` and a mutation rate matrix `γ` (`ProbabilityTheory.IsRateMatrix`): its
generator is

`𝓛 = ½ ∑ᵢ xᵢ ∂²/∂xᵢ² + α ∑ᵢ xᵢ ∂/∂xᵢ + ∑ᵢ ∑ⱼ γⱼᵢ xⱼ ∂/∂xᵢ`

(their Eq. (3)). They obtain it as the diffusion limit of a Bienaymé–Galton–Watson process started
from `Y(0)` individuals, with offspring mean `λ` and variance `σ²`, in which each offspring of a
parent of type `i` has type `j` with probability `r_{ij}`: with `t = σ² τ / Y(0)` and
`X(t) = Y(⌊τ⌋) / Y(0)`, they let `Y(0) → ∞`, `λ → 1` and `r_{ij} → δᵢⱼ` with
`α = Y(0) log λ / σ²` and `γᵢⱼ = Y(0) (r_{ij} - δᵢⱼ) / σ²` fixed (their Eqs. (1) and (2)). For
small mutation rates they write `γᵢⱼ = ½ θ (Pᵢⱼ - δᵢⱼ)` for a stochastic matrix `P` and an overall
mutation rate `θ` (their Eq. (27), `mutationRateMatrix`). With `r_{ij} = u Pᵢⱼ` for `i ≠ j`,
Eqs. (2) and (27) give `θ = 2 Y(0) u / σ²`: for `Y(0) = 2N` gene copies and `σ² = 1` this is
`θ = 4Nu`, Eq. (1) measures time in units of `2N` generations, and the total mutation rate
`-γᵢᵢ = ½ θ (1 - Pᵢᵢ)` of a lineage of type `i` is `θ / 2` when `Pᵢᵢ = 0`, as in the conventions
of the Biology library.

## Main definitions

* `mutationRateMatrix θ P`: the mutation rate matrix `γ = ½ θ (P - 1)`.

## Main results

* `isRateMatrix_mutationRateMatrix`: for `θ ≥ 0` and a stochastic `P`, `½ θ (P - 1)` is a rate
  matrix.

## References

* C. J. Burden and R. C. Griffiths, *The stationary and quasi-stationary properties of neutral
  multi-type branching process diffusions*, Stochastic Models 39 (2023), 185–218,
  doi:10.1080/15326349.2022.2083167; numbered as in arXiv:2107.13197v3, Sections 2 and 5.
-/

@[expose] public section

namespace Domains.Biology.PopulationGenetics.Diffusion.MultitypeBranching

variable {d : ℕ}

/-- The mutation rate matrix `γ = ½ θ (P - 1)` of an overall mutation rate `θ` and a matrix `P`,
`γᵢⱼ = ½ θ (Pᵢⱼ - δᵢⱼ)` (Burden and Griffiths 2023, Eq. (27), numbered as in arXiv:2107.13197v3).
It is meant for `θ ≥ 0` and a stochastic matrix `P` (`Matrix.rowStochastic`); the definition
accepts any real `θ` and any square matrix `P`. -/
noncomputable def mutationRateMatrix (θ : ℝ) (P : Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  (θ / 2) • (P - 1)

-- For `θ ≥ 0` and a stochastic matrix `P`, `½ θ (P - 1)` is a rate matrix: its off-diagonal
-- entries `½ θ Pᵢⱼ` are nonnegative and its rows sum to `½ θ (1 - 1) = 0`.
theorem isRateMatrix_mutationRateMatrix {θ : ℝ} (hθ : 0 ≤ θ) {P : Matrix (Fin d) (Fin d) ℝ}
    (hP : P ∈ Matrix.rowStochastic ℝ (Fin d)) :
    ProbabilityTheory.IsRateMatrix (mutationRateMatrix θ P) where
  nonneg_of_ne i j hij := by
    have h : mutationRateMatrix θ P i j = θ / 2 * P i j := by
      simp [mutationRateMatrix, Matrix.one_apply_ne hij]
    rw [h]
    exact mul_nonneg (by linarith) (Matrix.nonneg_of_mem_rowStochastic hP)
  sum_row i := by
    have h : ∀ j, mutationRateMatrix θ P i j = θ / 2 * (P i j - if i = j then 1 else 0) :=
      fun j => by simp [mutationRateMatrix, Matrix.one_apply]
    simp only [h, ← Finset.mul_sum, Finset.sum_sub_distrib,
      Matrix.sum_row_of_mem_rowStochastic hP i, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
      sub_self, mul_zero]

end Domains.Biology.PopulationGenetics.Diffusion.MultitypeBranching
