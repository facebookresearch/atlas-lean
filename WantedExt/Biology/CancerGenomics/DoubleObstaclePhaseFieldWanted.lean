/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.CancerGenomics.DoubleObstaclePhaseField

/-!
# First-order optimality conditions for the double-obstacle phase-field tumor model

For the control problem of `Domains.Biology.CancerGenomics.DoubleObstaclePhaseField`, every
optimal control admits a limit adjoint state, a multiplier `Λ ∈ 𝒬*` and a subgradient of the
sparsity functional that satisfy the variational inequality (5.59). With
`ae_sliceNorm_eq_zero_iff_of_variationalInequality` this gives directional sparsity in time of
the optimal therapies.

## References

* P. Colli, A. Signori, J. Sprekels, *Optimal control problems with sparsity for phase field
  tumor growth models involving variational inequalities*, arXiv:2104.09814 (2021), Theorem 5.2
  and Remark 5.3; published as *Optimal Control Problems with Sparsity for Tumor Growth Models
  Involving Variational Inequalities*, J. Optim. Theory Appl. 194 (2022), 25–58.
-/

@[expose] public section

namespace Domains.Biology.CancerGenomics.DoubleObstaclePhaseFieldWanted

open Domains.Biology.CancerGenomics.DoubleObstaclePhaseField

/-- **Limit adjoint system and variational inequality at an optimal therapy.** Let `D` be the
data of the double-obstacle phase-field tumor control problem with the sparsity functional
`g(u) = ∑ᵢ ∫₀ᵀ ‖uᵢ(t, ·)‖_{L²(Ω)} dt`, satisfying `D.Assumptions`: `Ω ⊆ ℝ³` is a bounded connected
open set with `C^∞` boundary and `T > 0`; `α, β, χ > 0`; `F₂ ∈ C⁵` with Lipschitz `F₂'`;
`P, h ∈ C³` are nonnegative with bounded derivatives of order `0` to `3`; `u̲ᵢ < ûᵢ`;
`b₁, b₂, κ ≥ 0` and `b₀ > 0`; `φ̂_Ω ∈ L²(Ω)` and `φ̂_Q ∈ L²(Q)`;
`μ₀, σ₀ ∈ H¹(Ω) ∩ L^∞(Ω)`, `φ₀ ∈ W₀` and `|φ₀| ≤ c < 1` a.e. in `Ω`. Let `u` be an optimal control
with weak state `S`. Then there are an adjoint quadruple `A = (p, q, r, Λ)` solving the limit
adjoint system (5.54)–(5.57) with `p, r ∈ X`, `q ∈ L^∞(0, T; L²(Ω)) ∩ L²(0, T; H¹(Ω))` and
`Λ ∈ 𝒬*`, and a subgradient `l ∈ ∂g(u)` in `L²(Q)²`, such that the variational inequality
(5.59) holds with `d = (-h(φ) p, r)`.

Source: P. Colli, A. Signori, J. Sprekels, arXiv:2104.09814 (2021), Theorem 5.2. -/
theorem_wanted exists_limitAdjoint_of_isOptimalControl (D : Problem) (hD : D.Assumptions)
    {u : Fin 2 → ℝ × Space → ℝ} {S : State} (hopt : D.IsOptimalControl u S) :
    ∃ (A : Adjoint) (l : Fin 2 → ℝ × Space → ℝ),
      D.IsLimitAdjoint u S A ∧ D.IsSparsitySubgradient u l ∧ D.SatisfiesVI u S.φ A.p A.r l

end Domains.Biology.CancerGenomics.DoubleObstaclePhaseFieldWanted

end
