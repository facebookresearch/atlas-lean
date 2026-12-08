/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Analysis.ODE.LinearizedStability
public import Mathlib.Analysis.Normed.Module.Seminorm.Basic

/-!
# Exponential stability of linear differential equations
-/

@[expose] public section

open Filter
open scoped Matrix Topology

namespace MathlibExt.Analysis.ExponentialStabilityWanted

/-- **Hurwitz matrices and exponential decay of linear differential equations, as a statement.**
For a real square matrix
`A` on the finite-dimensional space `ι → ℝ` and any norm `p`, the following are equivalent:
`A` is Hurwitz; its exponential has a uniform bound `p (exp (t • A) *ᵥ v) ≤
M * Real.exp (-(c * t)) * p v` with `M, c > 0` for all nonnegative times and all vectors;
every forward-global solution of `ξ' = A *ᵥ ξ` converges to zero. A norm is represented by
a seminorm with trivial kernel. Solutions have derivatives within `[0, ∞)`, including the
right derivative at zero. The decay condition is independent of the chosen norm, since
all norms on a finite-dimensional real vector space are equivalent.

Source: E. D. Sontag, *Mathematical Control Theory: Deterministic Finite Dimensional Systems*,
second edition, Springer, 1998, Appendix C.5, Proposition C.5.1, part 1, and Definition C.5.2,
pp. 491–492. The Hurwitz-to-decay direction for the sup norm is
`Matrix.IsHurwitz.exists_norm_exp_smul_mulVec_le`. -/
theorem_wanted isHurwitz_iff_exponential_stability {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (p : Seminorm ℝ (ι → ℝ))
    (hp : ∀ v : ι → ℝ, p v = 0 → v = 0) :
    let decay : Seminorm ℝ (ι → ℝ) → Prop := fun q =>
      ∃ M c : ℝ, 0 < M ∧ 0 < c ∧ ∀ t : ℝ, 0 ≤ t → ∀ v : ι → ℝ,
        q (NormedSpace.exp (t • A) *ᵥ v) ≤ M * Real.exp (-(c * t)) * q v
    (A.IsHurwitz ↔ decay p) ∧
      (decay p ↔ ∀ ξ : ℝ → ι → ℝ,
        (∀ t : ℝ, 0 ≤ t → HasDerivWithinAt ξ (A *ᵥ ξ t) (Set.Ici 0) t) →
          Tendsto ξ atTop (𝓝 0)) ∧
      (∀ q : Seminorm ℝ (ι → ℝ), (∀ v : ι → ℝ, q v = 0 → v = 0) →
        (decay p ↔ decay q))

end MathlibExt.Analysis.ExponentialStabilityWanted
