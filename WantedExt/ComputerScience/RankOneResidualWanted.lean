/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.MachineLearning.Attention.Basic
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Order.Filter.Extr

/-! # Rank-one residual of token representations -/

@[expose] public section

namespace Cslib.MachineLearning.Attention

open scoped Matrix.Norms.Operator

/-- For a real matrix `M`, the functional is the square root of the product of
the induced infinity norms of `Mᵀ` and `M`. -/
noncomputable def oneInfinityFunctional {n d : ℕ} (M : Matrix (Fin n) (Fin d) ℝ) : ℝ :=
  Real.sqrt (‖M.transpose‖ * ‖M‖)

/-- `IsRankOneResidual measure X z R` holds iff `z` minimizes
`w ↦ measure (X - 1 wᵀ)` over all embedding vectors `w`
(`z ∈ argmin_w measure (X - 1 wᵀ)`) and `R = X - 1 zᵀ`
(`res(X) = X - 1 z_Xᵀ`). `Matrix.replicateRow (Fin n) z` is the matrix
`1 zᵀ` with all rows equal to `z`, of rank at most one, possibly zero. -/
def IsRankOneResidual {n d : ℕ} (measure : Matrix (Fin n) (Fin d) ℝ → ℝ)
    (X : Matrix (Fin n) (Fin d) ℝ) (z : Fin d → ℝ)
    (R : Matrix (Fin n) (Fin d) ℝ) : Prop :=
  IsMinOn (fun w => measure (X - Matrix.replicateRow (Fin n) w)) Set.univ z ∧
    R = X - Matrix.replicateRow (Fin n) z

/-- **A minimizing token vector and its residual matrix.**

For positive token and embedding dimensions, return a pair `(z, R)` where `z`
minimizes `measure (X - 1 wᵀ)` over all embedding vectors `w`, and
`R = X - 1 zᵀ`. No uniqueness is required.

The primary measure is `oneInfinityFunctional`.

Source: Y. Dong, J.-B. Cordonnier and A. Loukas, *Attention is not all you need:
pure attention loses rank doubly exponentially with depth*, ICML 2021, PMLR 139,
2793–2803, Notation and §2.2 (before Theorem 2.2).
https://proceedings.mlr.press/v139/dong21a.html

The alternative in `hmeasure` permits any genuine real matrix norm, encoded by
`NormedSpace.Core`; this is a convention of the page, not a claim of the cited
paper. The identical-row approximation has rank at most one, possibly zero. -/
def_wanted rankOneResidual {n d : ℕ} (hn : 0 < n) (hd : 0 < d)
    (X : Matrix (Fin n) (Fin d) ℝ) (measure : Matrix (Fin n) (Fin d) ℝ → ℝ)
    (hmeasure : measure = oneInfinityFunctional ∨
      ∃ N : Norm (Matrix (Fin n) (Fin d) ℝ),
        (letI := N; NormedSpace.Core ℝ (Matrix (Fin n) (Fin d) ℝ)) ∧ measure = N.norm) :
    {p : (Fin d → ℝ) × Matrix (Fin n) (Fin d) ℝ //
      IsRankOneResidual measure X p.1 p.2}

end Cslib.MachineLearning.Attention
