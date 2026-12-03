/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Economics.Finance.LongOnlyAttainment
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.Order.Filter.Extr

/-! # Wanted: unique long-only optimum under positivity on feasible differences -/

@[expose] public section

open Matrix
open MathlibExt.Probability.Finance.LongOnlyAttainment

namespace WantedExt.Economics.LongOnlyUniqueOptimumWanted

/-- **Unique long-only optimum under positivity on feasible differences.** Let `Sigma` be a
real symmetric matrix and `targetSlice μv m` the nonempty set of long-only portfolios with
expected return `m` (`w ≥ 0`, `∑ i, w i = 1`, `μv ⬝ᵥ w = m`). If
`(w - v) ⬝ᵥ (Sigma *ᵥ (w - v)) > 0` for all distinct `w, v` in the slice, then
`w ⬝ᵥ (Sigma *ᵥ w)` has exactly one minimizer on the slice: at most one by the midpoint
argument (the midpoint of two distinct minimizers stays in the slice and is strictly better),
and at least one by attainment (`exists_isMinOn_targetSlice`). Positive definiteness of
`Sigma` is sufficient, yielding the pairwise hypothesis with `d := w - v`
(`Matrix.PosDef.dotProduct_mulVec_pos`); positivity on every nonzero `d` with
`∑ i, d i = 0` and `μv ⬝ᵥ d = 0` is sufficient, since each difference of slice points
satisfies both equations. Neither is necessary: with three assets, `Sigma = -I`,
`μv = (0, 1, 1)` and `m = 0`, the slice is the singleton `{(1, 0, 0)}`, so the pairwise
hypothesis holds vacuously while `Sigma` is not positive definite and the direction
`(0, 1, -1)` has value `-2`. If the slice is a single point the hypothesis is vacuous and
its point is the minimizer. Finiteness of the asset index (`Fintype ι`) is supplied, since
the page's sums presuppose finitely many assets.

Source: ATLAS wiki planned page "Unique long-only optimum under positivity on feasible
differences", derived there from its definitions and linked results; no external source. -/
public theorem_wanted existsUnique_longOnlyMinimizer_of_pairwisePos {ι : Type*} [Fintype ι]
    (Sigma : Matrix ι ι ℝ) (μv : ι → ℝ) (m : ℝ)
    (hSymm : Sigma.IsSymm)
    (hne : (targetSlice μv m).Nonempty)
    (hpos : ∀ w ∈ targetSlice μv m, ∀ v ∈ targetSlice μv m, w ≠ v →
      0 < (w - v) ⬝ᵥ (Sigma *ᵥ (w - v))) :
    ∃! w, w ∈ targetSlice μv m ∧
      IsMinOn (fun w => w ⬝ᵥ (Sigma *ᵥ w)) (targetSlice μv m) w

end WantedExt.Economics.LongOnlyUniqueOptimumWanted
