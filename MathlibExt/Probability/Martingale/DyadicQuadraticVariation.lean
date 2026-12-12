/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Martingale.Basic
public import Mathlib.Probability.Process.Filtration

/-!
# Dyadic sum of squared increments

For a real process `M` indexed by `t ≥ 0`, `dyadicQuadVar M T n ω` is the sum of the
squared increments of `M` over the dyadic grid of mesh `2 ^ -n` truncated at `T`.
-/

open MeasureTheory
open scoped BigOperators NNReal

@[expose] public section

namespace MathlibExt.Probability.Martingale

/-- **Dyadic sum of squared increments.** For a real process $M$ indexed by $t \ge 0$,
a time $T \ge 0$, an integer $n \ge 0$ and an outcome $\omega$,
$$Q_T^n(\omega) = \sum_{j=0}^{\lceil 2^n T\rceil - 1}
  \bigl(M_{T \wedge (j+1)2^{-n}}(\omega) - M_{T \wedge j 2^{-n}}(\omega)\bigr)^2,$$
the sum of the squared increments of $M$ over the dyadic grid of mesh $2^{-n}$ truncated
at $T$; it is $0$ when $T = 0$. -/
public noncomputable def dyadicQuadVar {Ω : Type*} (M : ℝ≥0 → Ω → ℝ) (T : ℝ≥0)
    (n : ℕ) (ω : Ω) : ℝ :=
  ∑ j ∈ Finset.range ⌈(T : ℝ) * 2 ^ n⌉₊,
    (M (min T (((j : ℝ≥0) + 1) / 2 ^ n)) ω - M (min T ((j : ℝ≥0) / 2 ^ n)) ω) ^ 2

end MathlibExt.Probability.Martingale
