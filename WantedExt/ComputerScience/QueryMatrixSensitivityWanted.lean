/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Crypto.Privacy.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Order.Bounds.Defs

@[expose] public section

namespace Cslib.Crypto.Privacy

/-- **ℓ₁ sensitivity of a query matrix.** For a real `m × n` matrix with `n ≥ 1`, the
maximum ℓ₁ difference of query answers over natural-number histograms differing by one
record equals the largest column absolute sum. Counts are cast to reals before subtraction
or matrix multiplication. The same maximum holds for `histogramAdj`, which also allows
identical histograms. `IsGreatest` includes attainment, hence nonemptiness, of each maximum.
Zero query rows are allowed; all column sums and the sensitivity are then zero.

Sources: C. Li, G. Miklau, M. Hay, A. McGregor and V. Rastogi,
*The matrix mechanism: optimizing linear counting queries under differential privacy*,
The VLDB Journal 24 (2015), 757–781, Section 3 and Proposition 2; C. Li, M. Hay,
V. Rastogi, G. Miklau and A. McGregor, *Optimizing Linear Counting Queries Under
Differential Privacy*, PODS 2010, arXiv:0912.4742v2, Definitions 2.1–2.3 and Proposition 1.
The earlier source's column-sum upper index is corrected to `m`, the number of rows. -/
theorem_wanted queryMatrix_l1_sensitivity (m n : ℕ) (hn : 1 ≤ n)
    (Q : Matrix (Fin m) (Fin n) ℝ) :
    let columnSum : Fin n → ℝ := fun j ↦ ∑ i, |Q i j|
    let answerDifference : (Fin n → ℕ) → (Fin n → ℕ) → ℝ := fun x y ↦
      ∑ i, |(Q.mulVec (fun j ↦ (x j : ℝ))) i - (Q.mulVec (fun j ↦ (y j : ℝ))) i|
    ∃ Δ : ℝ,
      IsGreatest (Set.range columnSum) Δ ∧
      IsGreatest {d : ℝ | ∃ x y : Fin n → ℕ,
        histogramAdj x y ∧ (∑ j, |(x j : ℝ) - (y j : ℝ)|) = 1 ∧
          d = answerDifference x y} Δ ∧
      IsGreatest {d : ℝ | ∃ x y : Fin n → ℕ,
        histogramAdj x y ∧ d = answerDifference x y} Δ ∧
      (m = 0 → Δ = 0)

end Cslib.Crypto.Privacy

end
