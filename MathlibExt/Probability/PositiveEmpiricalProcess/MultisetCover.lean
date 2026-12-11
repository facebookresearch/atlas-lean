/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.PositiveEmpiricalProcess.Basic

import MathlibExt.Probability.PositiveEmpiricalProcess.TupleCounts

/-!
# Minimum fragments of multisets

The multiset form of the minimum-fragment argument of Park and Pham. A family $\mathcal{F}$ of
multisets, each $U$ carrying nonnegative weights $w_U$, admits a cheap cover once multisets of
size $K N$ that are far from every member of $\mathcal{F}$ carry at least half of the
multinomial mass.
-/

open Finset
open scoped NNReal Nat

namespace MathlibExt.PositiveEmpiricalProcess

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

/-- **Cheap covers from bad multisets.** Let $\mu$ be a probability vector on a finite type
$\Omega$, let $N > 0$ and $K \ge 64$, and let $\mathcal{F}$ be a finite family of multisets,
each $U \in \mathcal{F}$ with weights $w_U \ge 0$. Suppose a finite set of multisets $W$ of
size $K N$ has multinomial mass at least $1/2$ and each of its members satisfies
$2 \sum_x \min(W(x), U(x)) w_U(x) < \sum_x U(x) w_U(x)$ for all $U \in \mathcal{F}$. Then there
is a finite set $\mathcal{G}$ of multisets such that every member of $\mathcal{F}$ contains a
member of $\mathcal{G}$ and $\sum_{G \in \mathcal{G}} \prod_x (e N \mu(x))^{G(x)} / G(x)! \le 1/2$. -/
public theorem exists_cheap_cover_of_bad_mass {μ : Ω → ℝ} (hμ0 : ∀ x, 0 ≤ μ x)
    (hμ1 : ∑ x, μ x = 1) {N K : ℕ} (hN : 0 < N) (hK : 64 ≤ K) (F : Finset (Ω → ℕ))
    (w : (Ω → ℕ) → Ω → ℝ) (hw : ∀ U x, 0 ≤ w U x) (bad : Finset (Ω → ℕ))
    (hsize : ∀ W ∈ bad, ∑ x, W x = K * N)
    (hmass : 1 / 2 ≤ ∑ W ∈ bad, multinomialMass μ (K * N) W)
    (hbad : ∀ W ∈ bad, ∀ U ∈ F,
      2 * ∑ x, (min (W x) (U x) : ℝ) * w U x < ∑ x, (U x : ℝ) * w U x) :
    ∃ G : Finset (Ω → ℕ), (∀ S ∈ F, ∃ T ∈ G, T ≤ S) ∧ ∑ T ∈ G, coverCost μ N T ≤ 1 / 2 := by
  sorry

end MathlibExt.PositiveEmpiricalProcess
