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
# Half-space events containing a multiset

For $N$ independent samples from a probability vector $\mu$, the event that the count multiset
contains a multiset $G$ lies in a half-space event $\{\sum_j h(y_j) \ge t\}$ whose probability
is at most $\prod_x (e N \mu(x))^{G(x)} / G(x)!$, by Markov's inequality for
$\exp(\sum_j h(y_j))$ (Park and Pham, Section 3.2).
-/

open Finset
open scoped NNReal Nat

namespace MathlibExt.PositiveEmpiricalProcess

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

/-- **A half-space event for a cheap multiset.** Let $\mu$ be a probability vector on a finite
type $\Omega$, $N > 0$, and $G$ a multiset over $\Omega$ with
$\prod_x (e N \mu(x))^{G(x)} / G(x)! < 1$. Then there are $h : \Omega \to [0, \infty)$ and
$t > 0$ such that every $y \in \Omega^N$ whose count multiset contains $G$ has
$\sum_j h(y_j) \ge t$, and the $\mu$-probability of $\{y : \sum_j h(y_j) \ge t\}$ is at most
$\prod_x (e N \mu(x))^{G(x)} / G(x)!$. -/
public theorem exists_halfSpace {μ : Ω → ℝ} (hμ0 : ∀ x, 0 ≤ μ x) (hμ1 : ∑ x, μ x = 1)
    {N : ℕ} (hN : 0 < N) (G : Ω → ℕ) (hG : coverCost μ N G < 1) :
    ∃ h : Ω → ℝ, (∀ x, 0 ≤ h x) ∧ ∃ t : ℝ, 0 < t ∧
      (∀ y : Fin N → Ω, G ≤ count y → t ≤ ∑ j, h (y j)) ∧
      ∑ y : Fin N → Ω, (∏ j, μ (y j)) * (if t ≤ ∑ j, h (y j) then 1 else 0) ≤
        coverCost μ N G := by
  sorry

end MathlibExt.PositiveEmpiricalProcess
