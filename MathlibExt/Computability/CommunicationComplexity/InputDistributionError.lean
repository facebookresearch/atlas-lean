/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Computability.CommunicationComplexity.Minimax

@[expose] public section

namespace MathlibExt.Computability.CommunicationComplexity

open Convexity

/-- **Testing worst-case error by distributions.** Fix a randomized protocol for a Boolean
function on two finite input sets and a real bound $\varepsilon$. Its error on every input is at
most $\varepsilon$ exactly when the average error is at most $\varepsilon$ under every joint input
distribution independent of the protocol randomness.

Source: Rao and Yehudayoff,
[*Communication Complexity*](https://yehudayoff.net.technion.ac.il/files/2016/03/book.pdf),
author draft of 2016-02-22, Chapter 3, p. 48 (error conventions). -/
theorem pointwise_error_le_iff_all_distributions {X Y : Type*} [Fintype X] [Fintype Y]
    (P : RandomizedProtocol X Y) (f : X → Y → Bool) (ε : ℝ) :
    (∀ x y, P.error f x y ≤ ε) ↔ ∀ μ : StdSimplex ℝ (X × Y),
      (∑ z : X × Y, μ.weights z * P.error f z.1 z.2) ≤ ε := by
  classical
  constructor
  · intro h μ
    calc
      _ ≤ ∑ z : X × Y, μ.weights z * ε := Finset.sum_le_sum fun z _ =>
        mul_le_mul_of_nonneg_left (h _ _) (μ.weights_nonneg z)
      _ = _ := by rw [← Finset.sum_mul, μ.total_of_fintype, one_mul]
  · intro h x y
    simpa [StdSimplex.weights_single, Finsupp.single_apply] using h (.single (x, y))

end MathlibExt.Computability.CommunicationComplexity
