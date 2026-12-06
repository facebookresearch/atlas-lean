/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.GroupTheory.SumOfElementOrdersNormalized

/-!
# Square-normalized sum of element orders
-/

@[expose] public section

namespace MathlibExt.GroupTheory.SumOfElementOrdersNormalizedWanted

/-- For a finite group `G`, the square-normalized sum of element orders is the positive
rational number `ψ(G) / |G|²`, where `ψ(G)` includes the order of every element, including
the identity. Both numerator and cardinality are cast to `ℚ` before division. The trivial
group has value `1`.

Source: M. Tărnăuceanu, *Detecting structural properties of finite groups by the sum of
element orders*, introduction, the function denoted `ψ''`.
https://arxiv.org/abs/1904.03340 -/
public theorem_wanted square_normalized_sum_of_element_orders (G : Type*) [Group G]
    [Fintype G] :
    Group.squareNormalizedSumOfElementOrders G =
        (Group.sumOfElementOrders G : ℚ) / (Fintype.card G : ℚ) ^ 2 ∧
      0 < Group.squareNormalizedSumOfElementOrders G

end MathlibExt.GroupTheory.SumOfElementOrdersNormalizedWanted
