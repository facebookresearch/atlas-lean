/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.GroupTheory.SumOfElementOrders
public import MathlibExt.GroupTheory.SumOfElementOrdersNormalized
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import Mathlib.SetTheory.Cardinal.Finite

@[expose] public section

namespace MathlibExt.GroupTheory.SumOfElementOrdersNormalQuotientWanted

/-- **Order-sum bound under a normal quotient.** For a finite group `G` and a normal subgroup
`N`, `ψ(G) ≤ |N|² ψ(G/N)`, where `ψ` is `Group.sumOfElementOrders`, `|N|` is `Nat.card N`,
and `G/N` is `G ⧸ N`. Equivalently, `σ(G) ≤ σ(G/N)`, where `σ` is
`Group.squareNormalizedSumOfElementOrders`. The proof bounds each `orderOf g` by `|N|` times
the order of its image in `G/N`, with `|N|` preimages per quotient element. The endpoints
`N = ⊥` and `N = ⊤` are included. This holds for normal quotients only; it does not assert
`ψ(G) ≤ [G:H]² ψ(H)` for an arbitrary subgroup `H` (see Section 3 of Baniasad Azad–Khosravi
for a counterexample). The `Fintype (G ⧸ N)` instance follows from `G` finite and is supplied
as a hypothesis.

Sources: M. Baniasad Azad and B. Khosravi, *On two conjectures about the sum of element orders*,
https://arxiv.org/abs/1905.00815, Lemma 1.3; M. Tărnăuceanu, *Detecting structural properties of
finite groups by the sum of element orders*, https://arxiv.org/abs/1904.03340, equation (1). -/
public theorem_wanted sumOfElementOrdersNormalQuotientLe
    (G : Type*) [Group G] [Fintype G]
    (N : Subgroup G) [N.Normal] [Fintype (G ⧸ N)] :
    Group.sumOfElementOrders G ≤ (Nat.card N) ^ 2 * Group.sumOfElementOrders (G ⧸ N) ∧
    Group.squareNormalizedSumOfElementOrders G ≤
      Group.squareNormalizedSumOfElementOrders (G ⧸ N)

end MathlibExt.GroupTheory.SumOfElementOrdersNormalQuotientWanted
