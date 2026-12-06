/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.GroupTheory.SumOfElementOrders

namespace Group

/-- **Submultiplicativity of sums of element orders.** For finite groups $G$ and $H$,
$\psi(G \times H) \leq \psi(G)\psi(H)$, with no coprimality or commutativity assumption.

Sources: M. Baniasad Azad and B. Khosravi, *On two conjectures about the sum of element orders*,
https://arxiv.org/abs/1905.00815, Lemma 1.4; M. Tărnăuceanu, *Detecting structural properties of
finite groups by the sum of element orders*, https://arxiv.org/abs/1904.03340, Lemma 1.2(3). -/
theorem_wanted sum_of_element_orders_prod_le (G H : Type*)
    [Group G] [Group H] [Fintype G] [Fintype H] :
    sumOfElementOrders (G × H) ≤ sumOfElementOrders G * sumOfElementOrders H

end Group
