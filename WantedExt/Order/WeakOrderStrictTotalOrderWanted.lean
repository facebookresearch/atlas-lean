/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Economics.Preference.Basic
public import MathlibExt.Order.StrictTotalOrder

@[expose] public section

namespace MathlibExt.Order.WeakOrderStrictTotalOrderWanted

open MathlibExt.Economics

/-- **Weak orders without ties are strict total orders.** The strict part of every complete,
transitive preference is irreflexive and transitive. If mutual weak preference implies equality,
its strict part is a strict total order, and weak preference is equivalent to equality or strict
preference. Conversely, every strict total order yields a complete, transitive preference without
ties by adjoining equality, and the strict part of this preference is the original strict relation.
All comparisons have the same orientation; no finiteness or nonemptiness assumption is required.

Source: ATLAS, *Weak orders without ties are strict total orders*, derived from its definitions:
https://facebookresearch.github.io/atlas-lean/roadmap/Order/ordered-sets/strict-total-orders/weak-orders-without-ties-are-strict-total-orders/ -/
public theorem_wanted weak_order_strict_total_order {α : Type*} :
    (∀ P : Preference α, IsStrictOrder α P.StrictPref ∧
      (Std.Antisymm P.R → ∃ S : StrictTotalOrder α, S.lt = P.StrictPref ∧
        ∀ a b, P.R a b ↔ a = b ∨ S.lt a b)) ∧
    (∀ S : StrictTotalOrder α, ∃ P : Preference α,
      (∀ a b, P.R a b ↔ a = b ∨ S.lt a b) ∧ Std.Antisymm P.R ∧ P.StrictPref = S.lt)

end MathlibExt.Order.WeakOrderStrictTotalOrderWanted
