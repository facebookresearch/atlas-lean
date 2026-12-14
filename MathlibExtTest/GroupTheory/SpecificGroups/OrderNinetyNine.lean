/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.SpecificGroups.OrderNinetyNine

/-- A group of order `99` is abelian. -/
example {G : Type*} [Group G] [Finite G] (hG : Nat.card G = 99) (a b : G) : a * b = b * a :=
  (Sylow.normal_and_isCompl_and_commutative_of_card_eq_99 hG default default).2.2.2.2.2.2 a b

/-- Its Sylow `11`-subgroup is normal. -/
example {G : Type*} [Group G] [Finite G] (hG : Nat.card G = 99) (Q : Sylow 11 G) :
    (Q : Subgroup G).Normal :=
  (Sylow.normal_and_isCompl_and_commutative_of_card_eq_99 hG default Q).2.2.2.1
