/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.FiniteSubgroupOrderTorsionfreeIndex

open MetaMathlibExt

example {G : Type*} [Group G] (H : Subgroup G) [H.FiniteIndex] [IsMulTorsionFree H]
    (F : Subgroup G) [Finite F] (h : H.index = 1) : Nat.card F = 1 :=
  Nat.dvd_one.mp (h ▸ finite_subgroup_order_dvd_torsionfree_index H F)
