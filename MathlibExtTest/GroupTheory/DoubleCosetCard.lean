/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.GroupTheory.DoubleCosetCard

/-! # Double cosets with a trivial factor -/

@[expose] public section

open DoubleCoset in
example {G : Type*} [Group G] (K : Subgroup G) (w : G) :
    (doubleCoset w (⊥ : Subgroup G) K).ncard = Nat.card K := by
  rw [ncard_eq_card_mul_relIndex, Subgroup.relIndex_bot_right, mul_one]

open scoped Pointwise in
example {G : Type*} [Group G] (H K : Subgroup G) (w : G) :
    (DoubleCoset.doubleCoset w⁻¹ K H)⁻¹ = DoubleCoset.doubleCoset w H K := by
  rw [DoubleCoset.inv_doubleCoset, inv_inv]
