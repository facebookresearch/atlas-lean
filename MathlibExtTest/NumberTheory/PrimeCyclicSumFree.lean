/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PrimeCyclicSumFree

open MathlibExt.NumberTheory MetaMathlibExt

example : ∃ S : Finset (ZMod 2), IsSumFreeSet (S : Set (ZMod 2)) ∧ S.card = 1 :=
  (isGreatest_sumFree_card_zmod 2 (by decide)).1

example (S : Finset (ZMod 7)) (hS : IsSumFreeSet (S : Set (ZMod 7))) : S.card ≤ 2 :=
  (isGreatest_sumFree_card_zmod 7 (by decide)).2 ⟨S, hS, rfl⟩

#print axioms isGreatest_sumFree_card_zmod
