/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Algorithms.Lean.Probability.PartialSuccessorChainCompletions
public meta import CSLibExt.Algorithms.Lean.Probability.PartialSuccessorChainCompletions

open ChainClose Equiv
private def e : Perm (Bool ⊕ Unit) := swap (.inl false) (.inr ())
#guard link e (swap true false) (.inr ()) == Sum.inl true
#guard link e (swap true false) (.inl false) == Sum.inr ()
#guard link e (swap true false) (.inl true) == Sum.inl false
example : Nat.card {f : Perm (Bool ⊕ Unit) // Fits e f}=2 := by
  rw [←Nat.card_congr (tables e),Nat.card_eq_fintype_card,Fintype.card_perm]; decide
