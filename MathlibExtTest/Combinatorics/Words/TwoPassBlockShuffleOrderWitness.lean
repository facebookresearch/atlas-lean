/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.Words.TwoPassBlockShuffleOrderWitness
public meta import MathlibExt.Combinatorics.Words.TwoPassBlockShuffleOrderWitness

import Mathlib.Tactic
open BlockPass
private def p (i : Fin 3) := decide (i.val=2)
private def q (i : Fin 3) := decide (i.val=1)
-- The two crossing blocks have a binary witness, not merely different named permutations.
example : ¬∀ w : Fin 3 → Bool,∀ e f : Equiv.Perm (Fin 3),within p e → within q f →
    ∃ u v : Equiv.Perm (Fin 3),within q u ∧ within p v ∧ ∀ i,w (e (f i))=w (u (v i)) := by
  intro yes; have h:=(commute p q).2.1 yes 0 1 2 (by decide) (by decide); revert h; decide
-- This tag wants a destination in the empty intersection of its source and receiving blocks.
example : ¬∃ e f : Equiv.Perm (Fin 3),within p e ∧ within q f ∧ ∀ _j : Unit,f (e 2)=1 := by
  intro h; have cap := (route p q (fun _ : Unit => 2) (fun _ => 1) (by decide) (by decide)).1 h
  have fail := cap true true; revert fail; decide
