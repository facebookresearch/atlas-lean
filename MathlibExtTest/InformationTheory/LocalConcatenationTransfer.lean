/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all MathlibExt.InformationTheory.LocalConcatenationTransfer
import CSLibExt.Coding.Hadamard
import Mathlib.Tactic

/-! # Inner distance, adaptive costs and ties in concatenated local decoding -/

namespace MathlibExt.InformationTheory.LocalConcatenationTransferTest
open LocalConcatenationTransfer Finset Cslib.CodingTheory.Hadamard

-- Apply the transfer with an actual binary Hadamard inner code on m+1 bits, not an assumed
-- numerical distance. Only the outer local decoder is supplied. ZMod 2 is the binary alphabet.
example {I X R : Type*} [Fintype I] [Nonempty I] [Fintype R] (m q : ℕ)
    (C : (X → Bool) → I → Fin (m+1) → ZMod 2)
    (D : X → R → Tree I (Fin (m+1) → ZMod 2) Bool) (h : Local C D (1/12) q) :
    Local (fun f ↦ concat encode (C f)) (fun x r ↦ (D x r).simulate (nearest encode))
      (1/48) (q * 2 ^ (m+1)) := by
  have hd (a b : Fin (m+1) → ZMod 2) (hab : a ≠ b) : (1/2 : ℝ) ≤ rel (encode a) (encode b) := by
    rw [rel, hammingDist_encode hab, card_positions]; simp; rw [pow_succ]; field_simp
    exact le_rfl
  have ht := transfer C D h encode (by norm_num : (0 : ℝ) < 1/2) hd
  norm_num [card_positions] at ht ⊢; exact ht

-- An outer decoder branches on its first response and may read a different block next.
private def branch : Tree Bool Bool Bool := .ask false fun b ↦
  if b then .ask true Tree.ret else .ret false
private def rep (b : Bool) (_ : Fin 3) := b
private theorem nearest_rep (b : Bool) : nearest rep (rep b) = b := by
  have hm := (exists_min_image univ (fun z ↦ hammingDist (rep b) (rep z))
    (univ_nonempty (α := Bool))).choose_spec.2 b (mem_univ _)
  change hammingDist (rep b) (rep (nearest rep (rep b))) ≤ hammingDist (rep b) (rep b) at hm
  rw [hammingDist_self, Nat.le_zero] at hm
  exact (congrFun (hammingDist_eq_zero.mp hm) (0 : Fin 3)).symm

-- The cost changes from three to six actual reads on two different received arrays.
example : (branch.simulate (nearest rep)).run (fun _ ↦ false) = (false,3) ∧
    (branch.simulate (nearest rep)).run (fun u ↦ !u.1) = (false,6) := by
  have h (b : Bool) : nearest rep (fun _ ↦ b) = b := nearest_rep b
  simp [Tree.simulate_run, branch, Tree.run, h]

-- Two-bit repetition has a midpoint. Whichever symbol the fixed tie rule returns, sending
-- the other one corrupts exactly half the positions and produces one bad outer symbol.
example : let inner (b : Bool) (_ : Fin 2) := b
    let y (j : Fin 2) := decide (j = 0)
    let a := nearest inner y
    a ≠ !a ∧ rel (inner (!a)) y = 1/2 := by
  intro inner y a; cases h : a <;> norm_num [rel, hammingDist, inner, y, Finset.card_filter,
    Fin.sum_univ_two]

end MathlibExt.InformationTheory.LocalConcatenationTransferTest
