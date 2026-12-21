/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.CayleyTreeAdditiveMergers
import Mathlib.Tactic.NormNum

/-! # Revealing the three edges of a four-label tree -/

open Finset
open MathlibExt.Probability.CayleyTreeAdditiveMergers
namespace MathlibExtTest.CayleyTreeAdditiveMergers

private abbrev V := Fin 4
private abbrev E := V × V
private abbrev Code := Fin 3 → E
private def es := (univ : Finset E).filter (fun e ↦ e.1 < e.2)

-- Canonical endpoint pairs prevent counting either orientation as a second edge.
-- Merge the labels of the two components; labels are compared only for equality.
private def join (c : V → V) (e : E) (x : V) :=
  if c x = c e.2 then c e.1 else c x

private def states (z : Code) : ℕ → V → V
  | 0 => id
  | k + 1 => join (states z k) (z ⟨k % 3, Nat.mod_lt _ (by decide)⟩)

-- Three successive distinct-block joins give exactly a spanning tree with an order.
private def histories := (univ : Finset Code).filter (fun z ↦
  ∀ i, z i ∈ es ∧ states z i.val (z i).1 ≠ states z i.val (z i).2)

private def rank (z : Code) := if states z 1 0 = states z 1 1 then 1 else
  if states z 2 0 = states z 2 1 then 2 else 3
private def atRank (k : ℕ) := (histories.filter (fun z ↦ rank z = k)).card
private def after01 (x y : V) := (histories.filter (fun z ↦ z 0 = (0, 1) ∧
  states z 2 x = states z 2 y ∧ states z 1 x ≠ states z 1 y)).card
private def balanced (z : Code) := ∀ x, (univ.filter (fun y ↦ states z 2 x = states z 2 y)).card = 2
private instance instDecidableBalanced (z : Code) : Decidable (balanced z) := by
  unfold balanced; infer_instance

example : es.card = 6 := by decide
example : histories.card = 96 := by decide +kernel
example : (atRank 1, atRank 2, atRank 3) = (16, 28, 52) := by decide +kernel
example : (after01 0 2, after01 0 3, after01 2 3) = (6, 6, 4) := by decide +kernel
example : (histories.filter balanced).card = 24 := by decide +kernel

-- Independently evaluate the production joint law after two reveals. Distance one
-- accounts for 32 histories and distance two for 12; their sum is 16 + 28.
example : probability (fun h : History 4 ↦ (tree h).val.dist 0 1 = 1 ∧
    (forest h 2).Reachable 0 1) = 32 / 96 := by
  rw [distance_and_connection (by decide) (by decide) (by decide) (by decide)]
  norm_num [Nat.descFactorial]

example : probability (fun h : History 4 ↦ (tree h).val.dist 0 1 = 2 ∧
    (forest h 2).Reachable 0 1) = 12 / 96 := by
  rw [distance_and_connection (by decide) (by decide) (by decide) (by decide)]
  norm_num [Nat.descFactorial]

-- For the specified balanced partition 01 | 23 there are eight histories. The three
-- different balanced partitions therefore account for the 24 balanced outcomes.
private def halves (i : V) : Bool := decide (2 ≤ i.val)
example : probability (fun h : History 4 ↦ ∀ x y,
    (forest h 2).Reachable x y ↔ halves x = halves y) = 8 / 96 := by
  have onto : Function.Surjective halves := by
    intro b; cases b with
    | false => exact ⟨0, rfl⟩
    | true => exact ⟨2, rfl⟩
  have z := partition_law (by decide : 2 ≤ 4) halves onto
  have sizes (b : Bool) : Fintype.card {i : V // halves i = b} = 2 := by
    cases b <;> decide
  simpa only [Fintype.card_bool, Nat.reduceSub, sizes, pow_one, Fintype.prod_bool,
    Nat.cast_ofNat] using z.trans (by norm_num [sizes, Nat.choose, Fintype.prod_bool])

end MathlibExtTest.CayleyTreeAdditiveMergers
