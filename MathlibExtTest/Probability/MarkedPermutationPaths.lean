/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.MarkedPermutationPaths
import Mathlib.Tactic.NormNum

/-! # Two marked ends in a uniform five-label permutation -/

open Finset Equiv
open MathlibExt.Probability.MarkedPermutationPaths
namespace MathlibExtTest.MarkedPermutationPaths

private abbrev V := Fin 5
private abbrev T := Perm V

-- Independently follow predecessors, stopping *before* counting a marked vertex. There
-- are only three unmarked vertices, so no path can have more than three edges.
private def trail (p : T) : ℕ → V → ℕ
  | 0, _ => 0
  | t + 1, v => if (p.symm v).val < 3 then 1 + trail p t (p.symm v) else 0

private def leftLen (p : T) := trail p 3 3
private def rightLen (p : T) := trail p 3 4
private def cyclic (p : T) := 3 - (leftLen p + rightLen p)
private def peak (p : T) := max (leftLen p) (rightLen p)
private def hist (f : T → ℕ) (s : ℕ) := (univ.filter (fun p ↦ f p = s)).card
private def vectors (a b c : ℕ) :=
  (univ.filter (fun p : T ↦ cyclic p = a ∧ leftLen p = b ∧ rightLen p = c)).card

example : Fintype.card T = 120 := by rw [Fintype.card_perm]; decide
example : mark 2 3 (3 : V) = some 0 ∧ mark 2 3 (4 : V) = some 1 := by decide +kernel
example : ∀ a b c : Fin 4, vectors a b c = if a.val + b.val + c.val = 3 then 12 else 0 := by
  decide +kernel
example : (hist cyclic 0, hist cyclic 1, hist cyclic 2, hist cyclic 3) = (48, 36, 24, 12) := by
  decide +kernel
example : (hist peak 0, hist peak 1, hist peak 2, hist peak 3) = (12, 36, 48, 24) := by
  decide +kernel

-- The ten fibers can also be checked at once with the structural theorem, independently
-- of the predecessor search. A balanced path split does not identify its two named ends.
example (w : Option (Fin 2) → ℕ) (hw : ∑ i, w i = 3) :
    Nat.card {p : T // sizes (r := 2) (m := 3) p = w} = 12 := by
  rw [uniform_fibers 2 3 w hw]; decide

-- Exactly one path has at least two edges in the 48 + 24 longest-path cases.
example : probability (fun p : T ↦ 0 ≤ sizes (r := 2) (m := 3) p none ∧
      longCount (r := 2) (m := 3) 2 p = 1) =
    72 / 120 := by
  rw [finite_atom 2 3 2 0 1]; norm_num [sum_range_succ, Nat.choose]

-- For the identity permutation every unmarked vertex is on its own uncut loop.
example : sizes (r := 2) (m := 3) (Equiv.refl V) none = 3 := by
  rw [cycle_census]; classical
  let e : {v : V // ∃ t : ℕ, 0 < t ∧ (Equiv.refl V)^[t] v = v ∧
      ∀ j < t, mark 2 3 ((Equiv.refl V)^[j] v) = none} ≃ {v : V // mark 2 3 v = none} :=
    Equiv.subtypeEquivRight (fun v ↦ by
      constructor
      · rintro ⟨t, ht, _, h⟩; exact h 0 ht
      · intro h; exact ⟨1, by decide, rfl, fun j hj ↦ by
          obtain rfl : j = 0 := by omega
          exact h⟩)
  rw [Nat.card_congr e, Nat.card_eq_fintype_card]
  change Fintype.card {v : V // mark 2 3 v = none} = 3
  rw [Fintype.card_subtype]; decide +kernel

end MathlibExtTest.MarkedPermutationPaths
