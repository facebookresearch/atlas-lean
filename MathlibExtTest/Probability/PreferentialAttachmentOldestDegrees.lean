/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.PreferentialAttachmentOldestDegrees
import Mathlib.Tactic.NormNum

/-! # Four-vertex preferential attachment: a full closing-position census -/

open Finset
open MathlibExt.Probability.PreferentialAttachmentOldestDegrees
open MathlibExt.GraphTheory.BarabasiAlbertWanted
namespace MathlibExtTest.PreferentialAttachmentOldestDegrees

-- Enumerate all gap histories without merging histories with equal closing sets.
private def tally : (n : ℕ) → (Finset ℕ → Bool) → ℕ
  | 0, p => if p ∅ then 1 else 0
  | n + 1, p => ∑ g : Fin (2 * n + 1), tally n (fun c ↦
      p (insert (2 * n + 1) (c.image (fun x ↦ if x < g.val then x else x + 1))))

private lemma exact_tally (n : ℕ) (p : Finset ℕ → Bool) :
    Nat.card {m : Diagram n // p (closingStubs m) = true} = tally n p := by
  induction n generalizing p with
  | zero =>
    let e : Diagram 0 := ⟨id, fun _ ↦ rfl, fun x ↦ by have h := x.2; simp at h⟩
    have ss : Subsingleton (Diagram 0) := ⟨fun a b ↦ by
      apply Subtype.ext; funext x; have h := x.2; simp at h⟩
    have empty (m : Diagram 0) : closingStubs m = ∅ := by simp [closingStubs]
    simp_rw [empty]; rw [tally]; cases h : p ∅
    · simp
    · simp; exact Fintype.card_eq_one_iff.mpr ⟨e, fun _ ↦ Subsingleton.elim ..⟩
  | succ n ih =>
    rw [insertion_census, tally]; apply sum_congr rfl; intro g _
    simp_rw [insert_closers]
    exact ih (fun c ↦ p (insert (2 * n + 1) (c.image (fun x ↦ if x < g.val then x else x + 1))))

private def seed (a : ℕ) := tally 4 (fun c ↦ decide (c.filter (· < a) = {a - 1}))
private def pair (a b : ℕ) := tally 4 (fun c ↦ decide (c.filter (· < b) = {a - 1, b - 1}))
private def shell (i j : ℕ) := tally 4 (fun c ↦ decide
  ((c.filter (· < 3)).card = i ∧ (c.filter (fun z ↦ 3 ≤ z ∧ z < 5)).card = j))

-- All 105 pairings: seed degree, the two cumulative degrees, and two disjoint windows.
example : tally 4 (fun _ ↦ true) = 105 := by decide +kernel
example : [2, 3, 4, 5].map seed = [15, 30, 36, 24] := by decide +kernel
example : [pair 2 4, pair 2 5, pair 2 6, pair 3 4, pair 3 5, pair 3 6,
    pair 4 5, pair 4 6, pair 5 6] = [3, 6, 6, 6, 12, 12, 18, 18, 24] := by decide +kernel
example : [shell 0 1, shell 0 2, shell 1 0, shell 1 1] = [42, 18, 18, 27] := by decide +kernel

-- Check the finite general theorem too: the first two total degrees are 4 and 6.
private def v (i : Fin 2) := 3 + 2 * i.val
example : probability (fun s : PASnapshot 1 4 ↦ ∀ i : Fin 2, oldest s (i.val + 1) = v i + 1) =
    6 / 35 := by
  rw [oldest_joint v (by intro i j h; unfold v; omega) 6 rfl (by decide) (by decide)]
  norm_num [Fin.prod_univ_two, v, pairings, Nat.descFactorial, prod_range_succ]

-- One chord always closes inside a cutoff beyond the two-stub pool. Substituting
-- this cutoff into the falling-factorial formula would instead give zero.
example : (∀ m : Diagram 1, (completed (snapshot m) 3).card = 1) ∧
    ((3 : ℕ).choose 2 : ℝ) * pairings 1 * (2 - 3 : ℕ).descFactorial (3 - 2) *
      pairings (1 + 1 - 3) / pairings 1 = 0 := by
  constructor
  · intro m
    rw [completed_snapshot]
    have census : ∀ a : Diagram 1, ((closingStubs a).filter (· < 3)).card = 1 := by decide +kernel
    exact census m
  · norm_num [pairings, Nat.descFactorial, prod_range_succ]

end MathlibExtTest.PreferentialAttachmentOldestDegrees
