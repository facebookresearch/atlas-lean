/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Crypto.Hash.ComputationalUniversalHashing
import Mathlib.Tactic.NormNum

namespace Cslib.Crypto.UniversalHashing.Tests

open Cslib.Crypto.Framework (winProb negligibleAdv_zero NegligibleAdv)

private def hash (k : Bool) (m : List Bool) : Bool := k && m.headD false

private def valid (m : List Bool) : Prop := m ≠ []

private theorem fraction_eq_singleton {S : Type*} [Fintype S] [DecidableEq S] {s : Finset S}
    (a : S) (hs : s = {a}) : (s.card : ℝ) / Fintype.card S = 1 / Fintype.card S := by
  simp [hs]

-- The pair ([false], [true]) collides exactly at key false.
example : winProb (pairCollisionGame hash valid (fun _ : Unit => ([false], [true]))) = 1 / 2 := by
  classical
  rw [winProb_pairCollisionGame]
  trans (1 : ℝ) / Fintype.card (Bool × Unit)
  · refine fraction_eq_singleton (false, ()) ?_
    ext ⟨k, r⟩
    cases k <;> cases r <;> simp [hash, valid]
  · norm_num [Fintype.card_prod]

-- Now there are four equally likely outcomes. Only (key, coin) = (false, true) wins.
example : winProb (pairCollisionGame hash valid (fun r : Bool => ([false], [r]))) = 1 / 4 := by
  classical
  rw [winProb_pairCollisionGame]
  trans (1 : ℝ) / Fintype.card (Bool × Bool)
  · refine fraction_eq_singleton (false, true) ?_
    ext ⟨k, r⟩
    cases k <;> cases r <;> simp [hash, valid]
  · norm_num [Fintype.card_prod]

-- Equal digests do not rescue identical or invalid outputs, in either order.
example : winProb (pairCollisionGame hash valid (fun _ : Unit => ([false], [false]))) = 0 := by
  classical
  rw [winProb_pairCollisionGame]
  simp

example : winProb (pairCollisionGame hash valid (fun _ : Unit => ([], [false]))) = 0 := by
  classical
  rw [winProb_pairCollisionGame]
  simp [valid]

example : winProb (pairCollisionGame hash valid (fun _ : Unit => ([false], []))) = 0 := by
  classical
  rw [winProb_pairCollisionGame]
  simp [valid]

-- An invalid entry between the two witnesses does not disqualify their collision.
example : winProb (batchCollisionGame hash valid (fun _ : Unit => [[false], [], [true]])) = 1 / 2 := by
  classical
  rw [winProb_batchCollisionGame]
  trans (1 : ℝ) / Fintype.card (Bool × Unit)
  · refine fraction_eq_singleton (false, ()) ?_
    ext ⟨k, r⟩
    cases k <;> cases r <;> simp [hash, valid]
  · norm_num [Fintype.card_prod]

-- No two distinct valid messages in these three batches, even though the hash can agree.
example : winProb (batchCollisionGame hash valid (fun _ : Unit => [])) = 0 := by
  classical
  rw [winProb_batchCollisionGame]
  simp

example : winProb (batchCollisionGame hash valid (fun _ : Unit => [[false]])) = 0 := by
  classical
  rw [winProb_batchCollisionGame]
  simp

example : winProb (batchCollisionGame hash valid (fun _ : Unit => [[false], [], [false]])) = 0 := by
  classical
  rw [winProb_batchCollisionGame]
  simp [valid]

private theorem no_identity_collision (a b : List Bool) :
    ¬ (a ≠ b ∧ valid a ∧ valid b ∧ a = b) := fun h => h.1 h.2.2.2

-- Compute the zero winning count for every output of every algorithm when digests equal inputs.
example : ComputationallyUniversal (fun (_ : ℕ) (_ : Bool) (m : List Bool) => m)
    (fun _ => valid) := by
  classical
  rw [computationallyUniversal_iff]
  intro p A _
  apply negligibleAdv_zero.mono
  intro n
  rw [winProb_pairCollisionGame]
  simp [no_identity_collision]

example : MultiQuerySecure (fun (_ : ℕ) (_ : Bool) (m : List Bool) => m) (fun _ => valid) := by
  classical
  rw [multiQuerySecure_iff]
  intro p A _ _
  apply negligibleAdv_zero.mono
  intro n
  rw [winProb_batchCollisionGame]
  simp

-- Client: a computational universality hypothesis yields the usual eventual inverse-power bound.
example {H : ℕ → Bool → List Bool → Bool} {v : ℕ → List Bool → Prop}
    (h : ComputationallyUniversal H v) (p : Polynomial ℕ)
    (A : List Bool × List Bool → List Bool × List Bool)
    (hA : MetaMathlibExt.ComplexityTheory.IsPolyTime A) (c : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N,
      winProb (pairCollisionGame (H n) (v n)
        (fun r : Fin (p.eval n) → Bool => A (List.replicate n true, List.ofFn r))) ≤
      1 / (n : ℝ) ^ c :=
  ((computationallyUniversal_iff H v).mp h p A hA).eventually_le c

end Cslib.Crypto.UniversalHashing.Tests
