/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Perm
import Mathlib.Order.Minimal
import MathlibExt.Combinatorics.Enumerative.PegReversals

/-! # Examples of peg patterns, monotone inflations and bounded oriented sorting -/

open ReversalPattern

private def inc (n : ℕ) : Equiv.Perm (Fin n) := Equiv.refl _
private def down : Equiv.Perm (Fin 2) := Equiv.swap 0 1
private def single (d : SignType) : Peg := ⟨1, inc 1, fun _ => d⟩
private def pair (σ : Equiv.Perm (Fin 2)) (a b : SignType) : Peg := ⟨2, σ, ![a, b]⟩
private def three (s : Fin 3 → SignType) : Peg := ⟨3, inc 3, s⟩

example : single 0 ≤ single (-1) ∧ ¬ single (-1) ≤ single 0 := by decide
example : three ![1, 0, 1] ≤ three ![1, -1, 1] ∧ ¬ three ![1, 1, 1] ≤ three ![1, -1, 1] := by
  decide
example : (pair down 1 0).Clean ∧ ¬ (pair down 0 0).Clean := by decide
example : (pair (inc 2) (-1) 0).Clean ∧ ¬ (pair (inc 2) 1 0).Clean := by decide

-- A dot can be empty or a singleton, but not a longer monotone block.
example : (single 0).InGrid (inc 0) ∧ (single 0).InGrid (inc 1) ∧ ¬ (single 0).InGrid down := by
  decide
example : (single (-1)).InGrid down ∧ ¬ (single 1).InGrid down ∧ (single 1).InGrid (inc 2) ∧
    ¬ (single (-1)).InGrid (inc 2) := by decide
example : (pair down 0 1).InGrid (inc 3) := by decide

-- The two nonempty blocks have value intervals {3,4} and {1,2}, in this order.
private def fourThreeOneTwo : Equiv.Perm (Fin 4) :=
  ⟨![3, 2, 0, 1], ![2, 3, 1, 0], by decide, by decide⟩
example : (pair down (-1) 1).InGrid fourThreeOneTwo := by decide

-- Empty intervals pad a path; a one-entry reversal changes an actual sign.
example : (dots (inc 0)).InBall .initial 1 ∧ (single 0).InBall .interval 0 := by decide
example : ¬ (single (-1)).InBall .initial 0 ∧ (single (-1)).InBall .initial 1 := by decide
example : ¬ (pair (inc 2) (-1) (-1)).InBall .interval 1 ∧
    (pair (inc 2) (-1) (-1)).InBall .interval 2 := by decide +kernel
example : ¬ (pair down 1 0).InBall .interval 1 ∧ ¬ (pair down 0 1).InBall .interval 1 ∧
    pair down 1 0 ≤ pair down 1 1 ∧ ¬ pair down 1 1 ≤ pair down 1 0 := by decide +kernel
example : ¬ (pair down 1 1).InBall .interval 2 ∧ (pair down 1 1).InBall .interval 3 := by
  decide +kernel

private def lastTwo : Equiv.Perm (Fin 3) := Equiv.swap 1 2
-- The descending pair and the plus/minus pair exist, but at different positions.
example : ¬ pair down 1 (-1) ≤ (⟨3, lastTwo, ![1, -1, 0]⟩ : Peg) := by decide
-- The radius-one interval generator allows a descending middle block; the prefix generator
-- can only put that descending block first.
example : (three ![1, -1, 1]).InGrid lastTwo ∧ ¬ (pair (inc 2) (-1) 1).InGrid lastTwo := by
  decide +kernel
example : (dots lastTwo).InBall .interval 1 ∧ ¬ (dots lastTwo).InBall .initial 1 := by
  decide +kernel
example : (dots down).InBall .interval 1 :=
  inBall_of_hasPattern (σ := lastTwo) (by decide +kernel) (by decide)

-- The two size-two and two size-three exceptional examples, with exact prefix distances.
private def thetaThree : Peg :=
  ⟨3, ⟨![2, 0, 1], ![1, 2, 0], by decide, by decide⟩, ![0, -1, 0]⟩
private def lambdaThree : Peg :=
  ⟨3, ⟨![1, 2, 0], ![2, 0, 1], by decide, by decide⟩, ![-1, 0, 0]⟩
example : ¬ (pair down 0 1).InBall .initial 1 ∧ (pair down 0 1).InBall .initial 2 ∧
    ¬ (pair down 1 0).InBall .initial 1 ∧ (pair down 1 0).InBall .initial 2 := by decide +kernel
example : thetaThree.Clean ∧ ¬ thetaThree.InBall .initial 2 ∧ thetaThree.InBall .initial 3 := by
  decide +kernel
example : lambdaThree.Clean ∧ ¬ lambdaThree.InBall .initial 2 ∧ lambdaThree.InBall .initial 3 := by
  decide +kernel

-- With minimality taken in the clean compact subposet, the all-dot 2413 is a further
-- minimal exclusion at radius one for BOTH move sets. The finite check below tests all
-- shorter ranks, not merely the one-entry deletions (clean pegs need not be hereditary).
private def twoFourOneThree : Equiv.Perm (Fin 4) :=
  ⟨![1, 3, 0, 2], ![2, 0, 3, 1], by decide, by decide⟩

example : ¬ (pair down (-1) 1).InGrid twoFourOneThree := by decide +kernel

set_option maxRecDepth 8192 in
private theorem clean_dotted_lower {n : ℕ} (hn : n ≤ 4) :
    ∀ σ : Equiv.Perm (Fin n), (dots σ).Clean → dots σ ≤ dots twoFourOneThree →
      n ≤ 1 ∨ dots twoFourOneThree ≤ dots σ := by
  have h : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem tiny_ball (kind : MoveKind) {n : ℕ} (hn : n ≤ 1) :
    ∀ σ : Equiv.Perm (Fin n), (dots σ).InBall kind 1 := by
  have h : n = 0 ∨ n = 1 := by omega
  rcases h with rfl | rfl <;> cases kind <;> decide +kernel

example (kind : MoveKind) :
    Minimal (fun q : Peg => q.Clean ∧ ¬ q.InBall kind 1) (dots twoFourOneThree) := by
  refine ⟨⟨by decide, ?_⟩, ?_⟩
  · cases kind <;> decide +kernel
  · intro q h₁ h₂
    have hq : q.Clean ∧ ¬ q.InBall kind 1 := by assumption
    have hle : q ≤ dots twoFourOneThree := by assumption
    obtain ⟨n, σ, s⟩ := q
    obtain ⟨e, he, hv, hs⟩ := hle
    have hmono : StrictMono e := fun _ _ hij => he _ _ hij
    let positions : Fin n → Fin 4 := e
    have hinj : Function.Injective positions := hmono.injective
    have hn : n ≤ 4 := calc
      n = Fintype.card (Fin n) := (Fintype.card_fin n).symm
      _ ≤ Fintype.card (Fin 4) := Fintype.card_le_of_injective positions hinj
      _ = 4 := Fintype.card_fin 4
    have hz : s = fun _ => 0 := funext fun i => (hs i).elim id id
    subst s
    have hpat : dots σ ≤ dots twoFourOneThree := ⟨e, he, hv, fun _ => Or.inl rfl⟩
    rcases clean_dotted_lower hn σ hq.1 hpat with ht | h
    · exact (hq.2 (tiny_ball kind ht σ)).elim
    · exact h
