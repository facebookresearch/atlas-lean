/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.List.FinRange
import Mathlib.Tactic

/-! # A threshold for the first jointly profitable link coalition -/

@[expose] public section
namespace MathlibExt.GameTheory.DistanceTwoCoalition

/-- **Direct and distance-two contacts in a proposed coalition network.** The $n$ names
are labeled from zero. An undirected edge between distinct indices $i<j$ occupies bit
$j(j-1)/2+i$ of the mask, with the predecessor truncated to zero. Count incident edges
and distinct nonneighbors reachable via one intermediate name. Indirect contacts are
counted once no matter how many intermediate names work. No outside links exist.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 8.15, p. 169, asks about network
formation. The shared-link model with two-step benefits is defined here. -/
def contacts {n : ℕ} (mask : ℕ) (i : Fin n) : ℕ × ℕ :=
  let adj := fun a b : Fin n => let j := max a.val b.val
    decide (a≠b) && mask.testBit (j * (j - 1) / 2 + min a.val b.val)
  let vs := List.finRange n
  ((vs.filter (adj i)).length, (vs.filter fun j => decide (j≠i) && !adj i j &&
    vs.any (fun m => adj i m && adj m j)).length)

/-- **Sometimes four participants can profit together, but sometimes five are necessary.**
Starting empty, each direct link costs each endpoint $c>0$ net of its direct benefit;
each distinct contact exactly two steps away earns $s>c$. A coalition proposes any
simple undirected internal graph and must make every member strictly better off.
Neither two nor three members can do this. Four can exactly when $2c<s$; a square
then suffices. If $c<s≤2c$, a pentagon strictly benefits all five while every smaller
coalition fails. At the four-person boundary equality does not give a strict gain.
A solitary person has no contacts and cannot gain either.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 8.15, p. 169, concerns network
choices. The minimum sizes for a jointly profitable departure are proved here. -/
theorem threshold (c s : ℝ) (cost : 0 < c) (indirect : c < s) :
    let gain := fun {n : ℕ} (m : ℕ) (i : Fin n) =>
      s * ((contacts m i).2 : ℝ) - c * ((contacts m i).1 : ℝ)
    let viable := fun n (m : ℕ) => ∀ i : Fin n, 0<gain m i
    (¬viable 1 0) ∧ (¬ ∃ m : Fin 2, viable 2 m.val) ∧ (¬ ∃ m : Fin 8, viable 3 m.val) ∧
      ((∃ m : Fin 64, viable 4 m.val) ↔ 2 * c<s) ∧ viable 5 613 := by
  intro gain viable
  have isolated {n : ℕ} m (h : ∃ i : Fin n, (contacts m i).2=0) : ¬viable n m := by
    intro v; obtain ⟨i, e⟩ := h; have hpos := v i
    change 0<s * ((contacts m i).2 : ℝ) - c * ((contacts m i).1 : ℝ) at hpos
    rw [e, Nat.cast_zero, mul_zero, zero_sub] at hpos
    exact (not_lt_of_ge (mul_nonneg cost.le (Nat.cast_nonneg _))) (neg_pos.mp hpos)
  have two : ∀ m : Fin 2,∃ i : Fin 2, (contacts m.val i).2=0 := by decide +kernel
  have three : ∀ m : Fin 8,∃ i : Fin 3, (contacts m.val i).2=0 := by decide +kernel
  have four : ∀ m : Fin 64,∃ i : Fin 4, 2 * (contacts m.val i).2 ≤ (contacts m.val i).1 := by
    decide +kernel
  have sqr : ∀ i : Fin 4, contacts 45 i=(2, 1) := by decide +kernel
  have pent : ∀ i : Fin 5, contacts 613 i=(2, 2) := by decide +kernel
  refine ⟨isolated _ ⟨0, by decide⟩, ?_, ?_,⟨?_, ?_⟩, ?_⟩
  · rintro ⟨m, h⟩; exact isolated _ (two m) h
  · rintro ⟨m, h⟩; exact isolated _ (three m) h
  · rintro ⟨m, h⟩; obtain ⟨i, poor⟩ := four m; have pos := h i
    change 0<s * ((contacts m.val i).2 : ℝ) - c * ((contacts m.val i).1 : ℝ) at pos
    have le : (2 : ℝ) * (contacts m.val i).2 ≤ (contacts m.val i).1 := by exact_mod_cast poor
    by_contra! cut; nlinarith only [pos, mul_le_mul_of_nonneg_left le cost.le,
      mul_le_mul_of_nonneg_right cut (Nat.cast_nonneg (contacts m.val i).2)]
  · intro cut; refine ⟨45, ?_⟩; intro i; dsimp [gain]; rw [sqr]; norm_num; linarith
  · intro i; dsimp [gain]; rw [pent]; norm_num; linarith

end MathlibExt.GameTheory.DistanceTwoCoalition
