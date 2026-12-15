/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Order.FixedPoints
public import Mathlib.Data.Fintype.Card

/-!
# Bounded iteration of antitone maps

In a finite partially ordered set with a bottom element, a monotone map reaches
its least fixed point by iterating from bottom. The first plateau occurs
strictly before the carrier cardinality. Applying this fact to the square of
an antitone map shows that its even and odd iterates eventually give a pair
bounding every fixed point of the square. No lattice operations are needed.
-/

public section

open Function

namespace Order

variable {α : Type*}

/-- Iteration of a monotone map from bottom reaches a fixed point in fewer
steps than the cardinality. This point is below every pre-fixed point, and
all later iterates from bottom agree with it. -/
theorem iterate_bot_stabilizes_of_fintype [PartialOrder α] [OrderBot α] [Fintype α]
    {f : α → α} (hf : Monotone f) :
    ∃ k < Fintype.card α, f (f^[k] ⊥) = f^[k] ⊥ ∧
      (∀ x, f x ≤ x → f^[k] ⊥ ≤ x) ∧ ∀ n ≥ k, f^[n] ⊥ = f^[k] ⊥ := by
  let seq (n : ℕ) := f^[n] (⊥ : α)
  have step (n : ℕ) : seq (n + 1) = f (seq n) := iterate_succ_apply' f n ⊥
  have chain (n : ℕ) : seq n ≤ seq (n + 1) := by
    induction n with
    | zero => exact bot_le
    | succ n ih =>
      calc
        seq (n + 1) = f (seq n) := step n
        _ ≤ f (seq (n + 1)) := hf ih
        _ = seq (n + 1 + 1) := (step (n + 1)).symm
  have increasing : Monotone seq := monotone_nat_of_le_succ chain
  have plateau : ∃ k < Fintype.card α, seq (k + 1) = seq k := by
    by_contra none
    let prefixRun (i : Fin (Fintype.card α + 1)) := seq i.val
    have distinct (i j : Fin (Fintype.card α + 1)) (h : i.val < j.val)
        (e : prefixRun i = prefixRun j) : False := by
      have hi := Nat.lt_of_lt_of_le h (Nat.le_of_lt_succ j.isLt)
      have nextLe := increasing (show i.val + 1 ≤ j.val from h)
      exact none ⟨i.val, hi, le_antisymm (nextLe.trans e.ge) (chain i.val)⟩
    have injective : Injective prefixRun := by
      intro i j e
      apply Fin.ext
      rcases Nat.lt_trichotomy i.val j.val with h | h | h
      · exact (distinct i j h e).elim
      · exact h
      · exact (distinct j i h e.symm).elim
    have count := Fintype.card_le_of_injective prefixRun injective
    rw [Fintype.card_fin] at count
    omega
  obtain ⟨k, hk, h⟩ := plateau
  have fixed : f (seq k) = seq k := (step k).symm.trans h
  refine ⟨k, hk, fixed, ?_, ?_⟩
  · intro x hx
    have bound (n : ℕ) : seq n ≤ x := by
      induction n with
      | zero => exact bot_le
      | succ n ih => exact (step n).le.trans ((hf ih).trans hx)
    exact bound k
  · have tailEq (j : ℕ) : seq (k + j) = seq k := by
      induction j with
      | zero => rfl
      | succ j ih => rw [show seq (k + (j + 1)) = f (seq (k + j)) from step _, ih, fixed]
    intro n hn
    have index : k + (n - k) = n := by omega
    exact (congrArg seq index).symm.trans (tailEq (n - k))

private theorem iterate_even_eq_square (f : α → α) (x : α) (n : ℕ) :
    f^[2 * n] x = (fun y ↦ f (f y))^[n] x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 + 2 * n by omega, iterate_add_apply, ih,
      iterate_succ_apply' (fun y ↦ f (f y)) n x]
    simp [iterate_succ_apply']

/-- The even and odd iterates of an antitone map starting at bottom settle to
an ordered pair within fewer rounds than the carrier cardinality. Each round
comprises two applications. The pair is exchanged by `f` and bounds every
fixed point of its square, without assuming a top element or a lattice. -/
theorem antitone_iterates_stabilize_of_fintype [PartialOrder α] [OrderBot α] [Fintype α]
    {f : α → α} (hf : Antitone f) :
    ∃ k < Fintype.card α, ∃ lo hi : α, f lo = hi ∧ f hi = lo ∧
      (∀ z, f (f z) = z → lo ≤ z ∧ z ≤ hi) ∧
      ∀ n ≥ k, f^[2 * n] ⊥ = lo ∧ f^[2 * n + 1] ⊥ = hi := by
  let square (x : α) := f (f x)
  have mono : Monotone square := fun _ _ h ↦ hf (hf h)
  obtain ⟨k, hk, fixed, least, stable⟩ := iterate_bot_stabilizes_of_fintype mono
  let lo := square^[k] (⊥ : α)
  refine ⟨k, hk, lo, f lo, rfl, fixed, ?_, ?_⟩
  · intro z hz
    have imageFixed : square (f z) = f z := congrArg f hz
    exact ⟨least z hz.le, hz ▸ hf (least (f z) imageFixed.le)⟩
  · intro n hn
    have even : f^[2 * n] ⊥ = lo := (iterate_even_eq_square f ⊥ n).trans (stable n hn)
    exact ⟨even, (iterate_succ_apply' f (2 * n) ⊥).trans (congrArg f even)⟩

end Order
