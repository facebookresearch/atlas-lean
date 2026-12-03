/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Foundations.Relation.HWellFounded
import Mathlib.Order.WellFounded

namespace CslibTest

open Cslib

-- The empty list and singletons are homogeneous even for the empty relation.
example : ([] : List Bool).Pairwise (fun _ _ => False) := List.Pairwise.nil
example : [false].Pairwise (fun _ _ => False) := List.pairwise_singleton _ _
example : ¬ [false, true].Pairwise (fun _ _ => False) := by simp

-- Later entries must be related to earlier entries, not the other way round.
example : ([3, 2, 1] : List ℕ).Pairwise (fun a b => b < a) := by decide
example : ¬ ([1, 2, 3] : List ℕ).Pairwise (fun a b => b < a) := by decide

-- With disequality, consecutive entries are related, but the endpoints are not.
example : [false, true].Pairwise (fun a b => b ≠ a) := by decide
example : [true, false].Pairwise (fun a b => b ≠ a) := by decide
example : ¬ [false, true, false].Pairwise (fun a b => b ≠ a) := by decide

private theorem no_decreasing_nats : ¬ ∃ f : ℕ → ℕ, ∀ i j, i < j → f j < f i := by
  rintro ⟨f, hf⟩
  have bound (n : ℕ) : f n + n ≤ f 0 := by
    induction n with
    | zero => simp
    | succ n ih =>
      have := hf n (n + 1) (Nat.lt_succ_self n)
      omega
  have := bound (f 0 + 1)
  omega

example : HWellFounded (α := ℕ) (· < ·) :=
  hWellFounded_iff_no_infinite_chain.mpr no_decreasing_nats

example : HWellFounded (α := ℕ) (· < ·) := hWellFounded_of_wellFounded Nat.lt_wfRel.wf

example : ¬ HWellFounded (α := ℕ) (· > ·) := fun h =>
  hWellFounded_iff_no_infinite_chain.mp h ⟨id, fun _ _ hij => hij⟩

example : ¬ HWellFounded (α := Bool) (· = ·) := fun h =>
  hWellFounded_iff_no_infinite_chain.mp h ⟨fun _ => false, fun _ _ _ => rfl⟩

-- Any three Booleans contain a repeated value, so the two-cycle in disequality
-- does not give an infinite homogeneous sequence.
example : HWellFounded (α := Bool) (· ≠ ·) := by
  apply hWellFounded_iff_no_infinite_chain.mpr
  rintro ⟨f, hf⟩
  have h01 := hf 0 1 (by decide)
  have h12 := hf 1 2 (by decide)
  have h02 := hf 0 2 (by decide)
  cases h0 : f 0 <;> cases h1 : f 1 <;> cases h2 : f 2 <;> simp_all

example : ¬ WellFounded (α := Bool) (· ≠ ·) := by
  intro h
  let f : ℕ → Bool := Nat.rec false (fun _ b => !b)
  have hf (n : ℕ) : f (n + 1) ≠ f n := by
    change (!f n) ≠ f n
    cases f n <;> decide
  exact (wellFounded_iff_isEmpty_descending_chain.mp h).false ⟨f, hf⟩

example : HWellFounded (fun _ _ : Empty => False) := by
  apply hWellFounded_iff_no_infinite_chain.mpr
  rintro ⟨f, _⟩
  exact (f 0).elim

-- The public induction principle visits only homogeneous one-entry extensions.
example (s : List Bool) (hs : s.Pairwise (fun _ _ => False)) : s.length ≤ 1 := by
  have h : HWellFounded (fun _ _ : Bool => False) :=
    hWellFounded_iff_no_infinite_chain.mpr fun ⟨_, hf⟩ => hf 0 1 (by decide)
  apply h.induction (P := fun t => t.length ≤ 1) ?_ hs
  intro t ht ih
  cases t with
  | nil => exact Nat.le_trans (Nat.zero_le _) (ih false (List.pairwise_singleton _ _))
  | cons b tail =>
    cases tail with
    | nil => exact Nat.le_refl 1
    | cons c tail => exact (List.pairwise_cons.mp ht).1 c (by simp) |>.elim

end CslibTest
