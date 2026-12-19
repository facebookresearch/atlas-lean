/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.ControlTheory.FiniteInputCompactness

open ControlTheory

private def copyInput : Cslib.FLTS Bool Bool := ⟨fun _ u => u⟩
private def bitAt (t : Nat) : Bool := decide (t % 2 = 1)
private def safeBit (t : Nat) (x : Bool) : Prop := x = bitAt t

-- Safe finite runs certify one infinite run tracking a time-dependent state requirement.
example : ∃ input : Nat → Bool, ∀ n, trajectory copyInput false input n = bitAt n := by
  apply (exists_safe_trajectory_iff copyInput safeBit false).mpr
  have every (k t : Nat) : CanStayThrough copyInput safeBit k t (bitAt t) := by
    induction k generalizing t with
    | zero => rfl
    | succ k ih => exact ⟨rfl, bitAt (t + 1), ih (t + 1)⟩
  exact fun k => every k 0

private def countdown : Cslib.FLTS (Option Nat) Nat :=
  ⟨fun x u => match x with | none => some u | some n => some (n - 1)⟩

private def safeCountdown (_ : Nat) (x : Option Nat) : Prop := x ≠ some 0

private theorem safePositiveCountdown (t left : Nat) (positive : 0 < left) :
    safeCountdown t (some left) := fun eq => by
  have zero := Option.some.inj eq
  omega

private theorem finiteCountdown (k t left : Nat) (ht : k < left) :
    CanStayThrough countdown safeCountdown k t (some left) := by
  induction k generalizing t left with
  | zero => exact safePositiveCountdown t left ht
  | succ k ih =>
    exact ⟨safePositiveCountdown t left (by omega), 0, ih (t + 1) (left - 1) (by omega)⟩

-- With infinitely many choices initially, arbitrarily long finite runs need not share a branch.
example : ∀ k, CanStayThrough countdown safeCountdown k 0 none := by
  have initial : safeCountdown 0 none := by simp [safeCountdown]
  intro k
  cases k with
  | zero => exact initial
  | succ k => exact ⟨initial, k + 1, finiteCountdown k 1 (k + 1) (Nat.lt_succ_self k)⟩

example : ¬ ∃ input : Nat → Nat, ∀ n, safeCountdown n (trajectory countdown none input n) := by
  rintro ⟨input, good⟩
  have remaining (n : Nat) : trajectory countdown none input (n + 1) = some (input 0 - n) := by
    induction n with
    | zero => rw [trajectory_succ, trajectory_zero]; rfl
    | succ n ih =>
      rw [trajectory_succ, ih]
      change some (input 0 - n - 1) = some (input 0 - (n + 1))
      rw [Nat.sub_sub]
  apply good (input 0 + 1)
  rw [remaining, Nat.sub_self]
