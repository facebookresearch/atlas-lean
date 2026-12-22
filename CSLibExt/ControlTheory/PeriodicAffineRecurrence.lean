/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.ControlTheory.DiscreteTimeSystem
public import Mathlib.Algebra.Group.Hom.Basic

/-!
# Periodic affine recurrences

For a recurrence with periodic additive state maps and forcing, a run repeats
from its start exactly when the state returns after one period. Over an additive
commutative group, periodic initial states solve one additive equation: the
identity minus the homogeneous period map sends the initial state to the
forced response from zero. If there is a solution, all solutions are its
translates by vectors fixed by the homogeneous period map.
-/

public section

namespace ControlTheory

variable {X : Type*}

/-- The affine run with `n` steps from initial state `x`. -/
@[expose] def periodicAffineRun [AddCommMonoid X] (A : ℕ → X →+ X) (b : ℕ → X) (x : X) : ℕ → X
  | 0 => x
  | n + 1 => A n (periodicAffineRun A b x n) + b n

/-- Translating an initial state adds the homogeneous response of the translation. -/
theorem periodicAffineRun_add_initial [AddCommMonoid X] (A : ℕ → X →+ X) (b : ℕ → X)
    (x z : X) (n : ℕ) :
    periodicAffineRun A b (x + z) n =
      periodicAffineRun A b x n + periodicAffineRun A (fun _ ↦ 0) z n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [periodicAffineRun, ih, map_add, add_zero]
    exact add_right_comm _ _ _

/-- The homogeneous response over a period, as an additive map on starting states. -/
@[expose] def affinePeriodMap [AddCommMonoid X] (A : ℕ → X →+ X) (p : ℕ) : X →+ X where
  toFun x := periodicAffineRun A (fun _ ↦ 0) x p
  map_zero' := by
    induction p with
    | zero => rfl
    | succ n ih => simp only [periodicAffineRun, ih, map_zero, add_zero]
  map_add' x z := periodicAffineRun_add_initial A (fun _ ↦ 0) x z p

/-- Periodic coefficients make a return at time `p` sufficient for repetition at all times. -/
theorem periodicAffineRun_periodic_iff_return [AddCommMonoid X] (A : ℕ → X →+ X) (b : ℕ → X)
    (p : ℕ) (hA : ∀ n, A (n + p) = A n) (hb : ∀ n, b (n + p) = b n) (x : X) :
    (∀ n, periodicAffineRun A b x (n + p) = periodicAffineRun A b x n) ↔
      periodicAffineRun A b x p = x := by
  constructor
  · intro h
    simpa only [Nat.zero_add, periodicAffineRun] using h 0
  · intro h n
    induction n with
    | zero => simpa only [Nat.zero_add, periodicAffineRun] using h
    | succ n ih =>
      rw [show n + 1 + p = n + p + 1 by omega]
      simp only [periodicAffineRun, hA n, hb n, ih]

variable [AddCommGroup X]

/-- The identity minus the homogeneous period map. -/
@[expose] def affinePeriodDefect (A : ℕ → X →+ X) (p : ℕ) : X →+ X where
  toFun x := x - affinePeriodMap A p x
  map_zero' := by simp
  map_add' x z := by simp only [map_add, sub_add_sub_comm]

/-- The period equation has the forced response from zero on its right-hand side. -/
theorem periodicAffineRun_periodic_iff_defect (A : ℕ → X →+ X) (b : ℕ → X)
    (p : ℕ) (hA : ∀ n, A (n + p) = A n) (hb : ∀ n, b (n + p) = b n) (x : X) :
    (∀ n, periodicAffineRun A b x (n + p) = periodicAffineRun A b x n) ↔
      affinePeriodDefect A p x = periodicAffineRun A b 0 p := by
  rw [periodicAffineRun_periodic_iff_return A b p hA hb x]
  have step := periodicAffineRun_add_initial A b 0 x p
  rw [zero_add] at step
  rw [step, add_comm (periodicAffineRun A b 0 p)]
  change (periodicAffineRun A (fun _ ↦ 0) x p + periodicAffineRun A b 0 p = x) ↔
    x - periodicAffineRun A (fun _ ↦ 0) x p = periodicAffineRun A b 0 p
  rw [sub_eq_iff_eq_add, add_comm (periodicAffineRun A b 0 p)]
  exact eq_comm

/-- A periodic start exists exactly when the forced response lies in the range of the defect. -/
theorem exists_periodicAffineRun_iff (A : ℕ → X →+ X) (b : ℕ → X)
    (p : ℕ) (hA : ∀ n, A (n + p) = A n) (hb : ∀ n, b (n + p) = b n) :
    (∃ x, ∀ n, periodicAffineRun A b x (n + p) = periodicAffineRun A b x n) ↔
      ∃ x, affinePeriodDefect A p x = periodicAffineRun A b 0 p :=
  exists_congr (periodicAffineRun_periodic_iff_defect A b p hA hb)

/-- Translating a periodic start by `z` gives another periodic start exactly
when `z` is fixed by the homogeneous period map. Every candidate start is
such a translate, with `z` its difference from the given periodic start. -/
theorem periodicAffineRun_add_periodic_iff (A : ℕ → X →+ X) (b : ℕ → X)
    (p : ℕ) (hA : ∀ n, A (n + p) = A n) (hb : ∀ n, b (n + p) = b n)
    {x : X} (hx : ∀ n, periodicAffineRun A b x (n + p) = periodicAffineRun A b x n) (z : X) :
    (∀ n, periodicAffineRun A b (x + z) (n + p) = periodicAffineRun A b (x + z) n) ↔
      affinePeriodMap A p z = z := by
  have hx' := (periodicAffineRun_periodic_iff_defect A b p hA hb x).mp hx
  rw [periodicAffineRun_periodic_iff_defect A b p hA hb, map_add, ← hx']
  constructor
  · intro h
    have zero : affinePeriodDefect A p z = 0 := add_left_cancel (h.trans (add_zero _).symm)
    exact (sub_eq_zero.mp zero).symm
  · intro h
    change affinePeriodDefect A p x + (z - affinePeriodMap A p z) = affinePeriodDefect A p x
    rw [h, sub_self, add_zero]

end ControlTheory
