/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.PolynomialEncoding.StackUnaryLoop

/-!
# Adding a constant multiple of a generated count

A fixed number of read-only unary copies implements an affine label formula. The source and
scratch registers are restored on every copy. This is distinct from multiplying two growing
input counters, since the coefficient is fixed when the finite program is constructed.
-/

@[expose] public section

namespace Cslib.Complexity.PolynomialEncoding.StackWords

open Function MetaMathlibExt.TM2Program
open StackProgram.Code.Partial

variable {K : Type} [DecidableEq K]

/-- Add the source count `c` times to the destination, for a static coefficient `c`. -/
noncomputable def scaleAddUnary (a b tmp : K) : ℕ → Program K Unit
  | 0 => pure ()
  | c + 1 => bind (copy a b tmp) (fun _ => scaleAddUnary a b tmp c)

/-- Scaling and adding a unary count leaves the source and scratch unchanged and returns
exactly the expected destination count. -/
theorem scaleAddUnary_run (a b tmp : K) (hab : a ≠ b) (hat : a ≠ tmp) (hbt : b ≠ tmp)
    (c : ℕ) (S : Store K) (m n : ℕ) (ha : S a = cnt true m) (hb : S b = cnt true n)
    (ht : S tmp = []) :
    Works (scaleAddUnary a b tmp c) (c * (2 * m + 2) + 1) S
      (some ((), update S b (cnt true (c * m + n)))) := by
  induction c generalizing S n with
  | zero =>
    change Works (pure ()) (0 * (2 * m + 2) + 1) S
      (some ((), update S b (cnt true (0 * m + n))))
    simpa only [Nat.zero_mul, Nat.zero_add, ← hb, update_eq_self] using pure_run () S
  | succ c ih =>
    let T := update S b (cnt true (m + n))
    have h := addUnary_run a b tmp hab hat hbt S m n ha hb ht
    have ha' : T a = cnt true m := (update_of_ne hab _ _).trans ha
    have hb' : T b = cnt true (m + n) := update_self _ _ _
    have ht' : T tmp = [] := (update_of_ne hbt.symm _ _).trans ht
    have hNext := ih T (m + n) ha' hb' ht'
    have hPost : update T b (cnt true (c * m + (m + n))) =
        update S b (cnt true ((c + 1) * m + n)) := by
      simp only [T, update_idem, Nat.succ_mul, Nat.add_assoc]
    rw [hPost] at hNext
    have hBoth := bind_some (q := fun _ => scaleAddUnary a b tmp c) h hNext
    refine hBoth.mono ?_
    rw [Nat.succ_mul c (2 * m + 2)]
    exact le_of_eq (by ac_rfl)

end Cslib.Complexity.PolynomialEncoding.StackWords
