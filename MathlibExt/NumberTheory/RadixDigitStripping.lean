/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.Ring

/-!
# Iterating a last-digit divisibility test

## References

* K. Conrad, *A “universal” divisibility test*, Theorem 1.
-/

namespace Int

/-- **Divisibility after stripping digits.** Let $m$ be a nonnegative integer and let
$B,c$ be integers with $Bc\equiv 1\pmod{m}$ (equality if $m=0$).
For each integer $n$, take its Euclidean quotient $q$ and remainder $r$ on division by $B$,
with $0\le r<|B|$ if $B\ne 0$, and $q=0$, $r=n$ if $B=0$. Set $T(n)=q+cr$.
For every integer $x$ and every nonnegative integer $k$, $m$ divides $x$ if and only if
$m$ divides the result of applying $T$ to $x$ exactly $k$ times.

Source: K. Conrad, [*A “universal” divisibility test*](https://kconrad.math.uconn.edu/blurbs/ugradnumthy/universaldivtest.pdf), Theorem 1 and Example 2, p. 1 (decimal radix). The signed, iterated arbitrary-radix form is derived here. -/
public theorem dvd_iff_iterate_strip_digit (m : ℕ) (B c : ℤ) (hc : (B : ZMod m) * c = 1)
    (k : ℕ) (x : ℤ) : (m : ℤ) ∣ x ↔ (m : ℤ) ∣ (fun n : ℤ => n / B + c * (n % B))^[k] x := by
  let T (n : ℤ) := n / B + c * (n % B)
  have step (n : ℤ) : (m : ℤ) ∣ n ↔ (m : ℤ) ∣ T n := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have he : (n : ZMod m) = (B : ZMod m) * (n / B : ℤ) + (n % B : ℤ) := by
      simpa only [Int.cast_mul, Int.cast_add] using
        congrArg (fun t : ℤ => (t : ZMod m)) (Int.mul_ediv_add_emod n B).symm
    have hT : ((T n : ℤ) : ZMod m) = (c : ZMod m) * n := by
      change ((n / B + c * (n % B) : ℤ) : ZMod m) = _
      push_cast; conv_rhs => rw [he]
      rw [mul_add, ← mul_assoc, mul_comm (c : ZMod m) B, hc, one_mul]
    rw [hT]
    refine ⟨fun h => by rw [h, mul_zero], fun h => ?_⟩
    simpa only [← mul_assoc, hc, one_mul, mul_zero] using congrArg ((B : ZMod m) * ·) h
  change _ ↔ _ ∣ T^[k] x
  induction k generalizing x with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply]; exact (step x).trans (ih _)

end Int
