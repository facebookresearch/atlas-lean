/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ArithmeticFunction.CompletelyMultiplicative
public import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Fintype.Pigeonhole

/-!
# Values of periodic completely multiplicative functions

## References

* A. Hildebrand, *Introduction to Analytic Number Theory*, exercise 1.12.
-/

namespace ArithmeticFunction

/-- **Periodic completely multiplicative functions take torsion values.** If $f$ is completely
multiplicative with values in a field and has positive period $q$ on the positive integers,
then every nonzero value of $f$ is a root of unity. In fact $(f(n))^{q!}=1$ whenever $f(n)\ne0$.

Source: A. Hildebrand, *Introduction to Analytic Number Theory*, Math 531 lecture notes, version
2013.01.07, exercise 1.12, p. 40 (complex-valued case). The common factorial exponent follows here
by counting residues of powers. -/
public theorem IsCompletelyMultiplicative.pow_factorial_of_periodic {R : Type*} [Field R]
    {f : ArithmeticFunction R} (hf : f.IsCompletelyMultiplicative) {q : ℕ} (hq : 0 < q)
    (hper : ∀ a > 0, f (a + q) = f a) (n : ℕ) (hn : f n ≠ 0) : (f n) ^ q.factorial = 1 := by
  have hn₀ : 0 < n := Nat.pos_of_ne_zero fun h => hn (by simp [h])
  have h1 : f 1 = 1 := by
    have he := hf 1 n
    rw [one_mul] at he
    exact (mul_right_cancel₀ hn (show f 1 * f n = 1 * f n by simpa using he.symm))
  have hp (i : ℕ) : f (n^i) = (f n)^i := by
    induction i with
    | zero => simp [h1]
    | succ i ih => rw [pow_succ, hf, ih, pow_succ]
  have step (r : ℕ) (hr : 0 < r) (k : ℕ) : f (r+k*q) = f r := by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.succ_mul, ← Nat.add_assoc, hper _ (by omega), ih]
  have red (v : ℕ) (hv : 0 < v) : f v = f ((v-1)%q+1) := by
    have he := Nat.mod_add_div (v-1) q
    calc f v = f (((v-1)%q+1) + ((v-1)/q)*q) := by
           congr 1; rw [Nat.mul_comm ((v-1)/q)]; omega
         _ = _ := step _ (by omega) _
  let g (i : Fin (q+1)) : Fin q := ⟨(n^i.val-1)%q, Nat.mod_lt _ hq⟩
  obtain ⟨i,j, hij, he⟩ := Fintype.exists_ne_map_eq_of_card_lt g (by simp)
  have heq : (f n)^i.val = (f n)^j.val := by
    have hrem := congrArg Fin.val he
    rw [← hp, ← hp, red _ (pow_pos hn₀ _), red (n^j.val) (pow_pos hn₀ _)]
    exact congrArg (fun a : ℕ => f (a+1)) hrem
  have finish (i j : ℕ) (hlt : i<j) (hj : j ≤ q) (hij : (f n)^i = (f n)^j) :
      (f n)^q.factorial = 1 := by
    have he : (f n)^(j-i) = 1 := by
      apply mul_left_cancel₀ (pow_ne_zero i hn)
      rw [← pow_add, Nat.add_sub_of_le hlt.le, mul_one, hij]
    obtain ⟨u, hu⟩ := Nat.dvd_factorial (by omega : 0 < j-i) (by omega : j-i ≤ q)
    rw [hu, pow_mul, he, one_pow]
  rcases lt_or_gt_of_ne (show i.val ≠ j.val from fun h => hij (Fin.ext h)) with h | h
  · exact finish _ _ h (by omega) heq
  · exact finish _ _ h (by omega) heq.symm

end ArithmeticFunction
