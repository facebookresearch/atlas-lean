/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Finset.Basic
import MathlibExt.NumberTheory.ArithmeticFunction.TotientSqrtLowerBound
import Mathlib.Tactic.Linarith

/-!
# Totient square equality and the positive integers with totient at most ten

## References

* P. L. Clark, [*Number Theory: A Contemporary Introduction*](https://web.archive.org/web/20210407160157id_/http://alpha.math.uga.edu/~pete/4400FULL2018.pdf),
  Chapter 9, Theorem 9.5 and the following paragraph, p. 124.
-/

namespace MetaMathlibExt

/-- **Totient square equality and the complete list of positive inputs with totient at most ten.**
For a positive integer $n$, Euler's totient satisfies $\varphi(n)^2=n$ exactly when $n=1$
or $n=4$. The positive integers $n$ with $\varphi(n)\le 10$ are precisely $1$ through $12$
and $14,15,16,18,20,22,24,30$.

Source: P. L. Clark, [*Number Theory: A Contemporary Introduction*](https://web.archive.org/web/20210407160157id_/http://alpha.math.uga.edu/~pete/4400FULL2018.pdf),
Theorem 9.5 and the following paragraph, p. 124. The equality cases and complete finite list
are derived here. -/
public theorem totient_square_eq_and_small_values (n : ℕ) (hn : 0 < n) :
    (n.totient ^ 2 = n ↔ n = 1 ∨ n = 4) ∧
      (n.totient ≤ 10 ↔ n ≤ 12 ∨ n ∈ ({14, 15, 16, 18, 20, 22, 24, 30} : Finset ℕ)) := by
  constructor
  · constructor
    · intro he
      let k := n.totient
      have hk : 0 < k := Nat.totient_pos.mpr hn
      have hs : k * k = n := by simpa only [sq] using he
      have ht : (k * k).totient = k := by rw [hs]
      rw [Nat.totient_mul_of_dvd (dvd_refl k)] at ht
      have h1 : k.totient = 1 := Nat.eq_of_mul_eq_mul_left hk (by simpa only [mul_one] using ht)
      rcases Nat.totient_eq_one_iff.mp h1 with h | h <;> rw [h] at hs <;> omega
    · rintro (rfl | rfl) <;> decide
  · have tab : ∀ i : Fin 201, 0 < i.val → (i.val.totient ≤ 10 ↔ i.val ≤ 12 ∨
        i.val ∈ ({14, 15, 16, 18, 20, 22, 24, 30} : Finset ℕ)) := by decide +kernel
    by_cases h : n ≤ 200
    · exact tab ⟨n, by omega⟩ hn
    · have h10 : ¬ n.totient ≤ 10 := by
        intro ht
        have hl := sqrt_half_le_totient n
        have hu : (n.totient : ℝ) ≤ 10 := by exact_mod_cast ht
        have hb := (Real.sqrt_le_left (by norm_num : (0 : ℝ) ≤ 10)).mp (hl.trans hu)
        have hn' : (200 : ℝ) < n := by exact_mod_cast Nat.lt_of_not_ge h
        linarith
      simp only [Finset.mem_insert, Finset.mem_singleton]; omega

end MetaMathlibExt
