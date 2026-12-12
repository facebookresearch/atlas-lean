/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.FactorisationProperties
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic.FieldSimp

/-!
# Abundancy outlaws from reduced denominators

## References

* W. G. Stanton and J. A. Holdener, [*Abundancy “Outlaws”*](https://cs.uwaterloo.ca/journals/JIS/VOL10/Holdener/holdener7.pdf),
  §2, Properties 2.2–2.3 and the following paragraph, p. 3.
-/

namespace MetaMathlibExt

open ArithmeticFunction

/-- **Denominator obstruction for an abundancy index.** Suppose the positive integer $n$ has
abundancy $a/b$, with $a,b$ coprime natural numbers and $b>0$. Then $b$ divides $n$ and
$a$ is at least the sum of the positive divisors of $b$.

Source: W. G. Stanton and J. A. Holdener, [*Abundancy “Outlaws”*](https://cs.uwaterloo.ca/journals/JIS/VOL10/Holdener/holdener7.pdf),
§2, Properties 2.2–2.3 and the following paragraph, p. 3. -/
public theorem abundancy_denominator_obstruction {a b n : ℕ} (hb : 0 < b) (hn : 0 < n)
    (hc : a.Coprime b) (h : n.abundancyIndex = (a : ℚ) / b) : b ∣ n ∧ sigma 1 b ≤ a := by
  have eqn : sigma 1 n * b = a * n := by
    rw [Nat.abundancyIndex, ← sigma_one_apply, div_eq_div_iff (by positivity) (by positivity)] at h
    exact_mod_cast h
  have hd : b ∣ n := hc.symm.dvd_of_dvd_mul_left (eqn ▸ dvd_mul_left _ _)
  have H := Nat.abundancyIndex_le_of_dvd hn.ne' hd
  rw [h, Nat.abundancyIndex, ← sigma_one_apply, div_le_div_iff_of_pos_right (by positivity)] at H
  exact ⟨hd,by exact_mod_cast H⟩

/-- **Which fractions $(k+1)/k$ occur as abundancy indices?** For every integer $k\ge2$,
there exists a positive integer of abundancy $(k+1)/k$ if and only if $k$ is prime.

Source: W. G. Stanton and J. A. Holdener, [*Abundancy “Outlaws”*](https://cs.uwaterloo.ca/journals/JIS/VOL10/Holdener/holdener7.pdf),
§2, Properties 2.2–2.3 and the following paragraph, p. 3. -/
public theorem succ_div_abundancy_iff_prime {k : ℕ} (hk : 2 ≤ k) :
    (∃ n : ℕ, 0 < n ∧ n.abundancyIndex = ((k + 1 : ℕ) : ℚ) / k) ↔ k.Prime := by
  constructor
  · rintro ⟨n,hn,he⟩
    have h := (abundancy_denominator_obstruction (by omega) hn (Nat.coprime_self_add_left.mpr
      (Nat.coprime_one_left k)) he).2
    rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self] at h
    have h₁ : 1 ≤ ∑ d ∈ k.properDivisors, d := by
      exact Finset.single_le_sum (f := id) (fun _ _ ↦ Nat.zero_le _) <|
        Nat.one_mem_properDivisors_iff_one_lt.mpr (by omega)
    exact Nat.sum_properDivisors_eq_one_iff_prime.mp (by omega)
  · intro hp
    refine ⟨k,by omega,?_⟩
    rw [Nat.abundancyIndex,Nat.sum_divisors_eq_sum_properDivisors_add_self,
      Nat.sum_properDivisors_eq_one_iff_prime.mpr hp, add_comm]

end MetaMathlibExt
