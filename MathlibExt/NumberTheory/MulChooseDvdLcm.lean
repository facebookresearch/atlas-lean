/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Nat.Choose.Factorization

/-!
# Divisibility of j * choose i j by lcm(1, …, n)

For `1 ≤ j ≤ i ≤ n`, `j * choose i j` divides `lcm (1, …, n)`. For each prime `p`, Kummer's
theorem bounds the `p`-adic valuation of `choose i j` by the number of carries, and together with
the valuation of `j` the total is at most `log_p i`, while `p ^ (log_p i)` divides the lcm. This is
the divisibility used in Nair's lower bound for `lcm (1, …, n)`.

## Main results

* `Nat.mul_choose_dvd_lcm_Icc`
-/

@[expose] public section

open Finset Nat

private lemma factorization_mul_choose_le_log (i j : ℕ) (hj : 1 ≤ j) (hij : j ≤ i)
    (p : ℕ) (hp : Nat.Prime p) :
    (j * Nat.choose i j).factorization p ≤ Nat.log p i := by
  by_cases hjC : j * Nat.choose i j = 0
  · simp [hjC]
  have hi_pos : 0 < i := by omega
  have hi_ne : i ≠ 0 := by omega
  have hj_ne : j ≠ 0 := by omega
  have hj_pos : 0 < j := by omega
  have hchoose_ne : Nat.choose i j ≠ 0 :=
    Nat.pos_iff_ne_zero.mp (Nat.choose_pos hij)
  rw [Nat.factorization_mul hj_ne hchoose_ne, Finsupp.coe_add, Pi.add_apply]
  set b := Nat.log p i + 1
  have hib : Nat.log p i < b := Nat.lt_add_one _
  have hjb : j < p ^ b := calc
    j ≤ i := hij
    _ < p ^ b := Nat.lt_pow_succ_log_self hp.one_lt i
  have hchoose_fact : (Nat.choose i j).factorization p =
      ((Ico 1 b).filter fun k => p ^ k ≤ j % p ^ k + (i - j) % p ^ k).card :=
    Nat.factorization_choose hp hij hib
  have hj_fact : j.factorization p =
      ((Ico 1 b).filter fun k => p ^ k ∣ j).card :=
    Nat.factorization_eq_card_pow_dvd_of_lt hp hj_pos hjb
  rw [hj_fact, hchoose_fact]
  have hdisj : Disjoint
      ((Ico 1 b).filter fun k => p ^ k ∣ j)
      ((Ico 1 b).filter fun k => p ^ k ≤ j % p ^ k + (i - j) % p ^ k) := by
    simp only [Finset.disjoint_filter]
    intro k _ hpk_dvd hle
    have h0 : j % p ^ k = 0 := Nat.dvd_iff_mod_eq_zero.mp hpk_dvd
    rw [h0, zero_add] at hle
    exact absurd hle (not_le.mpr (Nat.mod_lt _ (pow_pos hp.pos k)))
  rw [← Finset.card_union_of_disjoint hdisj, Finset.filter_union_right]
  have := (Ico 1 b).card_filter_le
    fun x => p ^ x ∣ j ∨ p ^ x ≤ j % p ^ x + (i - j) % p ^ x
  rwa [Nat.card_Ico] at this

namespace Nat

/-- If `1 ≤ j ≤ i ≤ n`, then `j * Nat.choose i j ∣ (Finset.Icc 1 n).lcm id`. -/
theorem mul_choose_dvd_lcm_Icc (i j n : ℕ) (hj : 1 ≤ j) (hij : j ≤ i) (hin : i ≤ n) :
    j * Nat.choose i j ∣ (Finset.Icc 1 n).lcm id := by
  rw [Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p k hp hpk
  have hi_ne : i ≠ 0 := by omega
  have hjC_ne : j * Nat.choose i j ≠ 0 :=
    Nat.pos_iff_ne_zero.mp (Nat.mul_pos (by omega : 0 < j) (Nat.choose_pos hij))
  have hlog := factorization_mul_choose_le_log i j hj hij p hp
  have hk : k ≤ (j * Nat.choose i j).factorization p :=
    (hp.pow_dvd_iff_le_factorization hjC_ne).mp hpk
  have hk_le_log : k ≤ Nat.log p i := le_trans hk hlog
  have hpk_le_i : p ^ k ≤ i := Nat.pow_le_of_le_log hi_ne hk_le_log
  have hpk_le_n : p ^ k ≤ n := le_trans hpk_le_i hin
  have hpk_pos : 1 ≤ p ^ k := Nat.one_le_pow k p hp.pos
  have hpk_mem : p ^ k ∈ Finset.Icc 1 n := by
    exact Finset.mem_Icc.mpr ⟨hpk_pos, hpk_le_n⟩
  exact Finset.dvd_lcm hpk_mem

end Nat
