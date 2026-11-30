/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Order.Lattice.Nat
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Data.ZMod.Basic

/-!
# Monier's factorial bound for Erdős Problem 1063

For `k ≥ 3`, let `n k` be the least `m ≥ 2 * k` for which exactly one of the factors
`m - i`, `0 ≤ i < k`, fails to divide `m.choose k`. Taking `m = k!` gives `n k ≤ k!`.
After canceling the first factor in the descending factorial, the remaining factors all
divide the binomial coefficient. Reducing their product modulo `k!` shows that the
first factor is the exception.

## References

* P. Erdős, J. L. Selfridge, and Jean-Marie Monier, *6447*, The American Mathematical
  Monthly 92 (6), 1985, pp. 435–436, https://doi.org/10.2307/2322464 (Monier's solution).
* T. F. Bloom, Erdős Problems, Problem #1063, https://www.erdosproblems.com/1063
  (Monier's factorial bound).
-/

@[expose] public section

open scoped BigOperators Nat

namespace MathlibExt.NumberTheory.ErdosProblem1063Wanted

/-- `n k` is the least `n ≥ 2k` such that all but one of `n - i`
(`0 ≤ i < k`) divide `C(n, k)`, or `0` if no such `n` exists. -/
noncomputable def n (k : ℕ) : ℕ :=
  sInf {m | 2 * k ≤ m ∧ ∃ i0 < k, ¬ (m - i0) ∣ m.choose k ∧
    ∀ i < k, i ≠ i0 → (m - i) ∣ m.choose k}

/-- Monier's `k!` upper bound (established). -/
def monierBound : Prop :=
  ∀ {k : ℕ}, 3 ≤ k → n k ≤ k !

/--
Resolved true: Every formalized clause is established, per erdosproblems.com/1063 (checked
2026-10-22): for k ≥ 2 and n ≥ 2k some n - i fails to divide C(n, k) (Erdős and Selfridge; proof
in Monier [Mo85]); n_2 = 4, n_3 = 6, n_4 = 9, n_5 = 12; n_k ≤ k! for k ≥ 3 (Monier [Mo85]); and
n_k ≤ k·lcm(1, ..., k-1) ≤ e^((1+o(1))k) (Cambie, recorded on the page). The source's request to
estimate n_k states no conjectured value and has no formal target (see gaps). This target holds:
Page: Monier [Mo85] observed n_k <= k! for k >= 3, since C(k!, k) is divisible by k! - i for 1
<= i < k. Source: Monier [Mo85] (divisibility exception and k! bound), per
erdosproblems.com/1063, https://www.erdosproblems.com/1063; Cambie (lcm upper-bound improvement,
comments), per erdosproblems.com/1063, https://www.erdosproblems.com/1063. Moved from
`OpenConjectures/NumberTheory/ErdosProblem1063`.
-/
public theorem monierBound_holds : monierBound := by
  intro k hk
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  let m := (r + 1)!
  have hm : 0 < m := Nat.factorial_pos _
  have htwo : 2 * (r + 1) ≤ m := by
    have h : 2 ≤ r ! := (show 2 ≤ r by omega).trans (Nat.self_le_factorial r)
    calc
      2 * (r + 1) = (r + 1) * 2 := Nat.mul_comm ..
      _ ≤ (r + 1) * r ! := Nat.mul_le_mul_left _ h
      _ = m := (Nat.factorial_succ r).symm
  have hchoose : m.choose (r + 1) = ∏ j ∈ Finset.range r, (m - (j + 1)) := by
    have h := Nat.descFactorial_eq_factorial_mul_choose m (r + 1)
    rw [Nat.descFactorial_eq_prod_range, Finset.prod_range_succ', Nat.sub_zero] at h
    exact Nat.eq_of_mul_eq_mul_left hm (h.symm.trans (Nat.mul_comm _ _))
  apply Nat.sInf_le
  refine ⟨htwo, 0, Nat.zero_lt_succ r, ?_, ?_⟩
  · rw [Nat.sub_zero]
    intro hdvd
    have hzero : (m.choose (r + 1) : ZMod m) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
    have hcast : (r ! : ZMod m) =
        ∏ j ∈ Finset.range r, (-1 : ZMod m) * ((m - (j + 1) : ℕ) : ZMod m) := by
      rw [Nat.factorial_eq_prod_range_add_one, Nat.cast_prod]
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      have hjm : j + 1 ≤ m := by
        have := Finset.mem_range.mp hj
        omega
      rw [Nat.cast_sub hjm, ZMod.natCast_self, zero_sub, neg_one_mul, neg_neg]
    rw [Finset.prod_mul_distrib, ← Nat.cast_prod, ← hchoose, hzero, mul_zero] at hcast
    have hlt : r ! < m := (Nat.factorial_lt (by omega : 0 < r)).2 (Nat.lt_succ_self r)
    exact Nat.not_dvd_of_pos_of_lt (Nat.factorial_pos r) hlt
      ((ZMod.natCast_eq_zero_iff _ _).mp hcast)
  · intro i hi hi0
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi0
    rw [hchoose]
    exact Finset.dvd_prod_of_mem _ (Finset.mem_range.mpr (Nat.lt_of_succ_lt_succ hi))

end MathlibExt.NumberTheory.ErdosProblem1063Wanted
