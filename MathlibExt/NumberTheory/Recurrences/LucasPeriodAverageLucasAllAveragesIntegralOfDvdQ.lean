/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Recurrences.LucasPeriodAverage
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.LinearCombination

/-!
# Integral averages when `n` divides `Q`

This module proves `lucasAllAveragesIntegral_of_dvd_q`: for Lucas parameters with
`n > 1` dividing `Q`, and `P ≡ 1` modulo `n` or (`n` even and `P ≡ -1` modulo `n`),
both `n` and `m * n` have integral averages for every `m` in the average set. If
`P ≡ 1` modulo `n` then every solution is constant modulo `n` from index `1` on, so
`n` divides the sum over any multiple of `n` terms; if instead `n` is even and
`P ≡ -1` modulo `n`, then the odd and even terms cancel in pairs modulo `n` and the
same divisibility holds. Since `m` in the average set is coprime to `n`, the two
divisibilities combine to integral averages at `m * n`.

## References

* Michal Křížek and Lawrence Somer, *Period Lengths Modulo n and Average of Terms of
  Second Order Linear Recurrences*, INTEGERS 24 (2024), Article A36, Theorem 2.10.
-/

namespace MetaMathlibExt

-- With `P ≡ 1` and `Q ≡ 0` mod `n`, every solution is constant from index `1` on.
private theorem dvd_sum_Icc_of_p_modEq_one (params : LucasSequenceParams) (n r : ℕ)
    (w : ℕ → ℤ) (hnq : (n : ℤ) ∣ params.q) (hP : params.p ≡ 1 [ZMOD n]) (hr : n ∣ r)
    (hw : ∀ k, w (k + 2) = params.p * w (k + 1) - params.q * w k) :
    (n : ℤ) ∣ ∑ i ∈ Finset.Icc 1 r, w i := by
  have hq0 : (params.q : ZMod n) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ n).mpr hnq
  have hp1 : (params.p : ZMod n) = 1 := by
    have h := (ZMod.intCast_eq_intCast_iff _ _ n).mpr hP
    simpa using h
  have hstep : ∀ k, (w (k + 2) : ZMod n) = (w (k + 1) : ZMod n) := by
    intro k
    have h := congrArg (Int.cast : ℤ → ZMod n) (hw k)
    push_cast at h
    rw [hp1, hq0] at h
    linear_combination h
  have hall : ∀ k, (w (k + 1) : ZMod n) = (w 1 : ZMod n) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [show k + 1 + 1 = k + 2 by omega, hstep k, ih]
  have hr0 : (r : ZMod n) = 0 := by
    obtain ⟨t, rfl⟩ := hr
    push_cast
    rw [ZMod.natCast_self, zero_mul]
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ n).mp
  push_cast
  have hconst : ∑ i ∈ Finset.Icc 1 r, (w i : ZMod n)
      = ∑ i ∈ Finset.Icc 1 r, (w 1 : ZMod n) := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mem_Icc] at hi
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
    exact hall k
  rw [hconst, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, hr0,
    zero_mul]

-- With `P ≡ -1` and `Q ≡ 0` mod `n`, odd terms equal `w 1` and even terms equal `-w 1`.
private theorem dvd_sum_Icc_of_p_modEq_neg_one (params : LucasSequenceParams) (n r : ℕ)
    (w : ℕ → ℤ) (hnq : (n : ℤ) ∣ params.q) (heven : Even n)
    (hP : params.p ≡ -1 [ZMOD n]) (hr : n ∣ r)
    (hw : ∀ k, w (k + 2) = params.p * w (k + 1) - params.q * w k) :
    (n : ℤ) ∣ ∑ i ∈ Finset.Icc 1 r, w i := by
  have hq0 : (params.q : ZMod n) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ n).mpr hnq
  have hpm : (params.p : ZMod n) = -1 := by
    have h := (ZMod.intCast_eq_intCast_iff _ _ n).mpr hP
    simpa using h
  have hstep : ∀ k, (w (k + 2) : ZMod n) = -(w (k + 1) : ZMod n) := by
    intro k
    have h := congrArg (Int.cast : ℤ → ZMod n) (hw k)
    push_cast at h
    rw [hpm, hq0] at h
    linear_combination h
  have hpair : ∀ j, (w (2 * j + 1) : ZMod n) = (w 1 : ZMod n) ∧
      (w (2 * j + 2) : ZMod n) = -(w 1 : ZMod n) := by
    intro j
    induction j with
    | zero => refine ⟨rfl, ?_⟩; simpa using hstep 0
    | succ j ih =>
      obtain ⟨ih1, ih2⟩ := ih
      have h1 : (w (2 * (j + 1) + 1) : ZMod n) = (w 1 : ZMod n) := by
        have e : 2 * (j + 1) + 1 = (2 * j + 1) + 2 := by omega
        have e2 : (2 * j + 1) + 1 = 2 * j + 2 := by omega
        rw [e, hstep (2 * j + 1), e2, ih2, neg_neg]
      refine ⟨h1, ?_⟩
      have e : 2 * (j + 1) + 2 = (2 * j + 2) + 2 := by omega
      have e2 : (2 * j + 2) + 1 = 2 * (j + 1) + 1 := by omega
      rw [e, hstep (2 * j + 2), e2, h1]
  have hblock : ∀ t, ∑ i ∈ Finset.Icc 1 (2 * t), (w i : ZMod n) = 0 := by
    intro t
    induction t with
    | zero =>
      have hempty : Finset.Icc 1 (2 * 0) = ∅ := Finset.Icc_eq_empty_of_lt (by omega)
      rw [hempty, Finset.sum_empty]
    | succ t ih =>
      have e : 2 * (t + 1) = (2 * t + 1) + 1 := by omega
      rw [e, Finset.sum_Icc_succ_top (by omega : 1 ≤ (2 * t + 1) + 1)]
      have e3 : 2 * t + 1 = (2 * t) + 1 := by omega
      rw [e3, Finset.sum_Icc_succ_top (by omega : 1 ≤ (2 * t) + 1), ih]
      have g1 : (2 * t) + 1 = 2 * t + 1 := by omega
      have g2 : (2 * t + 1) + 1 = 2 * t + 2 := by omega
      rw [g1, g2]
      obtain ⟨p1, p2⟩ := hpair t
      rw [p1, p2]
      simp
  have hevenr : Even r := heven.trans_dvd hr
  obtain ⟨t, rfl⟩ := hevenr
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ n).mp
  push_cast
  rw [show t + t = 2 * t by omega]
  exact hblock t

-- The `1 < n` hypothesis is retained from the source statement, but the proof does not need it.
set_option linter.unusedVariables false in
/-- **Integral averages when $n$ divides $Q$.** Let $U$ be the Lucas sequence with parameters $P$
and $Q \ne 0$, given by $U_0 = 0$, $U_1 = 1$ and $U_{k+2} = P U_{k+1} - Q U_k$, and let $S'(U)$ be
the set of positive integers $n$ coprime to $Q$ such that the period $\pi_U(n)$ of $U$ modulo $n$
divides $n$ and $n \mid U_1 + \dots + U_n$. Say that a natural number $x$ has integral averages
if $x \mid w_1 + \dots + w_x$ for every integer sequence $(w_k)_{k \ge 0}$ with
$w_{k+2} = P w_{k+1} - Q w_k$ for all $k$. Let $n > 1$ divide $Q$, and suppose that either
$P \equiv 1 \pmod n$, or $n$ is even and $P \equiv -1 \pmod n$. Then for every $m \in S'(U)$,
both $n$ and $mn$ have integral averages.

In the paper's notation $a = P$ and $b = -Q$, so $n \mid Q$ is the paper's $n \mid b$.

Source: Michal Křížek and Lawrence Somer, *Period Lengths Modulo n and Average of Terms of
Second Order Linear Recurrences*, INTEGERS 24 (2024), Article A36, Theorem 2.10
(`integers-2024-A36-thm-2-10`). -/
public theorem lucasAllAveragesIntegral_of_dvd_q (params : LucasSequenceParams)
    (m n : ℕ) (hn : 1 < n) (hm : m ∈ lucasAverageSet params) (hnq : (n : ℤ) ∣ params.q)
    (hp : params.p ≡ 1 [ZMOD n] ∨ (Even n ∧ params.p ≡ -1 [ZMOD n])) :
    lucasAllAveragesIntegral params n ∧ lucasAllAveragesIntegral params (m * n)
    := by
  have hcopmn : IsCoprime (m : ℤ) (n : ℤ) :=
    IsCoprime.of_isCoprime_of_dvd_right hm.1.2.1 hnq
  obtain ⟨-, -, -, -, -, hblock⟩ :=
    lcm_mem_lucasAverageSet params m m (m * n) hm hm (dvd_mul_right m n)
  refine ⟨?_, ?_⟩
  · intro w hw
    rcases hp with hP | ⟨heven, hP⟩
    · exact dvd_sum_Icc_of_p_modEq_one params n n w hnq hP dvd_rfl hw
    · exact dvd_sum_Icc_of_p_modEq_neg_one params n n w hnq heven hP dvd_rfl hw
  · intro w hw
    have hmn : (m : ℤ) ∣ ∑ i ∈ Finset.Icc 1 (m * n), w i := hblock w hw
    have hnS : (n : ℤ) ∣ ∑ i ∈ Finset.Icc 1 (m * n), w i := by
      rcases hp with hP | ⟨heven, hP⟩
      · exact dvd_sum_Icc_of_p_modEq_one params n (m * n) w hnq hP (dvd_mul_left n m) hw
      · exact dvd_sum_Icc_of_p_modEq_neg_one params n (m * n) w hnq heven hP
          (dvd_mul_left n m) hw
    rw [Nat.cast_mul]
    exact hcopmn.mul_dvd hmn hnS

end MetaMathlibExt
