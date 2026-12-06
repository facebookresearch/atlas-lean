/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Recurrences.LucasPeriodAverage
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NoncommRing

/-!
# Closure of the Lucas period set under lcm and products

For a Lucas sequence $U$ with parameters $P$ and $Q \ne 0$, this module proves
`lcm_mem_lucasPeriodSet`: the set $S(U)$ of positive integers $n$ coprime to $Q$ whose period
$\pi_U(n)$ divides $n$ is closed under least common multiples and products; members of $S(U)$
satisfying the coprimality condition on $P - Q - 1$ (or on $Q - 1$ when $P - Q - 1 = 0$) lie in
the average set $S'(U)$ and have integral averages; and the least element of $S(U)$ divisible
by $r$ is then also the least element of $S'(U)$ divisible by $r$.

The product case writes $mn = \operatorname{lcm}(m, n) \gcd(m, n)$. The companion matrix
$A$ of the recurrence has $A^k \equiv 1 \pmod N$ exactly when $\pi_U(N) \mid k$, and if
$X \equiv 1 \pmod L$ and $d \mid L$, then $X^d \equiv 1 \pmod{Ld}$, by factoring
$X^d - 1 = (X - 1)(1 + X + \dots + X^{d-1})$.

## References

* Michal Křížek and Lawrence Somer, *Period Lengths Modulo n and Average of Terms of
  Second Order Linear Recurrences*, INTEGERS 24 (2024), Article A36, Theorem 2.4.
-/

namespace MetaMathlibExt

@[expose] public section

/-- The companion matrix of the Lucas recurrence. -/
private def lucasMatrix (params : LucasSequenceParams) : Matrix (Fin 2) (Fin 2) ℤ :=
  !![0, 1; -params.q, params.p]

private theorem lucasMatrix_pow (params : LucasSequenceParams) (k : ℕ) :
    lucasMatrix params ^ k =
      !![lucasU params (k + 1) - params.p * lucasU params k, lucasU params k;
        -params.q * lucasU params k, lucasU params (k + 1)] := by
  induction k with
  | zero =>
    ext i j
    fin_cases i <;> fin_cases j <;> simp [lucasU]
  | succ k ih =>
    have h := lucasU_add_two params k
    rw [pow_succ, ih]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [lucasMatrix, Matrix.mul_apply, Fin.sum_univ_two, h] <;>
      ring

/-- A power of the companion matrix is congruent to the identity modulo `N` exactly when the
exponent is a multiple of the period modulo `N`. -/
private theorem lucasMatrix_pow_sub_one_dvd_iff (params : LucasSequenceParams) (N r : ℕ) :
    (∀ i j, (N : ℤ) ∣ (lucasMatrix params ^ r - 1) i j) ↔ lucasUPeriod params N ∣ r := by
  rw [lucasUPeriod_dvd_iff, lucasMatrix_pow]
  constructor
  · intro h
    exact ⟨by simpa using h 0 1, by simpa using h 1 1⟩
  · rintro ⟨h₀, h₁⟩ i j
    fin_cases i <;> fin_cases j <;>
      simp only [neg_mul, Fin.isValue, Fin.zero_eta, Fin.mk_one, Matrix.sub_apply, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Matrix.one_apply_eq, Matrix.one_apply_ne, ne_eq, zero_ne_one, one_ne_zero,
        not_false_eq_true, sub_zero, dvd_neg]
    · convert dvd_sub h₁ (dvd_mul_of_dvd_right h₀ params.p) using 1
      ring
    · exact h₀
    · exact dvd_mul_of_dvd_right h₀ _
    · exact h₁

private theorem pow_sub_one_dvd {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℤ}
    {X : Matrix ι ι ℤ} (hX : ∀ i j, N ∣ (X - 1) i j) (k : ℕ) :
    ∀ i j, N ∣ (X ^ k - 1) i j := by
  induction k with
  | zero => simp
  | succ k ih =>
    intro i j
    rw [show X ^ (k + 1) - 1 = (X ^ k - 1) * X + (X - 1) by rw [pow_succ]; noncomm_ring,
      Matrix.add_apply, Matrix.mul_apply]
    exact dvd_add (Finset.dvd_sum fun t _ => dvd_mul_of_dvd_left (ih i t) _) (hX i j)

/-- If `X ≡ 1 [mod L]` and `d ∣ L`, then `X ^ d ≡ 1 [mod L * d]`. -/
private theorem pow_sub_one_dvd_mul {ι : Type*} [Fintype ι] [DecidableEq ι] {L d : ℕ}
    (hd : d ∣ L) {X : Matrix ι ι ℤ} (hX : ∀ i j, (L : ℤ) ∣ (X - 1) i j) :
    ∀ i j, ((L * d : ℕ) : ℤ) ∣ (X ^ d - 1) i j := by
  have hXd : ∀ i j, (d : ℤ) ∣ (X - 1) i j := fun i j =>
    (Int.natCast_dvd_natCast.mpr hd).trans (hX i j)
  have hG : ∀ i j, (d : ℤ) ∣ (∑ k ∈ Finset.range d, X ^ k) i j := by
    intro i j
    have hsum : ∑ k ∈ Finset.range d, X ^ k =
        ∑ k ∈ Finset.range d, (X ^ k - 1) + (d : Matrix ι ι ℤ) := by
      simp [Finset.sum_sub_distrib]
    rw [hsum, Matrix.add_apply, Matrix.sum_apply]
    refine dvd_add (Finset.dvd_sum fun k _ => pow_sub_one_dvd hXd k i j) ?_
    rw [Matrix.natCast_apply]
    split_ifs <;> simp
  intro i j
  rw [← mul_geom_sum, Nat.cast_mul, Matrix.mul_apply]
  exact Finset.dvd_sum fun k _ => mul_dvd_mul (hX i k) (hG k j)

private theorem lcm_mem_lucasPeriodSet_aux (params : LucasSequenceParams) {m n : ℕ}
    (hm : m ∈ lucasPeriodSet params) (hn : n ∈ lucasPeriodSet params) :
    Nat.lcm m n ∈ lucasPeriodSet params := by
  obtain ⟨hmz, hmo⟩ := (lucasUPeriod_dvd_iff params m _).mp (hm.2.2.trans (Nat.dvd_lcm_left m n))
  obtain ⟨hnz, hno⟩ :=
    (lucasUPeriod_dvd_iff params n _).mp (hn.2.2.trans (Nat.dvd_lcm_right m n))
  have hdvd {z : ℤ} (h₁ : (m : ℤ) ∣ z) (h₂ : (n : ℤ) ∣ z) : (Nat.lcm m n : ℤ) ∣ z :=
    Int.natCast_dvd.mpr (Nat.lcm_dvd (Int.natCast_dvd.mp h₁) (Int.natCast_dvd.mp h₂))
  refine ⟨Nat.lcm_pos hm.1 hn.1, ?_,
    (lucasUPeriod_dvd_iff params _ _).mpr ⟨hdvd hmz hnz, hdvd hmo hno⟩⟩
  exact (hm.2.1.mul_left hn.2.1).of_isCoprime_of_dvd_left (by exact_mod_cast Nat.lcm_dvd_mul m n)

private theorem mul_mem_lucasPeriodSet (params : LucasSequenceParams) {m n : ℕ}
    (hm : m ∈ lucasPeriodSet params) (hn : n ∈ lucasPeriodSet params) :
    m * n ∈ lucasPeriodSet params := by
  have hl := lcm_mem_lucasPeriodSet_aux params hm hn
  have hA := (lucasMatrix_pow_sub_one_dvd_iff params _ _).mpr hl.2.2
  have hlift := pow_sub_one_dvd_mul ((Nat.gcd_dvd_left m n).trans (Nat.dvd_lcm_left m n)) hA
  rw [← pow_mul] at hlift
  have hmn : m * n = Nat.lcm m n * Nat.gcd m n := by rw [mul_comm _ (Nat.gcd m n), Nat.gcd_mul_lcm]
  refine ⟨Nat.mul_pos hm.1 hn.1, by push_cast; exact hm.2.1.mul_left hn.2.1, ?_⟩
  rw [hmn]
  exact (lucasMatrix_pow_sub_one_dvd_iff params _ _).mp hlift

private theorem mem_lucasAverageSet_of_isCoprime (params : LucasSequenceParams) {x : ℕ}
    (hx : x ∈ lucasPeriodSet params)
    (hc : (params.p - params.q - 1 ≠ 0 ∧ IsCoprime (params.p - params.q - 1) (x : ℤ)) ∨
      (params.p - params.q - 1 = 0 ∧ IsCoprime (params.q - 1) (x : ℤ))) :
    x ∈ lucasAverageSet params ∧ lucasAllAveragesIntegral params x := by
  have hall : lucasAllAveragesIntegral params x := by
    intro w hw
    rcases hc with ⟨hne, hcop⟩ | ⟨heq, hcop⟩
    · exact (secondOrder_sum_dvd_of_period_dvd params hne x hx.1
        (hx.2.1.mul_right hcop.symm)).2 x hx.2.2 w hw
    · by_cases hq : params.q = 1
      · rw [hq, sub_self] at hcop
        exact (isCoprime_zero_left.mp hcop).dvd
      · have hD : params.p ^ 2 - 4 * params.q ≠ 0 := by
          rw [show params.p ^ 2 - 4 * params.q = (params.q - 1) ^ 2 by
            linear_combination (params.p + params.q + 1) * heq]
          exact pow_ne_zero 2 (sub_ne_zero.mpr hq)
        obtain ⟨t, ht⟩ := ((lucasUPeriod_dvd_iff params x x).mp hx.2.2).2
        apply hcop.symm.dvd_of_dvd_mul_left
        rw [(secondOrder_sum_formula params hD w hw).2 heq x]
        exact ⟨(w 1 - w 0) * t - (w 1 - params.q * w 0), by linear_combination (w 1 - w 0) * ht⟩
  exact ⟨⟨hx, hall _ (lucasU_add_two params)⟩, hall⟩

/-- **Closure of the period set under lcm and products.** Let $U$ be the Lucas sequence with
parameters $P$ and $Q \ne 0$, given by $U_0 = 0$, $U_1 = 1$ and $U_{k+2} = P U_{k+1} - Q U_k$. Let
$S(U)$ be the set of positive integers $n$ coprime to $Q$ such that the period $\pi_U(n)$ of $U$
modulo $n$ divides $n$, and let $S'(U)$ be the set of $n \in S(U)$ with
$n \mid U_1 + \dots + U_n$. Say that a natural number $x$ has integral averages if
$x \mid w_1 + \dots + w_x$ for every integer sequence $(w_k)_{k \ge 0}$ with
$w_{k+2} = P w_{k+1} - Q w_k$ for all $k$, and that $x$ satisfies the coprimality condition if
either $P - Q - 1 \ne 0$ and $\gcd(P - Q - 1, x) = 1$, or $P - Q - 1 = 0$ and
$\gcd(Q - 1, x) = 1$. Then for all $m, n \in S(U)$, both $\operatorname{lcm}(m, n)$ and $mn$ lie
in $S(U)$, and if $mn$ satisfies the coprimality condition, then each of $m$, $n$,
$\operatorname{lcm}(m, n)$ and $mn$ lies in $S'(U)$ and has integral averages. Moreover, for every
positive integer $r$ and every $c$, if $c$ is the least element of $S(U)$ divisible by $r$ and $c$
satisfies the coprimality condition, then $c$ is also the least element of $S'(U)$ divisible by
$r$, and $c$ has integral averages.

In the paper's notation $a = P$ and $b = -Q$, so $P - Q - 1 = a + b - 1$ and $Q - 1 = -b - 1$.

Source: Michal Křížek and Lawrence Somer, *Period Lengths Modulo n and Average of Terms of
Second Order Linear Recurrences*, INTEGERS 24 (2024), Article A36, Theorem 2.4
(`integers-2024-A36-thm-2-4`). -/
public theorem lcm_mem_lucasPeriodSet (params : LucasSequenceParams) :
    (∀ m n, m ∈ lucasPeriodSet params → n ∈ lucasPeriodSet params →
      Nat.lcm m n ∈ lucasPeriodSet params ∧ m * n ∈ lucasPeriodSet params ∧
      ((params.p - params.q - 1 ≠ 0 ∧ IsCoprime (params.p - params.q - 1) ((m * n : ℕ) : ℤ)) ∨
          (params.p - params.q - 1 = 0 ∧ IsCoprime (params.q - 1) ((m * n : ℕ) : ℤ)) →
        ∀ x ∈ ({m, n, Nat.lcm m n, m * n} : Finset ℕ),
          x ∈ lucasAverageSet params ∧ lucasAllAveragesIntegral params x)) ∧
    (∀ r c : ℕ, 0 < r → IsLeast {x | r ∣ x ∧ x ∈ lucasPeriodSet params} c →
      ((params.p - params.q - 1 ≠ 0 ∧ IsCoprime (params.p - params.q - 1) (c : ℤ)) ∨
          (params.p - params.q - 1 = 0 ∧ IsCoprime (params.q - 1) (c : ℤ))) →
      IsLeast {x | r ∣ x ∧ x ∈ lucasAverageSet params} c ∧ lucasAllAveragesIntegral params c)
    := by
  refine ⟨fun m n hm hn => ?_, fun r c _ hc hcop => ?_⟩
  · have hl := lcm_mem_lucasPeriodSet_aux params hm hn
    have hmn := mul_mem_lucasPeriodSet params hm hn
    refine ⟨hl, hmn, fun hcop x hx => ?_⟩
    have hxS : x ∈ lucasPeriodSet params ∧ x ∣ m * n := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact ⟨hm, dvd_mul_right _ _⟩
      · exact ⟨hn, dvd_mul_left _ _⟩
      · exact ⟨hl, Nat.lcm_dvd_mul _ _⟩
      · exact ⟨hmn, dvd_rfl⟩
    have hdvd : (x : ℤ) ∣ ((m * n : ℕ) : ℤ) := Int.natCast_dvd_natCast.mpr hxS.2
    exact mem_lucasAverageSet_of_isCoprime params hxS.1
      (hcop.imp (fun h => ⟨h.1, h.2.of_isCoprime_of_dvd_right hdvd⟩)
        (fun h => ⟨h.1, h.2.of_isCoprime_of_dvd_right hdvd⟩))
  · obtain ⟨hav, hall⟩ := mem_lucasAverageSet_of_isCoprime params hc.1.2 hcop
    exact ⟨⟨⟨hc.1.1, hav⟩, fun x hx => hc.2 ⟨hx.1, hx.2.1⟩⟩, hall⟩

end

end MetaMathlibExt
