/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import MathlibExt.NumberTheory.Recurrences.LucasSequenceFirstKind
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

/-! # Degenerate integer Lucas parameters

For nonzero `Q`, the ratio of the two roots has rational trace `P² / Q - 2`. If the ratio
has finite order, the trace is an algebraic integer of absolute value at most two. Its five
possible values determine both the order of the ratio and the parameters.
-/

namespace MetaMathlibExt

private theorem finite_trace {z : ℂ} (hz : IsOfFinOrder z) {q : ℚ}
    (hq : (q : ℂ) = z + z⁻¹) : ∃ t : ℤ, (t : ℂ) = z + z⁻¹ ∧ -2 ≤ t ∧ t ≤ 2 := by
  obtain ⟨n, hn, hpow⟩ := hz.exists_pow_eq_one
  have hi : IsIntegral ℤ z := .of_pow hn (hpow ▸ isIntegral_one)
  have hi' : IsIntegral ℤ z⁻¹ := .of_pow hn (by rw [inv_pow, hpow, inv_one]; exact isIntegral_one)
  obtain ⟨t, ht⟩ := (hi.add hi').mem_range_ratCast_iff.mp ⟨q, hq⟩
  have hnorm := Complex.norm_eq_one_of_pow_eq_one hpow hn.ne'
  have hbound : |(t : ℝ)| ≤ 2 := calc
    _ = ‖(t : ℂ)‖ := by simp
    _ = ‖z + z⁻¹‖ := by rw [ht]
    _ ≤ ‖z‖ + ‖z⁻¹‖ := norm_add_le ..
    _ = 2 := by simp [hnorm]; norm_num
  obtain ⟨hl, hu⟩ := abs_le.mp hbound
  exact ⟨t, ht, by exact_mod_cast hl, by exact_mod_cast hu⟩

-- For traces -1, 0 and 1, the quadratic equation determines the exact order.
private theorem order_three {z : ℂ} (h : z ^ 2 + z + 1 = 0) : IsPrimitiveRoot z 3 := by
  apply IsPrimitiveRoot.iff_orderOf.mpr
  apply orderOf_eq_prime_iff.mpr
  constructor
  · linear_combination (z - 1) * h
  · rintro rfl
    norm_num at h

private theorem order_four {z : ℂ} (h : z ^ 2 = -1) : IsPrimitiveRoot z 4 := by
  apply IsPrimitiveRoot.iff_orderOf.mpr
  apply orderOf_eq_of_pow_and_pow_div_prime
  · calc
      z ^ 4 = (z ^ 2) ^ 2 := by ring
      _ = 1 := by rw [h]; norm_num
  · intro p hp hd
    have hpval : p = 2 := by
      have hle := Nat.le_of_dvd (by decide : 0 < 4) hd
      interval_cases p <;> revert hp hd <;> decide
    subst p
    norm_num [h]

private theorem order_six {z : ℂ} (h : z ^ 2 - z + 1 = 0) : IsPrimitiveRoot z 6 := by
  have h3 : z ^ 3 = -1 := by linear_combination (z + 1) * h
  apply IsPrimitiveRoot.iff_orderOf.mpr
  apply orderOf_eq_of_pow_and_pow_div_prime
  · calc
      z ^ 6 = (z ^ 3) ^ 2 := by ring
      _ = 1 := by rw [h3]; norm_num
  · intro p hp hd
    have hpc : p = 2 ∨ p = 3 := by
      have hle := Nat.le_of_dvd (by decide : 0 < 6) hd
      interval_cases p <;> revert hp hd <;> decide
    rcases hpc with rfl | rfl
    · norm_num [h3]
    · change z ^ 2 ≠ 1
      intro h2
      rw [h2] at h
      have he : z = 2 := by linear_combination -h
      rw [he] at h2
      norm_num at h2

-- With Q = 0 the positive-index formulas do not need v₀; retain the standard Lucas initial data.
set_option linter.unusedVariables false in
/-- **Classification of degenerate Lucas sequences.** Let $P, Q$ be integers, let
$\alpha, \beta \in \mathbb{C}$ satisfy $\alpha + \beta = P$ and $\alpha\beta = Q$ (so they are the
roots of $x^2 - Px + Q$), and let $D = P^2 - 4Q$. Let $(u_n)$ be the Lucas sequence of the first
kind with parameters $P, Q$, and let $(v_n)$ be the integer sequence with $v_0 = 2$, $v_1 = P$ and
$v_{n+2} = P v_{n+1} - Q v_n$ for all $n$. Suppose that $Q = 0$ or that $\alpha/\beta$ is a root
of unity. Then either (i) $Q = 0$, $D = P^2$, and $u_n = P^{n-1}$ and $v_n = P^n$ for every
$n \ge 1$; or there is a nonzero integer $M$ such that one of the following holds:
(ii) $\alpha/\beta = 1$, $P = 2M$, $Q = M^2$ and $D = 0$;
(iii) $\alpha/\beta = -1$, $P = 0$, $Q = M$ and $D = -4M$;
(iv) $\alpha/\beta$ is a primitive cube root of unity, $P = M$, $Q = M^2$ and $D = -3M^2$;
(v) $\alpha/\beta$ is a primitive fourth root of unity, $P = 2M$, $Q = 2M^2$ and $D = -4M^2$;
(vi) $\alpha/\beta$ is a primitive sixth root of unity, $P = 3M$, $Q = 3M^2$ and $D = -3M^2$.

Source: Lawrence Somer and Michal Křížek, *On Lucas and Frobenius Pseudoprimes*,
INTEGERS 25 (2025), Article A107, Theorem 2.1 (`integers-2025-A107-thm-2-1`). -/
public theorem lucas_degenerate_cases (P Q : ℤ) (α β : ℂ) (hsum : α + β = P)
    (hprod : α * β = Q) (u v : ℕ → ℤ) (hu : IsLucasSequenceFirstKind P Q u)
    (hv0 : v 0 = 2) (hv1 : v 1 = P) (hv : ∀ n, v (n + 2) = P * v (n + 1) - Q * v n)
    (hdeg : Q = 0 ∨ IsOfFinOrder (α / β)) :
    (Q = 0 ∧ P ^ 2 - 4 * Q = P ^ 2 ∧ ∀ n : ℕ, 1 ≤ n → u n = P ^ (n - 1) ∧ v n = P ^ n) ∨
    ∃ M : ℤ, M ≠ 0 ∧
      ((α / β = 1 ∧ P = 2 * M ∧ Q = M ^ 2 ∧ P ^ 2 - 4 * Q = 0) ∨
       (α / β = -1 ∧ P = 0 ∧ Q = M ∧ P ^ 2 - 4 * Q = -4 * M) ∨
       (IsPrimitiveRoot (α / β) 3 ∧ P = M ∧ Q = M ^ 2 ∧ P ^ 2 - 4 * Q = -3 * M ^ 2) ∨
       (IsPrimitiveRoot (α / β) 4 ∧ P = 2 * M ∧ Q = 2 * M ^ 2 ∧ P ^ 2 - 4 * Q = -4 * M ^ 2) ∨
       (IsPrimitiveRoot (α / β) 6 ∧ P = 3 * M ∧ Q = 3 * M ^ 2 ∧ P ^ 2 - 4 * Q = -3 * M ^ 2)) := by
  by_cases hQ : Q = 0
  · subst Q
    refine Or.inl ⟨rfl, by ring, ?_⟩
    intro n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    clear hn
    simp only [Nat.succ_sub_one]
    induction m with
    | zero => simpa using And.intro hu.initialOne hv1
    | succ m ih =>
      rw [hu.recurrenceStep m, hv m, zero_mul, sub_zero, ih.1, ih.2]
      simp only [pow_succ', zero_mul, sub_zero, and_self]
  · let z := α / β
    have hQ' : (Q : ℂ) ≠ 0 := by exact_mod_cast hQ
    obtain ⟨hα, hβ⟩ := mul_ne_zero_iff.mp (hprod.trans_ne hQ')
    have hz : z ≠ 0 := div_ne_zero hα hβ
    let q : ℚ := (P : ℚ) ^ 2 / Q - 2
    have hq : (q : ℂ) = z + z⁻¹ := by
      dsimp [q, z]
      push_cast
      rw [← hsum, ← hprod]
      field_simp [hα, hβ]
      ring
    obtain ⟨t, ht, hlo, hhi⟩ := finite_trace (hdeg.resolve_left hQ) hq
    have hpar : P ^ 2 = (t + 2) * Q := by
      have h : (t : ℂ) = (q : ℂ) := ht.trans hq.symm
      dsimp [q] at h
      push_cast at h
      field_simp [hQ'] at h
      exact_mod_cast (show (P : ℂ) ^ 2 = ((t : ℂ) + 2) * Q by linear_combination -h)
    have hpoly : z ^ 2 - (t : ℂ) * z + 1 = 0 := by
      rw [ht, add_mul, inv_mul_cancel₀ hz]
      ring
    apply Or.inr
    interval_cases t
    · norm_num at hpar hpoly
      have hP : P = 0 := by nlinarith [sq_nonneg P]
      have hroot : z = -1 := by
        have hs : (z + 1) ^ 2 = 0 := by linear_combination hpoly
        simpa using (add_eq_zero_iff_eq_neg.mp (eq_zero_of_pow_eq_zero hs))
      exact ⟨Q, hQ, Or.inr (Or.inl ⟨hroot, hP, rfl, by rw [hP]; ring⟩)⟩
    · norm_num at hpar hpoly
      have hP : P ≠ 0 := by rintro rfl; simp_all
      exact ⟨P, hP, Or.inr (Or.inr (Or.inl ⟨order_three (by linear_combination hpoly), rfl,
        hpar.symm, by rw [← hpar]; ring⟩))⟩
    · norm_num at hpar hpoly
      obtain ⟨M, hM⟩ := Int.prime_two.dvd_of_dvd_pow (show (2 : ℤ) ∣ P ^ 2 from ⟨Q, hpar⟩)
      have hQM : Q = 2 * M ^ 2 := by rw [hM] at hpar; nlinarith
      have hn : M ≠ 0 := by rintro rfl; simp_all
      exact ⟨M, hn, Or.inr (Or.inr (Or.inr (Or.inl ⟨order_four (by linear_combination hpoly),
        hM, hQM, by rw [hM, hQM]; ring⟩)))⟩
    · norm_num at hpar hpoly
      have hprime : Prime (3 : ℤ) := by norm_num
      obtain ⟨M, hM⟩ := hprime.dvd_of_dvd_pow (show (3 : ℤ) ∣ P ^ 2 from ⟨Q, hpar⟩)
      have hQM : Q = 3 * M ^ 2 := by rw [hM] at hpar; nlinarith
      have hn : M ≠ 0 := by rintro rfl; simp_all
      exact ⟨M, hn, Or.inr (Or.inr (Or.inr (Or.inr ⟨order_six (by linear_combination hpoly),
        hM, hQM, by rw [hM, hQM]; ring⟩)))⟩
    · norm_num at hpar hpoly
      obtain ⟨M, hM⟩ := Int.prime_two.dvd_of_dvd_pow
        (show (2 : ℤ) ∣ P ^ 2 from ⟨2 * Q, by rw [hpar]; ring⟩)
      have hQM : Q = M ^ 2 := by rw [hM] at hpar; nlinarith
      have hn : M ≠ 0 := by rintro rfl; simp_all
      have hroot : z = 1 := by
        have hs : (z - 1) ^ 2 = 0 := by linear_combination hpoly
        exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero hs)
      exact ⟨M, hn, Or.inl ⟨hroot, hM, hQM, by rw [hM, hQM]; ring⟩⟩

end MetaMathlibExt
