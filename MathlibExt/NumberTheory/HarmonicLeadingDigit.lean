/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Harmonic.Int
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Harmonic denominator cancellation at a prime power

Multiply $H_n$ by $P=p^a$. The terms whose indices are multiples of $P$ sum to
$H_{\lfloor n/P\rfloor}$; the others have strictly positive $p$-adic valuation. This detects
whether $p^a$ is lost from the reduced denominator, including when the quotient is a single
leading base-$p$ digit.

## References

* P. Shiu, *The denominators of harmonic numbers*, Theorem 2, p. 2, and §3, p. 4,
  [arXiv:1607.02863v2](https://arxiv.org/abs/1607.02863v2).
-/

namespace MathlibExt.NumberTheory

private def small (p : ℕ) (x : ℚ) : Prop := x = 0 ∨ 0 < padicValRat p x

private lemma small_add {p : ℕ} [Fact p.Prime] {x y : ℚ} (hx : small p x) (hy : small p y) :
    small p (x+y) := by
  rcases hx with rfl | hx; · simpa using hy
  rcases hy with rfl | hy; · simp [small, hx]
  by_cases hz : x+y = 0
  · exact Or.inl hz
  · exact Or.inr ((lt_min hx hy).trans_le (padicValRat.min_le_padicValRat_add hz))

private lemma small_neg {p : ℕ} {x : ℚ} (h : small p x) : small p (-x) := by
  simpa [small] using h

private lemma defect {p : ℕ} [hp : Fact p.Prime] (a n : ℕ) :
    small p ((p : ℚ)^a * harmonic n - harmonic (n / p^a)) := by
  induction n with
  | zero => simp [small]
  | succ n ih =>
    by_cases h : p^a ∣ n+1
    · have he := Nat.succ_div_of_dvd h
      have hN : (n / p^a + 1) * p^a = n+1 := he ▸ Nat.div_mul_cancel h
      have hR : (p : ℚ)^a * ((n+1 : ℕ) : ℚ)⁻¹ = ((n / p^a + 1 : ℕ) : ℚ)⁻¹ := by
        rw [← hN, Nat.cast_mul, Nat.cast_pow]; field_simp [hp.out.ne_zero]
      rw [he, harmonic_succ n, harmonic_succ (n / p^a), mul_add, hR, add_sub_add_right_eq_sub]
      exact ih
    · rw [Nat.succ_div_of_not_dvd h, harmonic_succ, mul_add, add_sub_right_comm]
      apply small_add ih <| Or.inr ?_
      have hlt : multiplicity p (n+1) < a := lt_of_not_ge
        (fun hh ↦ h ((multiplicity_dvd_iff_le (Nat.succ_ne_zero n)).mpr hh))
      rw [padicValRat.mul (by exact_mod_cast pow_ne_zero a hp.out.ne_zero) (by positivity),
        padicValRat.pow, padicValRat.self hp.out.one_lt, mul_one, padicValRat.inv,
        padicValRat.of_nat]
      omega

private lemma small_iff_num {p : ℕ} (hp : p.Prime) (x : ℚ) : small p x ↔ (p : ℤ) ∣ x.num := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [small]
  have h0 := x.num_or_den_zero_padicVal hp
  have hν : padicValInt p x.num = 0 ↔ ¬(p : ℤ) ∣ x.num := by
    simp [padicValInt.eq_zero_iff, hp.ne_one, Rat.num_ne_zero.mpr hx]
  simp only [small, hx, false_or, padicValRat_def]
  constructor
  · intro H; by_contra hh; have := hν.mpr hh; omega
  · intro hd; have hh : padicValInt p x.num ≠ 0 := fun h ↦ hν.mp h hd; omega

/-- **Prime-power cancellation in a harmonic denominator.** For prime $p$, $a>0$, and $n>0$,
$p^a$ fails to divide the reduced denominator of $H_n$ exactly when $p$ divides the numerator
of $H_{\lfloor n/p^a\rfloor}$. In particular, when $p^a\le n<p^{a+1}$ this tests just the
leading base-$p$ digit of $n$.

Source: P. Shiu, *The denominators of harmonic numbers*, Theorem 2, p. 2, and §3, p. 4,
[arXiv:1607.02863v2](https://arxiv.org/abs/1607.02863v2); the converse and the form for arbitrary $n$ and $a$ are derived here by the same splitting argument. -/
public theorem harmonic_den_prime_pow_missing_iff {p a n : ℕ} (hp : p.Prime) (ha : 0 < a)
    (hn : 0 < n) : ¬p ^ a ∣ (harmonic n).den ↔ (p : ℤ) ∣ (harmonic (n / p ^ a)).num := by
  have : Fact p.Prime := ⟨hp⟩
  let x := (p : ℚ)^a * harmonic n
  let y := harmonic (n / p^a)
  have he : small p (x-y) := defect a n
  rw [← small_iff_num hp]
  change (¬p^a ∣ (harmonic n).den) ↔ small p y
  have H : small p x ↔ small p y := by
    constructor
    · intro h; have H := small_add h (small_neg he)
      rwa [show x + -(x-y) = y by ring] at H
    · intro h; have H := small_add he h
      rwa [sub_add_cancel] at H
  rw [← H, multiplicity_dvd_iff_le (harmonic n).den_nz]
  have hq := harmonic_pos hn.ne'
  have hP : (0 : ℚ) < (p : ℚ)^a := pow_pos (by exact_mod_cast hp.pos) _
  have hx : x ≠ 0 := (mul_pos hP hq).ne'
  have hval : padicValRat p x = a + padicValRat p (harmonic n) := by
    dsimp only [x]
    rw [padicValRat.mul hP.ne' hq.ne', padicValRat.pow, padicValRat.self hp.one_lt, mul_one]
  have h0 := (harmonic n).num_or_den_zero_padicVal hp
  simp only [small, hx, false_or, hval, padicValRat_def]; omega

end MathlibExt.NumberTheory
