/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Zsqrtd.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

/-!
# Failure of unique element factorization at minus five

## References

* Matthew Baker, [*Algebraic Number Theory Course Notes*](https://www.math.hawaii.edu/~pavel/ANT_Matt_Baker.pdf), Fall 2006, ch. 1 §2.7, equation (1.2), p. 16, and Appendix A §1, example following Lemma A.1.
-/

namespace Zsqrtd

private abbrev R := Zsqrtd (-5 : ℤ)

private lemma lower_bound {a : R} (ha : a ≠ 0) (hu : ¬IsUnit a) : 4 ≤ a.norm := by
  have h₁ : a.norm ≠ 1 := fun h ↦ hu ((norm_eq_one_iff' (by decide) _).mp h)
  have h₀ : a.norm ≠ 0 := fun h ↦ ha ((norm_eq_zero_iff (by decide) _).mp h)
  rw [norm_def] at *
  by_cases h : a.im = 0
  · simp only [h, mul_zero, sub_zero] at *
    by_contra! small
    have H : -1 ≤ a.re ∧ a.re ≤ 1 := by
      constructor <;> by_contra! H
      · nlinarith [mul_nonneg (show 0 ≤ -a.re-2 by omega) (show 0 ≤ -a.re+2 by omega)]
      · nlinarith [mul_nonneg (show 0 ≤ a.re-2 by omega) (show 0 ≤ a.re+2 by omega)]
    obtain ⟨H₁,H₂⟩ := H
    interval_cases e : a.re <;> simp_all
  · nlinarith [sq_pos_of_ne_zero h, sq_nonneg a.re]

private lemma small_atom {x : R} (hx : 1 < x.norm) (hx' : x.norm < 16) : Irreducible x := by
  refine ⟨fun h ↦ hx.ne' ((norm_eq_one_iff' (by decide) _).mpr h), ?_⟩
  intro a b he; by_contra! hn
  have h := congrArg norm he; rw [norm_mul] at h
  have hA : a ≠ 0 := by rintro rfl; simp at h; omega
  have hB : b ≠ 0 := by rintro rfl; simp at h; omega
  have HH := mul_le_mul (lower_bound hA hn.1) (lower_bound hB hn.2) (by decide : (0 : ℤ) ≤ 4)
    (norm_nonneg (by decide) a)
  omega

/-- **Two irreducible factorizations of six.** In $\mathbb Z[\sqrt{-5}]$ one has
$6=2\cdot3=(1+\sqrt{-5})(1-\sqrt{-5})$. All four factors are irreducible, but $2$ is
associated to neither factor in the second product. In particular $2$ is not prime.

Source: M. Baker, [*Algebraic Number Theory Course Notes*](https://www.math.hawaii.edu/~pavel/ANT_Matt_Baker.pdf),
Fall 2006, ch. 1, §2.7, equation (1.2), p. 16; Appendix A, §1, example after Lemma A.1. -/
public theorem minus_five_irreducible_factorizations :
    let t := (⟨0,1⟩ : ℤ√(-5 : ℤ))
    (6 : ℤ√(-5 : ℤ)) = 2*3 ∧ 2*3 = (1+t)*(1-t) ∧ Irreducible (2 : ℤ√(-5 : ℤ)) ∧
      Irreducible (3 : ℤ√(-5 : ℤ)) ∧ Irreducible (1+t) ∧ Irreducible (1-t) ∧
      ¬Associated 2 (1+t) ∧ ¬Associated 2 (1-t) ∧ ¬Prime (2 : ℤ√(-5 : ℤ)) := by
  let t : R := ⟨0,1⟩
  have hp : (2 : R)*3 = (1+t)*(1-t) := by decide
  have nd (z : R) (hz : z.im = 1 ∨ z.im = -1) : ¬ (2 : R) ∣ z := by
    rintro ⟨b,hb⟩; rw [two_mul] at hb
    have H := congrArg im hb; change z.im = b.im+b.im at H; omega
  refine ⟨by decide, hp, small_atom (by decide) (by decide), small_atom (by decide) (by decide),
    small_atom (by decide) (by decide), small_atom (by decide) (by decide), ?_, ?_, ?_⟩
  · intro h; exact (by decide : norm (2:R) ≠ norm (1+t)) (norm_eq_of_associated (by decide) h)
  · intro h; exact (by decide : norm (2:R) ≠ norm (1-t)) (norm_eq_of_associated (by decide) h)
  · intro H; rcases H.dvd_or_dvd (show (2 : R) ∣ (1+t)*(1-t) from hp ▸ dvd_mul_right 2 3) with h | h
    · exact nd _ (.inl (by decide)) h
    · exact nd _ (.inr (by decide)) h

end Zsqrtd
