/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Numerical.FloatingPoint
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Nearest rounding of binary sums and differences

The result uses the existing unbounded-exponent binary model. It applies to every nearest
representable value, so it does not depend on a tie-breaking rule.

Source: J. R. Shewchuk, *Adaptive Precision Floating-Point Arithmetic and Fast Robust
Geometric Predicates*, report CMU-CS-96-140R (1997), §2.2, Lemma 1 and Corollary 2,
[printed p. 5](https://people.eecs.berkeley.edu/~jrs/papers/robustr.pdf#page=9).
-/

namespace Cslib.Algorithms.Lean.FloatingPoint

/-- A product `m * 2 ^ e'` with `e ≤ e'` is an integer multiple of `2 ^ e`. -/
private theorem exists_mul_two_zpow_of_le (m : ℤ) {e e' : ℤ} (h : e ≤ e') :
    ∃ k : ℤ, (m : ℝ) * 2 ^ e' = k * 2 ^ e := by
  refine ⟨m * 2 ^ (e' - e).toNat, ?_⟩
  have h2 : (2 : ℝ) ^ e' = 2 ^ ((e' - e).toNat : ℤ) * 2 ^ e := by
    rw [← zpow_add₀ two_ne_zero]
    congr 1
    omega
  rw [h2, zpow_natCast]
  push_cast
  ring

/-- The roundoff error of a nearest rounding of a sum of two floats is at most the smaller
magnitude and is a float. Both floats and the rounded value are integer multiples of `2 ^ e` for
the smaller exponent `e`: the rounded value is, since otherwise it would be smaller than half of
`2 ^ (p + e)` while the sum is either a float or at least `2 ^ (p + e)` in magnitude, and then
`fl` would round the sum strictly closer. -/
private theorem roundoff_add (p : ℕ) (hp : 1 ≤ p) (a b : ℝ) (ha : IsFloat p a)
    (hb : IsFloat p b) (r : ℝ) (hr : IsFloat p r)
    (hnear : ∀ f : ℝ, IsFloat p f → |r - (a + b)| ≤ |f - (a + b)|) :
    |r - (a + b)| ≤ min |a| |b| ∧ IsFloat p (r - (a + b)) := by
  have hle_b : |r - (a + b)| ≤ |b| := by
    have h := hnear a ha
    rwa [show a - (a + b) = -b by ring, abs_neg] at h
  have hle_a : |r - (a + b)| ≤ |a| := by
    have h := hnear b hb
    rwa [show b - (a + b) = -a by ring, abs_neg] at h
  refine ⟨le_min hle_a hle_b, ?_⟩
  obtain ⟨ma, ea, hma, rfl⟩ := ha
  obtain ⟨mb, eb, hmb, rfl⟩ := hb
  obtain ⟨mr, er, hmr, rfl⟩ := hr
  have h2e : ∀ e : ℤ, (0 : ℝ) < 2 ^ e := fun e => zpow_pos two_pos e
  obtain ⟨A, hA⟩ := exists_mul_two_zpow_of_le ma (min_le_left ea eb)
  obtain ⟨B, hB⟩ := exists_mul_two_zpow_of_le mb (min_le_right ea eb)
  set e := min ea eb with he
  set s : ℝ := (ma : ℝ) * 2 ^ ea + mb * 2 ^ eb with hsdef
  have hs : s = ((A + B : ℤ) : ℝ) * 2 ^ e := by
    rw [hsdef, hA, hB]
    push_cast
    ring
  have hkey : ∃ k : ℤ, (mr : ℝ) * 2 ^ er = k * 2 ^ e := by
    by_cases her : e ≤ er
    · exact exists_mul_two_zpow_of_le mr her
    · replace her : er < e := not_le.mp her
      by_cases hM : |A + B| < 2 ^ p
      · have hsf : IsFloat p s := ⟨A + B, e, hM, hs⟩
        have h0 := hnear s hsf
        rw [sub_self, abs_zero] at h0
        have hrs : (mr : ℝ) * 2 ^ er - s = 0 := abs_nonpos_iff.mp h0
        exact ⟨A + B, by rw [← hs]; linarith⟩
      · replace hM : 2 ^ p ≤ |A + B| := not_lt.mp hM
        exfalso
        have hT : (2 : ℝ) ^ p * 2 ^ e ≤ |s| := by
          rw [hs, abs_mul, abs_of_pos (h2e e)]
          have hM' : (2 : ℝ) ^ p ≤ |((A + B : ℤ) : ℝ)| := by exact_mod_cast hM
          exact mul_le_mul_of_nonneg_right hM' (h2e e).le
        have hR : |(mr : ℝ) * 2 ^ er| < 2 ^ p * 2 ^ e / 2 := by
          rw [abs_mul, abs_of_pos (h2e er)]
          have hmr' : |(mr : ℝ)| < 2 ^ p := by exact_mod_cast hmr
          have her' : (2 : ℝ) ^ er ≤ 2 ^ (e - 1) :=
            zpow_le_zpow_right₀ (by norm_num) (by omega)
          rw [zpow_sub_one₀ two_ne_zero] at her'
          calc |(mr : ℝ)| * 2 ^ er ≤ |(mr : ℝ)| * (2 ^ e * 2⁻¹) :=
                mul_le_mul_of_nonneg_left her' (abs_nonneg _)
            _ < 2 ^ p * (2 ^ e * 2⁻¹) :=
                mul_lt_mul_of_pos_right hmr' (by positivity)
            _ = 2 ^ p * 2 ^ e / 2 := by ring
        have hfl := abs_fl_sub_le (p := p) s
        have hu : (2 : ℝ) ^ (-(p : ℤ)) ≤ 1 / 2 := by
          rw [zpow_neg, zpow_natCast]
          have h2p : (2 : ℝ) ≤ 2 ^ p := by
            calc (2 : ℝ) = 2 ^ 1 := by norm_num
              _ ≤ 2 ^ p := pow_le_pow_right₀ (by norm_num) hp
          rw [one_div]
          exact inv_anti₀ (by norm_num) h2p
        have hD : |fl p s - s| ≤ |s| / 2 := by
          have := mul_le_mul_of_nonneg_right hu (abs_nonneg s)
          linarith
        have hE : |s| - |(mr : ℝ) * 2 ^ er| ≤ |(mr : ℝ) * 2 ^ er - s| := by
          have := abs_sub_abs_le_abs_sub s ((mr : ℝ) * 2 ^ er)
          rw [abs_sub_comm] at this
          exact this
        have hnear' := hnear _ (isFloat_fl hp s)
        linarith
  obtain ⟨k, hk⟩ := hkey
  have hdiff : (mr : ℝ) * 2 ^ er - s = ((k - (A + B) : ℤ) : ℝ) * 2 ^ e := by
    rw [hk, hs]
    push_cast
    ring
  refine ⟨k - (A + B), e, ?_, hdiff⟩
  have hmin : min |(ma : ℝ) * 2 ^ ea| |(mb : ℝ) * 2 ^ eb| < 2 ^ p * 2 ^ e := by
    rcases min_choice ea eb with h | h
    · have hma' : |(ma : ℝ)| < 2 ^ p := by exact_mod_cast hma
      have : |(ma : ℝ) * 2 ^ ea| < 2 ^ p * 2 ^ e := by
        rw [abs_mul, abs_of_pos (h2e ea), he, h]
        exact mul_lt_mul_of_pos_right hma' (h2e ea)
      exact lt_of_le_of_lt (min_le_left _ _) this
    · have hmb' : |(mb : ℝ)| < 2 ^ p := by exact_mod_cast hmb
      have : |(mb : ℝ) * 2 ^ eb| < 2 ^ p * 2 ^ e := by
        rw [abs_mul, abs_of_pos (h2e eb), he, h]
        exact mul_lt_mul_of_pos_right hmb' (h2e eb)
      exact lt_of_le_of_lt (min_le_right _ _) this
  have hlt : |((k - (A + B) : ℤ) : ℝ)| * 2 ^ e < 2 ^ p * 2 ^ e := by
    rw [← abs_of_pos (h2e e), ← abs_mul, ← hdiff, abs_of_pos (h2e e)]
    exact lt_of_le_of_lt (le_min hle_a hle_b) hmin
  have := lt_of_mul_lt_mul_right hlt (h2e e).le
  exact_mod_cast this

/-- **The roundoff error of a binary sum or difference is small and representable.** For
$p$-bit floats $a,b$, the signed error of any nearest $p$-bit rounding of $a+b$ has magnitude
at most $\min(|a|,|b|)$ and is itself a $p$-bit float. The same holds for $a-b$. Exponents
are unbounded, and either nearest value is allowed in a tie. -/
public theorem abs_nearest_roundoff_le_min_and_isFloat (p : ℕ) (hp : 1 ≤ p)
    (a b : ℝ) (ha : IsFloat p a) (hb : IsFloat p b) :
    (∀ r : ℝ, IsFloat p r →
      (∀ f : ℝ, IsFloat p f → |r - (a + b)| ≤ |f - (a + b)|) →
        |r - (a + b)| ≤ min |a| |b| ∧ IsFloat p (r - (a + b))) ∧
    (∀ r : ℝ, IsFloat p r →
      (∀ f : ℝ, IsFloat p f → |r - (a - b)| ≤ |f - (a - b)|) →
        |r - (a - b)| ≤ min |a| |b| ∧ IsFloat p (r - (a - b))) := by
  refine ⟨fun r hr hnear => roundoff_add p hp a b ha hb r hr hnear, fun r hr hnear => ?_⟩
  obtain ⟨mb, eb, hmb, rfl⟩ := hb
  have hnb : IsFloat p (-((mb : ℝ) * 2 ^ eb)) :=
    ⟨-mb, eb, by rwa [abs_neg], by push_cast; ring⟩
  have h := roundoff_add p hp a _ ha hnb r hr (by simpa only [← sub_eq_add_neg] using hnear)
  simpa only [← sub_eq_add_neg, abs_neg] using h

end Cslib.Algorithms.Lean.FloatingPoint
