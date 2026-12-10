/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.TwoComplexity
import MathlibExt.NumberTheory.TwoComplexityMax

/-!
# Logarithmic bounds for the `l`-complexity

The theorem `logb_le_complexityL_le` bounds the `l`-complexity of a positive multiple of
`l > 1` between the base-`l` real logarithm and `l` times that logarithm minus one. The lower
bound follows from the largest value built from a fixed number of copies, and the upper bound
by strong induction on `n`: when `n = l * m` with `m < l`, `n` is a sum of `m` copies of `l`;
when `l ∣ m`, `n` is built from the smaller multiple `m` times `l`; otherwise `n` is built
from the smaller multiple `l * (m / l)` times `l`, plus `m % l` copies of `l`.

Source: Pengcheng Zhang, "The 2-Complexity of Even Positive Integers", *INTEGERS* 24 (2024),
Article A109 (<https://math.colgate.edu/~integers/vol24.html>), Proposition 1.
-/

set_option autoImplicit false

namespace MathlibExt.NumberTheory.TwoComplexityWanted

private theorem canBuild_mul_left (l m : ℕ) (hm : 0 < m) : CanBuild l m (l * m) := by
  induction m, hm using Nat.le_induction with
  | base => simpa using (CanBuild.base (l := l))
  | succ m _ ih =>
    have h : l * (m + 1) = l * m + l := by ring
    rw [h]
    exact ih.add CanBuild.base

private theorem logb_mul_self_add (l a : ℕ) (hl : 1 < l) (ha : 1 ≤ a) :
    Real.logb l (l * a : ℕ) = 1 + Real.logb l a := by
  have hlR : (1 : ℝ) < (l : ℝ) := by exact_mod_cast hl
  have hl0 : (l : ℝ) ≠ 0 := by exact_mod_cast (by omega : l ≠ 0)
  have ha0 : (a : ℝ) ≠ 0 := by exact_mod_cast (by omega : a ≠ 0)
  rw [Nat.cast_mul, Real.logb_mul hl0 ha0, Real.logb_self_eq_one hlR]

private theorem logb_le_of_mul_le (l a b : ℕ) (hl : 1 < l) (ha : 1 ≤ a)
    (hab : l * a ≤ b) : 1 + Real.logb l a ≤ Real.logb l b := by
  have hlR : (1 : ℝ) < (l : ℝ) := by exact_mod_cast hl
  rw [← logb_mul_self_add l a hl ha]
  refine Real.logb_le_logb_of_le hlR ?_ (by exact_mod_cast hab)
  have hpos : 0 < l * a := mul_pos (by omega : 0 < l) (by omega : 0 < a)
  exact_mod_cast hpos

private theorem exists_canBuild_le_logb (l n : ℕ) (hl : 1 < l)
    (hln : l ∣ n) (hn : 1 ≤ n) :
    ∃ k : ℕ, CanBuild l k n ∧ (k : ℝ) ≤ (l : ℝ) * Real.logb l n - 1 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    obtain ⟨m, rfl⟩ := hln
    have hm0 : m ≠ 0 := by
      rintro rfl
      simp at hn
    have hm : 1 ≤ m := by omega
    have hlR : (1 : ℝ) < (l : ℝ) := by exact_mod_cast hl
    have hl0R : (0 : ℝ) < (l : ℝ) := by exact_mod_cast (by omega : 0 < l)
    have hl2R : (2 : ℝ) ≤ (l : ℝ) := by exact_mod_cast (by omega : 2 ≤ l)
    by_cases hm_lt : m < l
    · refine ⟨m, canBuild_mul_left l m (by omega), ?_⟩
      have hlm : l ≤ l * m := by
        have h := Nat.mul_le_mul_left l hm
        simpa using h
      have hlog1 : (1 : ℝ) ≤ Real.logb l (l * m : ℕ) := by
        have hle : (l : ℝ) ≤ ((l * m : ℕ) : ℝ) := by exact_mod_cast hlm
        have h := Real.logb_le_logb_of_le hlR hl0R hle
        rwa [Real.logb_self_eq_one hlR] at h
      have hml : (m : ℝ) ≤ (l : ℝ) - 1 := by
        have hle : m + 1 ≤ l := by omega
        have h' : ((m + 1 : ℕ) : ℝ) ≤ (l : ℝ) := by exact_mod_cast hle
        push_cast at h'
        linarith
      have hle2 : (l : ℝ) ≤ (l : ℝ) * Real.logb l (l * m : ℕ) :=
        le_mul_of_one_le_right (le_of_lt hl0R) hlog1
      linarith [hml, hle2]
    have hm_le : l ≤ m := by omega
    by_cases hdiv : l ∣ m
    · have h2m : m < 2 * m := by omega
      have hle : 2 * m ≤ l * m := Nat.mul_le_mul_right m (by omega : 2 ≤ l)
      have hmlt : m < l * m := by omega
      have hm1 : 1 ≤ m := by omega
      obtain ⟨k', hk', hbound'⟩ := ih m hmlt hdiv hm1
      refine ⟨1 + k', CanBuild.base.mul hk', ?_⟩
      have hlog_eq := logb_mul_self_add l m hl hm1
      have hexpand : (l : ℝ) * (1 + Real.logb l m) = l + (l : ℝ) * Real.logb l m := by ring
      rw [hlog_eq, hexpand]
      push_cast
      linarith [hbound', hl2R]
    · have hde := Nat.div_add_mod m l
      have hmod_lt : m % l < l := Nat.mod_lt m (by omega : 0 < l)
      have hmod_ne : m % l ≠ 0 := by
        rintro h
        apply hdiv
        exact ⟨(m / l : ℕ), by omega⟩
      have hr : 1 ≤ m % l := by omega
      have hdiv_le : l * (m / l) ≤ m := by omega
      have hq : 1 ≤ ((m / l) : ℕ) := by
        by_contra h
        have h0 : ((m / l) : ℕ) = 0 := Nat.lt_one_iff.mp (lt_of_not_ge h)
        rw [h0, mul_zero, zero_add] at hde
        omega
      have hn0 : 0 < l * (m / l) := mul_pos (by omega : 0 < l) (by omega : 0 < ((m / l) : ℕ))
      have hn' : 1 ≤ l * (m / l) := by omega
      have hmlt : m < l * m := by
        have h2m : m < 2 * m := by omega
        have hle : 2 * m ≤ l * m := Nat.mul_le_mul_right m (by omega : 2 ≤ l)
        omega
      have hlt : l * (m / l) < l * m := by omega
      obtain ⟨k', hk', hbound'⟩ := ih (l * (m / l)) hlt (dvd_mul_right l (m / l)) hn'
      have hbuild1 : CanBuild l (k' + 1) ((l * (m / l)) * l) := hk'.mul CanBuild.base
      have hbuild2 : CanBuild l (m % l) (l * (m % l)) :=
        canBuild_mul_left l _ (by omega)
      have hadd := hbuild1.add hbuild2
      have heq : (l * (m / l)) * l + l * (m % l) = l * m := by
        conv_rhs => rw [← Nat.div_add_mod m l]
        ring
      refine ⟨(k' + 1) + m % l, by simpa only [heq] using hadd, ?_⟩
      have hle : l * (l * (m / l)) ≤ l * m := Nat.mul_le_mul_left l hdiv_le
      have hstep : 1 + Real.logb l (l * (m / l) : ℕ) ≤ Real.logb l (l * m : ℕ) :=
        logb_le_of_mul_le l _ _ hl hn' hle
      have hmul : (l : ℝ) * (1 + Real.logb l (l * (m / l) : ℕ))
          ≤ (l : ℝ) * Real.logb l (l * m : ℕ) :=
        mul_le_mul_of_nonneg_left hstep (le_of_lt hl0R)
      have hmul' : (l : ℝ) + (l : ℝ) * Real.logb l (l * (m / l) : ℕ)
          ≤ (l : ℝ) * Real.logb l (l * m : ℕ) := by linear_combination hmul
      have hr_le : ((m % l : ℕ) : ℝ) ≤ (l : ℝ) - 1 := by
        have hle' : m % l + 1 ≤ l := by omega
        have h' : ((m % l + 1 : ℕ) : ℝ) ≤ (l : ℝ) := by exact_mod_cast hle'
        push_cast at h'
        linarith
      simp only [Nat.cast_add, Nat.cast_one]
      linarith [hbound', hmul', hr_le]

/-- **Logarithmic bounds for the $l$-complexity.** Write $\|n\|_l$ for the $l$-complexity of
$n$. Let $l > 1$ be a natural number and let $n$ be a positive multiple of $l$. Then
$\log_l n \le \|n\|_l \le l \log_l n - 1$, where $\log_l$ is the real logarithm to base $l$.

Source: Pengcheng Zhang, "The 2-Complexity of Even Positive
Integers", Proposition 1. -/
public theorem logb_le_complexityL_le (l n : ℕ) (hl : 1 < l)
    (hln : l ∣ n) (hn : 1 ≤ n) :
    Real.logb l n ≤ (complexityL l n : ℝ) ∧
      (complexityL l n : ℝ) ≤ l * Real.logb l n - 1 := by
  have hlR : (1 : ℝ) < (l : ℝ) := by exact_mod_cast hl
  obtain ⟨k, hk, hbound⟩ := exists_canBuild_le_logb l n hl hln hn
  refine ⟨?_, (show (complexityL l n : ℝ) ≤ k by exact_mod_cast complexityL_min_le hk).trans hbound⟩
  have hmin := complexityL_spec ⟨k, hk⟩
  have hmax := (canBuild_max l (complexityL l n) hl hmin.one_le).2 n hmin
  calc Real.logb (l : ℝ) (n : ℝ) ≤ Real.logb (l : ℝ) (((l ^ complexityL l n : ℕ)) : ℝ) :=
        Real.logb_le_logb_of_le hlR (by exact_mod_cast (by omega : 0 < n))
          (by exact_mod_cast hmax)
    _ = (complexityL l n : ℝ) := by
        rw [Nat.cast_pow, Real.logb_pow, Real.logb_self_eq_one hlR, mul_one]

end MathlibExt.NumberTheory.TwoComplexityWanted
