/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.SpecialFunctions.Gamma.RpowLowerBound
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Gamma bounds and change of base for iterated exponentials

For a base at least e, applying Gamma to a positive iterate of exponentiation
starting from the base gives a value larger than the next exponential iterate.
For real bases `a, b > exp (1 / exp 1)` and natural height `n > 0`, the height-`n`
tower with base `a` is a base-`b` iterate starting at some `c` with `1 < c ≤ b`.

## References

* Karol Gryszka, *Exponential versus Factorial Revisited*, Journal of Integer Sequences
  28 (2025), Article 25.2.8, Lemma 3, p. 3, and Lemma 11, p. 11.
  https://cs.uwaterloo.ca/journals/JIS/VOL28/Gryszka/gryszka23.pdf
* Karol Gryszka, *How to compare power towers?*, Lithuanian Mathematical Journal
  62 (2022), pp. 192–206, Theorem 27. The change-of-base proof uses its adjacent-tower
  bracketing and intermediate value argument for the interval `(1, b]`.
-/

namespace MetaMathlibExt

open Real

/-- **Gamma of an iterated exponential exceeds the next iterate.** Let $b \ge e$ and, for
$m \ge 0$, let $E_m(b, b)$ be the $m$-fold iterate of $x \mapsto b^x$ started at $b$, so that
$E_0(b, b) = b$ and $E_{m+1}(b, b) = b^{E_m(b, b)}$. Then for every integer $n > 0$,
$E_{n+1}(b, b) < \Gamma(E_n(b, b))$.

Source: Karol Gryszka, *Exponential versus Factorial Revisited*, Journal of Integer
Sequences 28 (2025), Article 25.2.8, Lemma 11 (`jis-2025-25.2.8-lem-11`). -/
public theorem iterate_rpow_succ_lt_Gamma_iterate_rpow {b : ℝ} (hb : Real.exp 1 ≤ b)
    {n : ℕ} (hn : 0 < n) :
    (fun x : ℝ => b ^ x)^[n + 1] b < Real.Gamma ((fun x : ℝ => b ^ x)^[n] b) := by
  let f (x : ℝ) := b ^ x
  let x := f^[n] b - 1
  have hb₂ : (5 / 2 : ℝ) ≤ b := by linarith [exp_one_gt_d9]
  have hb₁ : 1 ≤ b := by linarith
  have hb₀ : 0 < b := by positivity
  have hf : Monotone f := fun _ _ huv => rpow_le_rpow_of_exponent_le hb₁ huv
  have hfirst : b ≤ f b := by
    simpa only [f, rpow_one] using hf hb₁
  have hiter : b ^ b ≤ f^[n] b := by
    simpa only [Function.iterate_one, f] using hf.monotone_iterate_of_le_map hfirst hn
  -- Every positive iterate is at least b^(5/2), hence at least (3/2) * b².
  have hroot : (3 / 2 : ℝ) ≤ b ^ (1 / 2 : ℝ) := by
    rw [← sqrt_eq_rpow]
    exact le_sqrt_of_sq_le (by linarith [hb₂])
  have hlarge : (3 / 2 : ℝ) * b ^ 2 ≤ f^[n] b := calc
    _ ≤ b ^ (1 / 2 : ℝ) * b ^ 2 := mul_le_mul_of_nonneg_right hroot (sq_nonneg b)
    _ = b ^ (5 / 2 : ℝ) := by
      rw [← rpow_two, ← rpow_add hb₀]
      norm_num
    _ ≤ b ^ b := rpow_le_rpow_of_exponent_le hb₁ hb₂
    _ ≤ _ := hiter
  have hxlarge : (5 / 4 : ℝ) * b ^ 2 ≤ x := by
    dsimp only [x]
    nlinarith [sq_nonneg (b - 2)]
  have hx : 1 ≤ x := by nlinarith [sq_nonneg (b - 2)]
  have hbase : b * (1 + 1 / 4) ≤ x / exp 1 := by
    apply (le_div_iff₀ (exp_pos 1)).2
    calc
      b * (1 + 1 / 4) * exp 1 ≤ b * (1 + 1 / 4) * b :=
        mul_le_mul_of_nonneg_left hb (by positivity)
      _ = (5 / 4 : ℝ) * b ^ 2 := by ring
      _ ≤ x := hxlarge
  have hfactor : b ≤ (1 + 1 / 4 : ℝ) ^ x := calc
    _ ≤ 1 + x * (1 / 4) := by nlinarith [sq_nonneg (b - 2)]
    _ ≤ _ := one_add_mul_self_le_rpow_one_add (by norm_num) hx
  have harg : x + 1 = f^[n] b := sub_add_cancel _ _
  rw [Function.iterate_succ_apply']
  change b ^ (f^[n] b) < Gamma (f^[n] b)
  rw [← harg]
  calc
    b ^ (x + 1) = b ^ x * b := by rw [rpow_add hb₀, rpow_one]
    _ ≤ b ^ x * (1 + 1 / 4) ^ x := mul_le_mul_of_nonneg_left hfactor (by positivity)
    _ = (b * (1 + 1 / 4)) ^ x := by rw [mul_rpow hb₀.le (by norm_num)]
    _ ≤ (x / exp 1) ^ x := rpow_le_rpow (by positivity) hbase (zero_le_one.trans hx)
    _ < Gamma (x + 1) := div_exp_one_rpow_lt_Gamma_add_one hx

/-- **Power towers rewritten in another base.** Let $a, b > e^{1/e}$ be real numbers and $n > 0$
a natural number. Let $a \uparrow\uparrow n$ be the $n$-fold iterate of $x \mapsto a^x$ starting
at $1$, and $E_p(b, c)$ the $p$-fold iterate of $x \mapsto b^x$ starting at $c$. Then there are
a natural number $p$ and a real number $c$ with $1 < c \le b$ such that
$a \uparrow\uparrow n = E_p(b, c)$.

Source: Karol Gryszka, *Exponential versus Factorial Revisited*, Journal of Integer
Sequences 28 (2025), Article 25.2.8, Lemma 3 (`jis-2025-25.2.8-lem-3`), quoted from the
author's earlier paper. -/
public theorem exists_tetration_eq_iterate_rpow {a b : ℝ}
    (ha : Real.exp (1 / Real.exp 1) < a) (hb : Real.exp (1 / Real.exp 1) < b) {n : ℕ}
    (hn : 0 < n) :
    ∃ p : ℕ, ∃ c ∈ Set.Ioc 1 b, (fun x : ℝ => a ^ x)^[n] 1 = (fun x : ℝ => b ^ x)^[p] c := by
  classical
  have hthreshold : 1 < exp (1 / exp 1) := one_lt_exp_iff.mpr (by positivity)
  have ha₁ : 1 < a := hthreshold.trans ha
  have hb₁ : 1 < b := hthreshold.trans hb
  have hb₀ : 0 < b := zero_lt_one.trans hb₁
  have hlog : 1 / exp 1 < log b := (lt_log_iff_exp_lt hb₀).mpr hb
  let q := exp 1 * log b
  have hq : 1 < q := by
    simpa only [q, mul_comm (exp 1)] using (div_lt_iff₀ (exp_pos 1)).mp hlog
  let f : ℝ → ℝ := fun x => b ^ x
  -- A tangent bound for `exp` yields a geometric lower bound for the tower.
  have hgrowth (x : ℝ) : q * x ≤ f x := by
    have h := add_one_le_exp (log b * x - 1)
    rw [exp_sub] at h
    have h' := (le_div_iff₀ (exp_pos 1)).mp h
    change q * x ≤ b ^ x
    rw [rpow_def_of_pos hb₀]
    dsimp [q]
    convert h' using 1
    ring
  have hbound (m : ℕ) : q ^ m ≤ f^[m] 1 := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Function.iterate_succ_apply', pow_succ']
      exact (mul_le_mul_of_nonneg_left ih (zero_lt_one.trans hq).le).trans (hgrowth _)
  let t := (fun x : ℝ => a ^ x)^[n] 1
  have ha_mono : Monotone (fun x : ℝ => a ^ x) :=
    (strictMono_rpow_of_base_gt_one ha₁).monotone
  have ha_step : (1 : ℝ) ≤ a ^ (1 : ℝ) := by simpa only [rpow_one] using ha₁.le
  have ht : 1 < t := calc
    1 < a := ha₁
    _ ≤ t := by
      simpa only [Function.iterate_one, rpow_one] using
        ha_mono.monotone_iterate_of_le_map ha_step hn
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt t hq
  have hex : ∃ m, t ≤ f^[m] 1 := ⟨m, hm.le.trans (hbound m)⟩
  have hcross : t ≤ f^[Nat.find hex] 1 := Nat.find_spec hex
  have hnonzero : Nat.find hex ≠ 0 := by
    intro h
    rw [h, Function.iterate_zero_apply] at hcross
    exact ht.not_ge hcross
  obtain ⟨p, hp⟩ := Nat.exists_eq_succ_of_ne_zero hnonzero
  -- At the first crossing the two adjacent iterates bound the target.
  have hlo : f^[p] 1 < t := lt_of_not_ge (Nat.find_min hex (by omega : p < Nat.find hex))
  have hhi : t ≤ f^[p] b := by
    rw [hp, Function.iterate_succ_apply] at hcross
    simpa only [f, rpow_one] using hcross
  have hf : Continuous f := continuous_const_rpow hb₀.ne'
  obtain ⟨c, hc, hct⟩ := intermediate_value_Icc hb₁.le (hf.iterate p).continuousOn
    (show t ∈ Set.Icc (f^[p] 1) (f^[p] b) from ⟨hlo.le, hhi⟩)
  refine ⟨p, c, ⟨lt_of_le_of_ne hc.1 ?_, hc.2⟩, hct.symm⟩
  rintro rfl
  exact hlo.ne hct

end MetaMathlibExt
