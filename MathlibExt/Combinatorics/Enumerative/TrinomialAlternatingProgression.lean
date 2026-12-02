/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import MathlibExt.NumberTheory.TrinomialCoefficient
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Int.ModEq
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic.ComputeDegree
import MathlibExt.Combinatorics.Enumerative.TrinomialEvenGenerating

/-!
# Alternating trinomial sums along arithmetic progressions

For an even step `b` and a residue representative `x < b`, average the trinomial row polynomial
at the roots of `X ^ b + 1`, with a phase shift by `-x`. Orthogonality removes the other residues,
and a shift by `b` changes the sign. Taking real parts gives the cosine formula.

## References

* Yassine Otmani, *The 2-Pascal Triangle and a Related Riordan Array*, Journal of Integer
  Sequences 28 (2025), Article 25.3.5, pp. 1–29, Corollary 11 (p. 11), using the residue
  convention in Theorem 9 (pp. 9–10).
  <https://cs.uwaterloo.ca/journals/JIS/VOL28/Otmani/otmani10.html>
* `MathlibExt.Combinatorics.Enumerative.TrinomialEvenGenerating`, `eval_trinomial_row`, for
  evaluation of the row polynomial.
-/

namespace MetaMathlibExt

open Finset Complex Polynomial

private noncomputable def phase (t : ℝ) : ℂ := exp ((t : ℂ) * I)

private theorem phase_add (s t : ℝ) : phase (s + t) = phase s * phase t := by
  simp only [phase, ofReal_add, add_mul, exp_add]

private theorem phase_ne_zero (t : ℝ) : phase t ≠ 0 := exp_ne_zero _

private theorem phase_zpow (t : ℝ) (m : ℤ) : phase t ^ m = phase ((m : ℝ) * t) := by
  rw [phase, phase, ofReal_mul, ofReal_intCast, mul_assoc, exp_int_mul]

private theorem phase_pow (t : ℝ) (m : ℕ) : phase t ^ m = phase ((m : ℝ) * t) := by
  rw [phase, phase, ofReal_mul, ofReal_natCast, mul_assoc, exp_nat_mul]

private theorem sum_phase_zpow (b : ℕ) (hb : b ≠ 0) (m : ℤ) :
    (∑ j ∈ Icc 1 b, phase (Real.pi * (2 * j + 1) / b) ^ m) =
      if (b : ℤ) ∣ m then (b : ℂ) * phase (Real.pi / b) ^ m else 0 := by
  let s := phase (Real.pi / b)
  let w := phase (2 * Real.pi / b)
  have hw : IsPrimitiveRoot w b := by
    convert isPrimitiveRoot_exp b hb using 1
    simp only [w, phase, ofReal_div, ofReal_mul, ofReal_ofNat, ofReal_natCast]
    congr 1
    ring
  have hterm (j : ℕ) : phase (Real.pi * (2 * j + 1) / b) = s * w ^ j := by
    rw [phase_pow, ← phase_add]
    congr 1
    ring
  calc
    _ = s ^ m * ∑ j ∈ Icc 1 b, (w ^ m) ^ j := by
      rw [mul_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [hterm, mul_zpow, ← zpow_natCast, ← zpow_mul, mul_comm (j : ℤ), zpow_mul, zpow_natCast]
    _ = _ := by
      by_cases h : (b : ℤ) ∣ m
      · rw [ite_eq_left h, (hw.zpow_eq_one_iff_dvd m).2 h]
        simp [s, Nat.card_Icc, mul_comm]
      · rw [ite_eq_right h]
        have hpow : (w ^ m) ^ b = 1 := by
          rw [← zpow_natCast, ← zpow_mul, mul_comm m, zpow_mul, zpow_natCast, hw.pow_eq_one]
          simp
        have hgeom : ∑ j ∈ Icc 1 b, (w ^ m) ^ j = 0 := by
          rw [← Finset.Ico_succ_right_eq_Icc]
          change (∑ j ∈ Ico 1 (b + 1), (w ^ m) ^ j) = 0
          rw [← mul_left_inj' (sub_ne_zero.mpr
            (mt (hw.zpow_eq_one_iff_dvd m).1 h)), geom_sum_Ico_mul _ (by omega), pow_succ, hpow]
          simp
        rw [hgeom, mul_zero]

private theorem re_phase_trinomial (θ : ℝ) (n x : ℕ) :
    (phase θ ^ (-(x : ℤ)) * (1 + phase θ + phase θ ^ 2) ^ n).re =
      Real.cos (((n : ℝ) - x) * θ) * (1 + 2 * Real.cos θ) ^ n := by
  let u := phase θ
  have hcos : (2 : ℂ) * (Real.cos θ : ℂ) = u + u⁻¹ := by
    rw [ofReal_cos, Complex.cos]
    simp only [u, phase, ← exp_neg, neg_mul]
    ring
  have hfactor : 1 + u + u ^ 2 = u * (1 + 2 * (Real.cos θ : ℂ)) := by
    rw [hcos]
    have hu : u * u⁻¹ = 1 := mul_inv_cancel₀ (phase_ne_zero θ)
    linear_combination -hu
  rw [hfactor, mul_pow, ← mul_assoc, ← zpow_natCast u n, ← zpow_add₀ (phase_ne_zero θ),
    phase_zpow]
  have hcast : ((↑(1 + 2 * Real.cos θ) : ℂ)) = 1 + 2 * (Real.cos θ : ℂ) := by
    simp only [ofReal_add, ofReal_one, ofReal_mul, ofReal_ofNat]
  simp only [Int.cast_add, Int.cast_neg, Int.cast_natCast]
  rw [show -(x : ℝ) + n = n - x by ring, ← hcast, ← ofReal_pow, mul_re,
    ofReal_re, ofReal_im, mul_zero, sub_zero]
  simp only [phase, exp_mul_I, ← ofReal_cos, ← ofReal_sin, add_re, ofReal_re, mul_re,
    I_re, I_im, ofReal_im, mul_zero, zero_mul, sub_zero, add_zero]

private theorem trinomialCoefficient_vanishes (n l : ℕ) (hl : 2 * n < l) :
    trinomialCoefficient n l = 0 := by
  change ((1 + X + X ^ 2 : ℕ[X]) ^ n).coeff l = 0
  apply coeff_eq_zero_of_natDegree_lt
  refine lt_of_le_of_lt ?_ hl
  rw [Nat.mul_comm]
  compute_degree

-- The weighted evaluation expands into one filter value for each coefficient.
private theorem weighted_trinomial_evaluation (n x : ℕ) (u : ℂ) (hu : u ≠ 0) :
    u ^ (-(x : ℤ)) * (1 + u + u ^ 2) ^ n =
      ∑ l ∈ range (2 * n + 1), (trinomialCoefficient n l : ℂ) * u ^ ((l : ℤ) - x) := by
  rw [eval_trinomial_row, show 2 * (n + 1) = (2 * n + 1) + 1 by omega, sum_range_succ,
    trinomialCoefficient_vanishes _ _ (by omega), Nat.cast_zero, zero_mul, add_zero, mul_sum]
  refine sum_congr rfl fun l _ => ?_
  rw [sub_eq_add_neg, zpow_add₀ hu, zpow_natCast]
  ring

private theorem sum_phase_coeff (b x l : ℕ) (hxb : x < b) :
    (∑ j ∈ Icc 1 b, phase (Real.pi * (2 * j + 1) / b) ^ ((l : ℤ) - x)) =
      if l % b = x then (b : ℂ) * (-1) ^ (l / b) else 0 := by
  have hb : b ≠ 0 := by omega
  have hdiv : (b : ℤ) ∣ (l : ℤ) - x ↔ l % b = x := by
    rw [← Int.modEq_iff_dvd]
    change (x : ℤ) % (b : ℤ) = (l : ℤ) % (b : ℤ) ↔ _
    simp only [← Int.natCast_emod, Nat.mod_eq_of_lt hxb, Int.natCast_inj, eq_comm]
  simp only [sum_phase_zpow b hb, hdiv]
  by_cases hl : l % b = x
  · rw [ite_eq_left hl, ite_eq_left hl]
    have hindex : l = x + b * (l / b) := by simpa [hl] using (Nat.mod_add_div l b).symm
    have hdiff : (l : ℤ) - x = (b : ℤ) * ((l / b : ℕ) : ℤ) := by
      exact sub_eq_of_eq_add (by exact_mod_cast (show l = b * (l / b) + x by omega))
    have hs : phase (Real.pi / b) ^ b = -1 := by
      have hbR : (b : ℝ) ≠ 0 := by exact_mod_cast hb
      rw [phase_pow, show (b : ℝ) * (Real.pi / b) = Real.pi by field_simp, phase, exp_pi_mul_I]
    rw [hdiff, zpow_mul]
    simp only [zpow_natCast, hs]
  · rw [ite_eq_right hl, ite_eq_right hl]

-- Passing from the filtered indices to the progression, then padding with zero coefficients.
private theorem sum_filtered_trinomial (n x b : ℕ) (hxb : x < b) :
    (∑ l ∈ range (2 * n + 1), (trinomialCoefficient n l : ℂ) *
      (if l % b = x then (b : ℂ) * (-1) ^ (l / b) else 0)) =
      (b : ℂ) * ∑ k ∈ range (2 * n + 1),
        (trinomialCoefficient n (x + b * k) : ℂ) * (-1) ^ k := by
  have hb : 0 < b := by omega
  simp_rw [mul_ite, mul_zero, ← sum_filter, mul_sum]
  calc
    _ = ∑ k ∈ (range (2 * n + 1)).filter (fun k => x + b * k < 2 * n + 1),
        (b : ℂ) * ((trinomialCoefficient n (x + b * k) : ℂ) * (-1) ^ k) := by
      refine sum_nbij' (fun l => l / b) (fun k => x + b * k) ?_ ?_ ?_ ?_ ?_
      · intro l hl
        simp only [mem_filter, mem_range] at hl ⊢
        refine ⟨lt_of_le_of_lt (Nat.div_le_self l b) hl.1, ?_⟩
        simpa only [← hl.2, Nat.mod_add_div] using hl.1
      · intro k hk
        simp only [mem_filter, mem_range] at hk ⊢
        exact ⟨hk.2, by simp [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hxb]⟩
      · intro l hl
        have hm := (mem_filter.mp hl).2
        rw [← hm, Nat.mod_add_div]
      · intro k _
        rw [Nat.add_mul_div_left _ _ hb, Nat.div_eq_of_lt hxb, zero_add]
      · intro l hl
        have hm := (mem_filter.mp hl).2
        rw [← hm, Nat.mod_add_div]
        ring
    _ = _ := by
      apply sum_subset (filter_subset _ _) fun k hkRange hk => ?_
      have hlarge : 2 * n < x + b * k := by
        by_contra! hle
        exact hk (mem_filter.mpr ⟨hkRange, by omega⟩)
      rw [trinomialCoefficient_vanishes _ _ hlarge]
      simp

/-- **Alternating sums of trinomial coefficients in an arithmetic progression.** Write
$\binom{n}{k}_2$ for the trinomial coefficient, the coefficient of $t^k$ in $(1 + t + t^2)^n$.
For natural numbers $n$, $x$, $b$ with $b$ even and $x < b$,

$$\sum_{k=0}^{2n} (-1)^k \binom{n}{x + bk}_2 = \frac{1}{b} \sum_{j=1}^{b}
\cos\frac{\pi(n - x)(1 + 2j)}{b} \left(1 + 2\cos\frac{\pi(2j + 1)}{b}\right)^n.$$

The paper sums over all $k \ge 0$ (the terms with $k > 2n$ vanish) and does not state
$x < b$; without it the identity fails: for $n = 3$ and $b = x = 2$ the left side is $1$ and
the right side is $0$.

Source: Yassine Otmani, *The 2-Pascal Triangle and a Related Riordan Array*, Journal of
Integer Sequences 28 (2025), Article 25.3.5, Corollary 11 (`jis-2025-25.3.5-cor-11`). -/
public theorem sum_trinomialCoefficient_arith_prog_alternating (n x b : ℕ)
    (hb : Even b) (hxb : x < b) :
    ∑ k ∈ Finset.range (2 * n + 1), (trinomialCoefficient n (x + b * k) : ℝ) * (-1) ^ k =
      1 / b * ∑ j ∈ Finset.Icc 1 b,
        Real.cos (Real.pi * ((n : ℝ) - x) * (1 + 2 * j) / b) *
          (1 + 2 * Real.cos (Real.pi * (2 * j + 1) / b)) ^ n := by
  let θ (j : ℕ) : ℝ := Real.pi * (2 * j + 1) / b
  have hsum :
      (∑ j ∈ Icc 1 b, phase (θ j) ^ (-(x : ℤ)) * (1 + phase (θ j) + phase (θ j) ^ 2) ^ n) =
        (b : ℂ) * ∑ k ∈ range (2 * n + 1),
          (trinomialCoefficient n (x + b * k) : ℂ) * (-1) ^ k := by
    simp_rw [weighted_trinomial_evaluation n x _ (phase_ne_zero _)]
    rw [sum_comm]
    simp_rw [← mul_sum, θ, sum_phase_coeff b x _ hxb]
    exact sum_filtered_trinomial n x b hxb
  have hre := congrArg Complex.re hsum
  have hcast :
      (∑ k ∈ range (2 * n + 1), (trinomialCoefficient n (x + b * k) : ℂ) * (-1) ^ k) =
        ((∑ k ∈ range (2 * n + 1),
          (trinomialCoefficient n (x + b * k) : ℝ) * (-1) ^ k : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [hcast, ← Complex.ofReal_natCast b, ← Complex.ofReal_mul, Complex.ofReal_re] at hre
  simp only [Complex.re_sum, re_phase_trinomial] at hre
  have hbR : (b : ℝ) ≠ 0 := by
    obtain ⟨m, rfl⟩ := hb
    exact_mod_cast (show m + m ≠ 0 by omega)
  rw [one_div, ← div_eq_inv_mul, eq_div_iff hbR, mul_comm]
  have hangle (j : ℕ) : ((n : ℝ) - x) * θ j = Real.pi * ((n : ℝ) - x) * (1 + 2 * j) / b := by
    dsimp only [θ]
    ring
  simpa only [hangle, θ] using hre.symm

end MetaMathlibExt
