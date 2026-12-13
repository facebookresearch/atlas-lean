/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # Cancellation between finitely many geometric sequences -/

public section

open Filter Finset
open scoped Topology ComplexConjugate

namespace Finset

variable {𝕜 ι : Type*} [NormedField 𝕜]

private lemma surviving_mode {p : 𝕜} (s : Finset ι) (r : ι → 𝕜)
    (hsep : ∀ i ∈ s, r i ≠ p) (a : ι → 𝕜) {b : 𝕜} (hb : b ≠ 0)
    (ht : Tendsto (fun n : ℕ => (∑ i ∈ s, a i * r i ^ n) + b * p ^ n) atTop (𝓝 0)) : ‖p‖ < 1 := by
  classical
  induction s using Finset.induction_on generalizing a b with
  | empty =>
    apply tendsto_pow_atTop_nhds_zero_iff_norm_lt_one.mp
    simpa [hb] using ht.const_mul b⁻¹
  | @insert j s hj ih =>
    have he := (ht.comp (tendsto_add_atTop_nat 1)).sub (ht.mul_const (r j))
    apply ih (fun i hi => hsep i (mem_insert_of_mem hi)) (fun i => a i * (r i - r j))
      (b := b * (p - r j)) (mul_ne_zero hb (sub_ne_zero.mpr (hsep j (mem_insert_self ..)).symm))
    rw [zero_mul, sub_zero] at he
    apply he.congr' (Eventually.of_forall fun n => ?_)
    dsimp only [Function.comp_apply]
    simp only [sum_insert hj, pow_succ, add_mul, Finset.sum_mul]
    have hsum : (∑ i ∈ s, a i * (r i - r j) * r i ^ n) =
        (∑ i ∈ s, a i * (r i ^ n * r i)) - ∑ i ∈ s, a i * r i ^ n * r j := by
      rw [← sum_sub_distrib]; exact sum_congr rfl fun i _ => by ring
    rw [hsum]; ring

/-- **Decay of a finite sum of geometric sequences with distinct bases.** Let $S$ be a finite
index set and let $a_i,r_i$ be elements of a normed field, with the $r_i$ pairwise distinct on
$S$. The sequence $\sum_{i\in S}a_i r_i^n$ tends to zero as $n\to\infty$ if and only if
$\|r_i\|<1$ for every $i\in S$ with $a_i\ne0$.

Source: proved here. -/
theorem tendsto_sum_mul_pow_zero_iff (s : Finset ι) (a r : ι → 𝕜) (hr : Set.InjOn r s) :
    Tendsto (fun n : ℕ => ∑ i ∈ s, a i * r i ^ n) atTop (𝓝 0) ↔
      ∀ i ∈ s, a i ≠ 0 → ‖r i‖ < 1 := by
  classical
  constructor
  · intro ht i hi ha
    apply surviving_mode (s.erase i) r (fun j hj he => (ne_of_mem_erase hj)
      (hr (mem_of_mem_erase hj) hi he)) a ha
    simpa only [sum_erase_add _ _ hi] using ht
  · intro h
    have hi (i : ι) (hm : i ∈ s) : Tendsto (fun n : ℕ => a i * r i ^ n) atTop (𝓝 0) := by
      by_cases hz : a i = 0
      · simp [hz]
      · simpa only [mul_zero] using
          (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (h i hm hz)).const_mul (a i)
    simpa using tendsto_finsetSum s hi

end Finset

namespace Complex

private lemma two_modes {r s A B : ℂ} (hrs : r ≠ s) (ha : A ≠ 0)
    (h : Tendsto (fun n : ℕ => A * r ^ n - B * s ^ n) atTop (𝓝 0)) : ‖r‖ < 1 := by
  let v : Bool → ℂ := fun i => if i then s else r
  let c : Bool → ℂ := fun i => if i then -B else A
  have hi : Function.Injective v := by intro i j; cases i <;> cases j <;> simp [v, hrs, hrs.symm]
  apply ((univ.tendsto_sum_mul_pow_zero_iff c v hi.injOn).mp ?_ false (mem_univ _) ha)
  simpa [v, c, Fintype.sum_bool, sub_eq_add_neg, add_comm] using h

/-- **Exact convergence disk for the reciprocal quadratic at any real center.** Fix $a\in\mathbb R$
and put $d=(a-i)^{-1}$ and $c_n=\operatorname{Im}(d(-d)^n)$. For complex $z$ and $L$, the
ordinary partial sums of $\sum_{n\ge0} c_n z^n$ tend to $L$ if and only if
$|z|<\sqrt{1+a^2}$ and $L=1/(1+(a+z)^2)$.

Source: Jiří Lebl, [*Basic Analysis II*](https://www.jirka.org/ra/realanal2.pdf), v6.3, §11.3,
Exercise 11.3.2, p. 161, asks for a power series at each real center and the radius at zero.
The exact complex convergence disk at every real center, including boundary divergence, is
proved here. -/
theorem tendsto_reciprocal_quadratic_partial_iff (a : ℝ) (z L : ℂ) :
    let d := ((a : ℂ) - I)⁻¹
    Tendsto (fun N : ℕ => ∑ n ∈ range N, ((d * (-d) ^ n).im : ℂ) * z ^ n) atTop (𝓝 L) ↔
      ‖z‖ < Real.sqrt (1 + a ^ 2) ∧ L = (1 + ((a : ℂ) + z) ^ 2)⁻¹ := by
  intro d
  let p := (a : ℂ) - I
  have hp : p ≠ 0 := by intro he; simpa [p] using congrArg im he
  have hd : d ≠ 0 := inv_ne_zero hp
  have hρ : ‖p‖ = Real.sqrt (1 + a ^ 2) := by simp [p, norm_def, normSq_apply, sq, add_comm]
  have hI : (2 : ℂ) * I ≠ 0 := mul_ne_zero (by norm_num) I_ne_zero
  let r := (-d) * z
  let s := (-conj d) * z
  let term (n : ℕ) := ((d * (-d) ^ n).im : ℂ) * z ^ n
  have hterm (n : ℕ) : term n * (2 * I) = d * r ^ n - conj d * s ^ n := by
    have he := sub_conj (d * (-d) ^ n)
    simp only [map_mul, map_neg, map_pow, ofReal_mul, ofReal_ofNat] at he
    dsimp [term, r, s]; rw [mul_pow, mul_pow]
    linear_combination -z^n * he
  have hr : ‖r‖ = ‖z‖ / ‖p‖ := by dsimp [r, d, p]; rw [norm_mul, norm_neg, norm_inv]; ring
  have hs : ‖s‖ = ‖r‖ := by simp [s, r]
  have inside : ‖z‖ < Real.sqrt (1 + a ^ 2) ↔ ‖r‖ < 1 := by
    rw [← hρ, hr, div_lt_one (norm_pos_iff.mpr hp)]
  have hsum (hh : ‖r‖ < 1) : HasSum term (1 + ((a : ℂ) + z) ^ 2)⁻¹ := by
    have hs' := hs.trans_lt hh
    have hgeom := (((hasSum_geometric_of_norm_lt_one hh).mul_left d).sub
      ((hasSum_geometric_of_norm_lt_one hs').mul_left (conj d))).div_const (2 * I)
    have hterm' (n : ℕ) : (d * r ^ n - conj d * s ^ n) / (2 * I) = term n :=
      (div_eq_iff hI).mpr (hterm n).symm
    have frac (q : ℂ) (hq : q ≠ 0) : q⁻¹ * (1 - -q⁻¹ * z)⁻¹ = (q + z)⁻¹ := by
      rw [← mul_inv]; congr 1; field_simp; ring
    have hdc : conj d = (conj p)⁻¹ := map_inv₀ _ _
    have hq : conj p ≠ 0 := by simpa using hp
    have h₁ := frac p hp
    have h₂ := frac (conj p) hq
    have hval : (d * (1-r)⁻¹ - conj d * (1-s)⁻¹) / (2*I) = (1 + ((a : ℂ)+z)^2)⁻¹ := by
      dsimp only [r, s]; rw [hdc]; change (p⁻¹ * _ - (conj p)⁻¹ * _) / _ = _
      rw [h₁, h₂]
      have hpm : p + z ≠ 0 := by
        intro he; have hz : z = -p := by linear_combination he
        simp only [hr, hz, norm_neg, div_self (norm_ne_zero_iff.mpr hp), lt_self_iff_false] at hh
      have hpp : conj p + z ≠ 0 := by
        intro he; have hz : z = -conj p := by linear_combination he
        simp [s, hdc, hz, hq] at hs'
      have he : (1 : ℂ) + ((a : ℂ) + z) ^ 2 = (p+z) * (conj p+z) := by
        dsimp [p]; rw [map_sub, conj_ofReal, conj_I]; ring_nf; simp [I_sq]; ring
      rw [he]; field_simp; dsimp [p]; rw [map_sub, conj_ofReal, conj_I]; ring
    rw [← hval]; exact hgeom.congr_fun fun n => (hterm' n).symm
  constructor
  · intro hl
    change Tendsto (fun N : ℕ => ∑ n ∈ range N, term n) atTop (𝓝 L) at hl
    have hdec : Tendsto term atTop (𝓝 0) := by
      simpa [Function.comp_def, sum_range_succ] using (hl.comp (tendsto_add_atTop_nat 1)).sub hl
    have hsmall : ‖r‖ < 1 := by
      by_cases hz : z = 0
      · simp [r, hz]
      have hne : r ≠ s := by
        intro he; have hdc : d = conj d := neg_injective (mul_right_cancel₀ hz he)
        change p⁻¹ = conj (p⁻¹) at hdc
        rw [map_inv₀, inv_inj] at hdc
        have him := congrArg im hdc; norm_num [p] at him
      apply two_modes hne hd
      simpa only [hterm, zero_mul] using hdec.mul_const (2 * I)
    exact ⟨inside.mpr hsmall, tendsto_nhds_unique hl (hsum hsmall).tendsto_sum_nat⟩
  · rintro ⟨hin, rfl⟩; exact (hsum (inside.mp hin)).tendsto_sum_nat

end Complex
