/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.NumberTheory.Padics.Hensel

/-!
# $p$-th powers among the units of $\mathbb{Z}_p$

For an odd prime $p$, a unit $u$ of $\mathbb{Z}_p$ is a $p$-th power in $\mathbb{Q}_p$ exactly
when it is a $p$-th power modulo $p^2$, that is, when $u \equiv a^p \pmod{p^2}$ for some
$a \in \mathbb{Z}_p$.

A $p$-th root of $u$ in $\mathbb{Q}_p$ has absolute value $1$, so it lies in $\mathbb{Z}_p$. For
the converse, if $u = a^p (1 + p^2 c)$, then $(1 + pc)^p \equiv 1 + p^2 c \pmod{p^3}$ because
$p$ is odd, so $b = a (1 + pc)$ satisfies $b^p \equiv u \pmod{p^3}$. Hensel's lemma
(`hensels_lemma`) applies to $X^p - u$ at $b$, since $|b^p - u|_p \le p^{-3} < p^{-2} =
|p b^{p-1}|_p^2$.

## References

* K. Conrad, *Hensel's lemma*, expository note,
  https://kconrad.math.uconn.edu/blurbs/gradnumthy/hensel.pdf, Theorem 4.7 and its proof.
-/

@[expose] public section

open Polynomial

namespace PadicInt

variable {p : ℕ} [hp : Fact p.Prime]

/-- For an odd prime `p` and `c : ℤ_[p]`, `(1 + p c) ^ p ≡ 1 + p ^ 2 c` modulo `p ^ 3`. -/
private theorem cube_dvd_one_add_mul_pow_sub (hp2 : p ≠ 2) (c : ℤ_[p]) :
    (p : ℤ_[p]) ^ 3 ∣ (1 + p * c) ^ p - (1 + p ^ 2 * c) := by
  have hp3 : 3 ≤ p := by
    have := hp.out.two_le
    omega
  obtain ⟨n, rfl⟩ : ∃ n, p = n + 2 := ⟨p - 2, by omega⟩
  rw [add_comm (1 : ℤ_[n + 2]), add_pow, Finset.sum_range_succ', Finset.sum_range_succ']
  simp only [one_pow, mul_one, pow_zero, Nat.choose_zero_right, Nat.cast_one, zero_add,
    Nat.choose_one_right, pow_one]
  have hrest : ((n + 2 : ℕ) : ℤ_[n + 2]) ^ 3 ∣
      ∑ i ∈ Finset.range (n + 1),
        ((n + 2 : ℕ) * c) ^ (i + 1 + 1) * ((n + 2).choose (i + 1 + 1) : ℤ_[n + 2]) := by
    refine Finset.dvd_sum fun i _ => ?_
    rw [mul_pow]
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · -- the term `C(p, 2) (p c) ^ 2`, where `p ∣ C(p, 2)` as `p > 2`
      have hchoose : ((n + 2 : ℕ) : ℤ_[n + 2]) ∣ ((n + 2).choose 2 : ℤ_[n + 2]) :=
        Nat.cast_dvd_cast (Nat.Prime.dvd_choose_self (k := 2) hp.out (by norm_num) (by omega))
      obtain ⟨d, hd⟩ := hchoose
      refine ⟨c ^ 2 * d, ?_⟩
      simp only [zero_add, Nat.reduceAdd] at hd ⊢
      rw [hd]
      ring
    · -- the terms `C(p, k) (p c) ^ k` with `k ≥ 3`
      refine Dvd.dvd.mul_right (Dvd.dvd.mul_right (pow_dvd_pow _ (by omega)) _) _
  obtain ⟨d, hd⟩ := hrest
  refine ⟨d, ?_⟩
  rw [hd]
  push_cast
  ring

/-- **$p$-th powers among the units of $\mathbb{Z}_p$.** Let $p$ be an odd prime and $u$ a unit
of $\mathbb{Z}_p$. Then $u$ is a $p$-th power in $\mathbb{Q}_p$ if and only if $u$ is a $p$-th
power modulo $p^2$, that is, $p^2 \mid u - a^p$ for some $a \in \mathbb{Z}_p$.

Source: K. Conrad, *Hensel's lemma*, Theorem 4.7. -/
theorem exists_pow_eq_iff_exists_sq_dvd_sub_pow (hp2 : p ≠ 2) (u : ℤ_[p]ˣ) :
    (∃ v : ℚ_[p], v ^ p = ((u : ℤ_[p]) : ℚ_[p])) ↔
      ∃ a : ℤ_[p], (p : ℤ_[p]) ^ 2 ∣ (u : ℤ_[p]) - a ^ p := by
  have hp0 : p ≠ 0 := hp.out.ne_zero
  have hunit : ‖(u : ℤ_[p])‖ = 1 := isUnit_iff.1 u.isUnit
  constructor
  · rintro ⟨v, hv⟩
    have hvn : ‖v‖ = 1 := by
      have h : ‖v‖ ^ p = 1 := by
        rw [← norm_pow, hv, norm_coe]
        exact hunit
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hp0).1 h
    let w : ℤ_[p] := ⟨v, show v ∈ PadicInt.subring p from hvn.le⟩
    have hw : w ^ p = (u : ℤ_[p]) := by
      apply PadicInt.ext
      rw [PadicInt.coe_pow]
      exact hv
    exact ⟨w, ⟨0, by rw [hw, sub_self, mul_zero]⟩⟩
  · rintro ⟨a, d, hd⟩
    have hnorm_one : ∀ x : ℤ_[p], ¬ (p : ℤ_[p]) ∣ x → ‖x‖ = 1 := fun x hx =>
      le_antisymm (norm_le_one x) (not_lt.1 (mt (norm_lt_one_iff_dvd x).1 hx))
    have hpnd : ¬ (p : ℤ_[p]) ∣ 1 := by
      intro h
      have := (norm_lt_one_iff_dvd 1).2 h
      simp at this
    -- `a` is a unit, as `u ≡ a ^ p` modulo `p`
    have hau : (u : ℤ_[p]) = a ^ p + p ^ 2 * d := by rw [← hd]; ring
    have hapd : ¬ (p : ℤ_[p]) ∣ a := by
      intro h
      have hu : (p : ℤ_[p]) ∣ (u : ℤ_[p]) := by
        rw [hau]
        exact dvd_add (dvd_pow h hp0) (Dvd.dvd.mul_right (dvd_pow_self _ two_ne_zero) _)
      have := (norm_lt_one_iff_dvd _).2 hu
      rw [hunit] at this
      exact lt_irrefl _ this
    have ha1 : ‖a‖ = 1 := hnorm_one a hapd
    have haunit : IsUnit a := isUnit_iff.2 ha1
    set A := haunit.unit
    set c : ℤ_[p] := d * ((A⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) ^ p with hc
    have hAinv : a * ((A⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) = 1 := by
      rw [← IsUnit.unit_spec haunit, Units.mul_inv]
    have huc : (u : ℤ_[p]) = a ^ p * (1 + p ^ 2 * c) := by
      rw [hau, hc]
      have : a ^ p * ((A⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) ^ p = 1 := by rw [← mul_pow, hAinv, one_pow]
      linear_combination (-(↑p ^ 2 * d)) * this
    set b := a * (1 + p * c) with hb
    obtain ⟨e, he⟩ := cube_dvd_one_add_mul_pow_sub hp2 c
    have hbu : b ^ p - (u : ℤ_[p]) = a ^ p * ((p : ℤ_[p]) ^ 3 * e) := by
      rw [hb, huc, mul_pow, ← he]
      ring
    have hone : ‖(1 : ℤ_[p]) + p * c‖ = 1 := by
      refine hnorm_one _ fun h => hpnd ?_
      have := dvd_sub h (dvd_mul_right (p : ℤ_[p]) c)
      simpa using this
    have hb1 : ‖b‖ = 1 := by rw [hb, norm_mul, ha1, hone, one_mul]
    set F : Polynomial ℤ_[p] := X ^ p - C (u : ℤ_[p]) with hF
    have hFb : F.aeval b = b ^ p - (u : ℤ_[p]) := by simp [hF]
    have hF'b : F.derivative.aeval b = (p : ℤ_[p]) * b ^ (p - 1) := by
      simp [hF, derivative_X_pow]
    have hpinv : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt)
    have hppos : (0 : ℝ) < (p : ℝ)⁻¹ := inv_pos.2 (by exact_mod_cast hp.out.pos)
    have hlt : ‖F.aeval b‖ < ‖F.derivative.aeval b‖ ^ 2 := by
      rw [hFb, hF'b, hbu, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, norm_pow, hb1, ha1,
        one_pow, one_pow, mul_one, norm_p, one_mul]
      calc (p : ℝ)⁻¹ ^ 3 * ‖e‖ ≤ (p : ℝ)⁻¹ ^ 3 :=
            mul_le_of_le_one_right (by positivity) (norm_le_one e)
        _ < (p : ℝ)⁻¹ ^ 2 := pow_lt_pow_right_of_lt_one₀ hppos hpinv (by norm_num)
    obtain ⟨z, hz, -⟩ := hensels_lemma hlt
    have hzp : z ^ p = (u : ℤ_[p]) := by
      have : z ^ p - (u : ℤ_[p]) = 0 := by simpa [hF] using hz
      exact sub_eq_zero.1 this
    exact ⟨z, by rw [← hzp]; push_cast; rfl⟩

end PadicInt
