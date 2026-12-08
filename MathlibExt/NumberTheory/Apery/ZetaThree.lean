/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Adapted from the following developments:
- FormalizedPapers/NumberTheory/Apery1978/ZetaThreeIrrationality/Asymptotics.lean
- FormalizedPapers/NumberTheory/Apery1978/ZetaThreeIrrationality/Theorem.lean
-/
module

public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.NumberTheory.Real.Irrational
import MathlibExt.NumberTheory.Apery.Approximation
import MathlibExt.NumberTheory.Apery.Integrality
import MathlibExt.NumberTheory.Apery.Recurrence
import MathlibExt.NumberTheory.LcmInterval.ExponentialBound
import MathlibExt.NumberTheory.Real.IrrationalOfIntLinearForms

/-!
# Irrationality of ζ(3)

The construction follows [Apéry, *Irrationalité de ζ(2) et ζ(3)*][apery] and
[Mahboubi and Sibut-Pinote, *A Formal Proof of the Irrationality of ζ(3)*][msp].

[apery]: https://www.numdam.org/item/AST_1979__61__11_0/
[msp]: https://doi.org/10.23638/LMCS-17(1:16)2021

The proof uses an explicit growth estimate on the Apéry numbers and derives the
interval lcm bound from Mathlib’s prime number theorem. The paper formalization
uses Hanson’s elementary proof for that bound.
-/

public section

open Filter Topology

namespace Apery

local notation "ζ₃" => Complex.re (riemannZeta (3 : ℂ))
local notation "ℓ" => Nat.lcmUpto

private theorem rho_seed : 28 * a 7 < a 8 := by
  rw [a_eq_natCast 7, a_eq_natCast 8]
  exact_mod_cast (show 28 * Nat.aperyNumber 7 < Nat.aperyNumber 8 by decide)

private theorem rho_step {n : ℕ} (hn : 7 ≤ n) (hρ : 28 * a n ≤ a (n + 1)) :
    28 * a (n + 1) ≤ a (n + 2) := by
  have hrec := a_recurrence (by omega : 1 ≤ n + 1)
  rw [show (n + 1) + 1 = n + 2 from rfl, Nat.add_sub_cancel] at hrec
  push_cast at hrec
  have hapos : 0 < a (n + 1) := a_pos _
  have hc1 : (0 : ℝ) < ((n : ℝ) + 2) ^ 3 := by positivity
  have hc3 : (0 : ℝ) ≤ ((n : ℝ) + 1) ^ 3 := by positivity
  have hpoly : ((n : ℝ) + 1) ^ 3
      ≤ 28 * (recurrenceCoeff (n + 1) - 28 * ((n : ℝ) + 2) ^ 3) := by
    unfold recurrenceCoeff
    push_cast
    have hm : (8 : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast (by omega : 8 ≤ n + 1)
    have g1 : (0 : ℝ) ≤ ((n : ℝ) + 1 - 8) * ((n : ℝ) + 1) ^ 2 :=
      mul_nonneg (by linarith) (sq_nonneg _)
    have g2 : (0 : ℝ) ≤ ((n : ℝ) + 1 - 8) * ((n : ℝ) + 1) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith [g1, g2, hm]
  have hD : ((n : ℝ) + 2) ^ 3 * a (n + 2)
      = recurrenceCoeff (n + 1) * a (n + 1) - ((n : ℝ) + 1) ^ 3 * a n := by
    linarith [hrec]
  have key : ((n : ℝ) + 2) ^ 3 * (a (n + 2) - 28 * a (n + 1)) ≥ 0 := by
    have e : 28 * (((n : ℝ) + 2) ^ 3 * (a (n + 2) - 28 * a (n + 1)))
        = a (n + 1) * (28 * recurrenceCoeff (n + 1) - 28 * 28 * ((n : ℝ) + 2) ^ 3
            - ((n : ℝ) + 1) ^ 3)
          + ((n : ℝ) + 1) ^ 3 * (a (n + 1) - 28 * a n) := by
      rw [mul_sub, hD]
      ring
    have key28 : (0 : ℝ)
        ≤ 28 * (((n : ℝ) + 2) ^ 3 * (a (n + 2) - 28 * a (n + 1))) := by
      rw [e]
      apply add_nonneg
      · apply mul_nonneg hapos.le
        linarith [hpoly]
      · apply mul_nonneg hc3
        linarith [hρ]
    exact nonneg_of_mul_nonneg_right key28 (by norm_num)
  have hnn : 0 ≤ a (n + 2) - 28 * a (n + 1) :=
    nonneg_of_mul_nonneg_right key hc1
  linarith

private theorem a_ge_pow (n : ℕ) (hn : 7 ≤ n) : a 7 * 28 ^ (n - 7) ≤ a n := by
  have key : ∀ m, 7 ≤ m
      → 28 * a m ≤ a (m + 1) ∧ a 7 * 28 ^ (m - 7) ≤ a m := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base =>
      constructor
      · exact le_of_lt rho_seed
      · exact le_of_eq (by simp)
    | succ m hm ih =>
      obtain ⟨hρ, hIH⟩ := ih
      constructor
      · exact rho_step hm hρ
      · have e : (m + 1) - 7 = (m - 7) + 1 := by omega
        rw [e, pow_succ]
        calc a 7 * (28 ^ (m - 7) * 28) = 28 * (a 7 * 28 ^ (m - 7)) := by ring
          _ ≤ 28 * a m := mul_le_mul_of_nonneg_left hIH (by norm_num)
          _ ≤ a (m + 1) := hρ
  exact (key n hn).2

private theorem exists_int_linear_forms : ∃ p q : ℕ → ℤ,
    Filter.Tendsto (fun n => |(q n : ℝ) * ζ₃ - (p n : ℝ)|) atTop (𝓝 0)
    ∧ ∀ n, (q n : ℝ) * ζ₃ - (p n : ℝ) ≠ 0 := by
  choose pZ hpZ using b_integral
  choose qZN hqZN using a_integral
  set qZ : ℕ → ℤ := fun n => (qZN n : ℤ) with hqZdef
  have hqZ : ∀ n, 2 * ((ℓ n : ℕ) : ℝ) ^ 3 * a n = ((qZ n : ℤ) : ℝ) := by
    intro n
    have h2 : ((qZ n : ℤ) : ℝ) = ((qZN n : ℕ) : ℝ) := by simp [hqZdef]
    rw [h2]
    exact hqZN n
  obtain ⟨K, hK⟩ := Nat.lcmUpto_le_mul_pow_three
  have herr_eq : ∀ n, (qZ n : ℝ) * ζ₃ - (pZ n : ℝ)
      = 2 * ((ℓ n : ℕ) : ℝ) ^ 3 * a n * (ζ₃ - b n / a n) := by
    intro n
    have ha0 : a n ≠ 0 := ne_of_gt (a_pos n)
    have hdiv : (2 : ℝ) * ((ℓ n : ℕ) : ℝ) ^ 3 * a n * (b n / a n)
        = 2 * ((ℓ n : ℕ) : ℝ) ^ 3 * b n := by
      rw [← mul_div_assoc, div_eq_iff ha0]
      ring
    rw [← hqZ n, ← hpZ n, mul_sub, hdiv]
  set Cq : ℝ := 12 * K ^ 3 * 28 ^ 6 / (a 7) with hCq
  have hg0 : Tendsto (fun n => Cq * ((27 / 28 : ℝ)) ^ n) atTop (𝓝 0) := by
    have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0 : ℝ) ≤ 27 / 28) (by norm_num : (27 : ℝ) / 28 < 1)
    simpa using hpow.const_mul Cq
  have hmain : ∀ᶠ n in atTop,
      |(qZ n : ℝ) * ζ₃ - (pZ n : ℝ)| ≤ Cq * ((27 / 28 : ℝ)) ^ n := by
    filter_upwards [eventually_ge_atTop 7] with n hn
    have hn1 : 1 ≤ n := by omega
    have hδnn : (0 : ℝ) ≤ ζ₃ - b n / a n := le_of_lt (zeta_three_sub_b_div_a_pos n)
    have hAa : (0 : ℝ) ≤ 2 * ((ℓ n : ℕ) : ℝ) ^ 3 * a n :=
      mul_nonneg (mul_nonneg (by norm_num) (by positivity))
        (le_of_lt (a_pos n))
    have eabs : |2 * ((ℓ n : ℕ) : ℝ) ^ 3 * a n * (ζ₃ - b n / a n)|
        = 2 * ((ℓ n : ℕ) : ℝ) ^ 3 * a n * (ζ₃ - b n / a n) :=
      abs_of_nonneg (mul_nonneg hAa hδnn)
    have hδ := zeta_three_sub_b_div_a_le n hn1
    have hℓK := hK n
    have ha7 : a 7 ≠ 0 := ne_of_gt (a_pos 7)
    have hgr : a 7 * 28 ^ (n - 6) ≤ a (n + 1) := by
      have h := a_ge_pow (n + 1) (by omega : 7 ≤ n + 1)
      rwa [show (n + 1) - 7 = n - 6 from by omega] at h
    have hDpos : (0 : ℝ) < (a n * a (n + 1)) * ((n : ℝ) + 1) :=
      mul_pos (mul_pos (a_pos n) (a_pos (n + 1))) (by positivity)
    have hD2pos : (0 : ℝ) < a (n + 1) * ((n : ℝ) + 1) :=
      mul_pos (a_pos (n + 1)) (by positivity)
    have hD3pos : (0 : ℝ) < a 7 * 28 ^ (n - 6) :=
      mul_pos (a_pos 7) (by positivity)
    have hKnn : (0 : ℝ) ≤ K * 3 ^ n :=
      le_trans (by positivity) hℓK
    have hnum : (0 : ℝ) ≤ 12 * (K * 3 ^ n) ^ 3 :=
      mul_nonneg (by norm_num) (pow_nonneg hKnn 3)
    have estep : 2 * ((ℓ n : ℕ) : ℝ) ^ 3 * a n
          * (6 / ((a n * a (n + 1)) * ((n : ℝ) + 1)))
        = 12 * ((ℓ n : ℕ) : ℝ) ^ 3 / (a (n + 1) * ((n : ℝ) + 1)) := by
      rw [← mul_div_assoc,
        div_eq_div_iff (ne_of_gt hDpos) (ne_of_gt hD2pos)]
      ring
    have h1n : (1 : ℝ) ≤ (n : ℝ) + 1 := by
      have h1n' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
      linarith
    have hden : a 7 * 28 ^ (n - 6) ≤ a (n + 1) * ((n : ℝ) + 1) :=
      le_trans hgr (le_mul_of_one_le_right (le_of_lt (a_pos (n + 1))) h1n)
    have e27 : ((K : ℝ) * 3 ^ n) ^ 3 = K ^ 3 * 27 ^ n := by
      rw [mul_pow, ← pow_mul, mul_comm n 3, pow_mul,
        show (3 : ℝ) ^ 3 = 27 from by norm_num]
    have e28 : (28 : ℝ) ^ n = (28 : ℝ) ^ (n - 6) * 28 ^ 6 := by
      rw [← pow_add]
      congr 1
      omega
    have h28a : (28 : ℝ) ^ (n - 6) ≠ 0 := by positivity
    have h28b : (28 : ℝ) ^ n ≠ 0 := by positivity
    have hD : a 7 * 28 ^ (n - 6) ≠ 0 := mul_ne_zero ha7 h28a
    have efinal : 12 * (K * 3 ^ n) ^ 3 / (a 7 * 28 ^ (n - 6))
        = Cq * ((27 / 28 : ℝ)) ^ n := by
      rw [e27, div_pow, hCq, e28]
      field_simp
    calc |(qZ n : ℝ) * ζ₃ - (pZ n : ℝ)|
        = 2 * ((ℓ n : ℕ) : ℝ) ^ 3 * a n * (ζ₃ - b n / a n) := by
          rw [herr_eq n, eabs]
      _ ≤ 2 * ((ℓ n : ℕ) : ℝ) ^ 3 * a n
          * (6 / ((a n * a (n + 1)) * ((n : ℝ) + 1))) :=
          mul_le_mul_of_nonneg_left hδ hAa
      _ = 12 * ((ℓ n : ℕ) : ℝ) ^ 3 / (a (n + 1) * ((n : ℝ) + 1)) := estep
      _ ≤ 12 * (K * 3 ^ n) ^ 3 / (a (n + 1) * ((n : ℝ) + 1)) := by
          apply div_le_div_of_nonneg_right _ (le_of_lt hD2pos)
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          exact pow_le_pow_left₀ (by positivity) hℓK 3
      _ ≤ 12 * (K * 3 ^ n) ^ 3 / (a 7 * 28 ^ (n - 6)) := by
          rw [div_eq_mul_inv, div_eq_mul_inv]
          apply mul_le_mul_of_nonneg_left _ hnum
          rw [← one_div, ← one_div]
          exact one_div_le_one_div_of_le hD3pos hden
      _ = Cq * ((27 / 28 : ℝ)) ^ n := efinal
  refine ⟨pZ, qZ, squeeze_zero' (Eventually.of_forall fun n => abs_nonneg _)
    hmain hg0, ?_⟩
  intro n
  rw [herr_eq n]
  apply mul_ne_zero
  · have hℓ : (0 : ℝ) < (ℓ n : ℝ) := by exact_mod_cast Nat.lcmUpto_pos n
    have ha : (0 : ℝ) < a n := a_pos n
    positivity
  · exact ne_of_gt (zeta_three_sub_b_div_a_pos n)

end Apery

/-- **Apéry's irrationality theorem for $\zeta(3)$.** The real part of $\zeta(3)$, the value of the
Riemann zeta function at $3$ (`(riemannZeta 3).re`), is irrational.

Source: R. Apéry, *Irrationalité de $\zeta(2)$ et $\zeta(3)$*, *Astérisque* 61 (1979), pp. 11–13
(original result, announced in 1978).

Source: K. Rajkumar, [*A simplification of Apéry's proof of the irrationality of
$\zeta(3)$*](https://arxiv.org/abs/1212.5881), theorem in Section 1 and proof in Sections 2–3. -/
theorem irrational_zeta_three : Irrational ((riemannZeta (3 : ℂ)).re) := by
  obtain ⟨p, q, hlim, hne⟩ := Apery.exists_int_linear_forms
  exact irrational_of_tendsto_int_linear_forms hlim hne
