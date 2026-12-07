/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.LSeries.OesterleFundamentalIdentity

/-!
# Comparing Oesterlé's products over `P_U(d)` and `P(d)`

For a finite set `P` of primes, `U ≥ 4` and Euler factors `G_p` whose parameters have absolute value
at most `√p`,
`∏_{p ∈ P} |G_p(1)|/(1 + p⁻¹)` is at most
`(∏_{p ∈ P, p < U} |G_p(1)|) (∏_{p ∈ P} (1 + p⁻¹))⁻¹ ((1 + u)/(1 - u))^{2|P|}`
with `u = U^{-1/2}`.

## Proof

For `p ≥ U` each of `α_p p⁻¹, …, β'_p p⁻¹` has absolute value at most `p^{-1/2} ≤ u ≤ 1/2`, so
`|G_p(1)| ≤ ((1 + u)/(1 - u))²`; there are at most `|P|` such primes.
-/

@[expose] public section

namespace MetaMathlibExt

open OesterleFundamentalIdentity

namespace OesterleProductComparison

-- `‖a p⁻¹‖ ≤ U^{-1/2}` when `‖a‖ ≤ √p` and `p ≥ U > 0`.
private theorem norm_mul_inv_le {a : ℂ} {p : ℕ} {U : ℝ} (hU : 0 < U) (hpU : U ≤ p)
    (ha : ‖a‖ ≤ √(p : ℝ)) : ‖a * (p : ℂ) ^ (-(1 : ℂ))‖ ≤ U ^ (-(1 / 2 : ℝ)) := by
  have hp : (0 : ℝ) < p := lt_of_lt_of_le hU hpU
  have hcp : ‖(p : ℂ) ^ (-(1 : ℂ))‖ = (p : ℝ)⁻¹ := by
    rw [Complex.cpow_neg_one, norm_inv, Complex.norm_natCast]
  rw [norm_mul, hcp]
  calc ‖a‖ * (p : ℝ)⁻¹ ≤ √(p : ℝ) * (p : ℝ)⁻¹ := by gcongr
    _ = (p : ℝ) ^ (-(1 / 2 : ℝ)) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_neg_one, ← Real.rpow_add hp]
        norm_num
    _ ≤ U ^ (-(1 / 2 : ℝ)) := Real.rpow_le_rpow_of_nonpos hU hpU (by norm_num)

-- `U^{-1/2} ≤ 1/2` for `U ≥ 4`.
private theorem rpow_neg_half_le {U : ℝ} (hU : 4 ≤ U) : U ^ (-(1 / 2 : ℝ)) ≤ 1 / 2 := by
  have h4 : (4 : ℝ) ^ (-(1 / 2 : ℝ)) = 1 / 2 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
    norm_num
  calc U ^ (-(1 / 2 : ℝ)) ≤ (4 : ℝ) ^ (-(1 / 2 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (by norm_num) hU (by norm_num)
    _ = 1 / 2 := h4

-- The bound on one Euler factor at `s = 1` for `p ≥ U`.
private theorem norm_eulerFactor_one_le {α β α' β' : ℕ → ℂ} {p : ℕ} {U : ℝ} (hU : 4 ≤ U)
    (hpU : U ≤ p)
    (hab : ‖α p‖ ≤ √(p : ℝ) ∧ ‖β p‖ ≤ √(p : ℝ) ∧ ‖α' p‖ ≤ √(p : ℝ) ∧ ‖β' p‖ ≤ √(p : ℝ)) :
    ‖eulerFactor α β α' β' p 1‖ ≤
      ((1 + U ^ (-(1 / 2 : ℝ))) / (1 - U ^ (-(1 / 2 : ℝ)))) ^ 2 := by
  set u := U ^ (-(1 / 2 : ℝ)) with hu
  have hU0 : 0 < U := by linarith
  have hu2 : u ≤ 1 / 2 := rpow_neg_half_le hU
  have hu0 : 0 ≤ u := Real.rpow_nonneg hU0.le _
  obtain ⟨h1, h2, h3, h4⟩ := hab
  have e1 := norm_mul_inv_le hU0 hpU h1
  have e2 := norm_mul_inv_le hU0 hpU h2
  have e3 := norm_mul_inv_le hU0 hpU h3
  have e4 := norm_mul_inv_le hU0 hpU h4
  rw [← hu] at e1 e2 e3 e4
  -- Lower bound for `‖1 + z‖` and upper bound, for `‖z‖ ≤ u`.
  have lo : ∀ z : ℂ, ‖z‖ ≤ u → 1 - u ≤ ‖1 + z‖ := by
    intro z hz
    have := norm_sub_norm_le (1 : ℂ) (-z)
    rw [norm_one, norm_neg, sub_neg_eq_add] at this
    linarith
  have hi : ∀ z : ℂ, ‖z‖ ≤ u → ‖1 + z‖ ≤ 1 + u := by
    intro z hz
    calc ‖1 + z‖ ≤ ‖(1 : ℂ)‖ + ‖z‖ := norm_add_le _ _
      _ ≤ 1 + u := by rw [norm_one]; linarith
  have hpos : 0 < 1 - u := by linarith
  have hden : (1 - u) ^ 2 ≤ ‖(1 + α' p * (p : ℂ) ^ (-(1 : ℂ))) *
      (1 + β' p * (p : ℂ) ^ (-(1 : ℂ)))‖ := by
    rw [norm_mul, sq]
    exact mul_le_mul (lo _ e3) (lo _ e4) hpos.le (le_trans hpos.le (lo _ e3))
  have hnum : ‖(1 + α p * (p : ℂ) ^ (-(1 : ℂ))) * (1 + β p * (p : ℂ) ^ (-(1 : ℂ)))‖ ≤
      (1 + u) ^ 2 := by
    rw [norm_mul, sq]
    exact mul_le_mul (hi _ e1) (hi _ e2) (norm_nonneg _) (by linarith)
  have hden0 : 0 < (1 - u) ^ 2 := by positivity
  unfold eulerFactor
  rw [norm_div, div_pow]
  calc _ ≤ (1 + u) ^ 2 / ‖(1 + α' p * (p : ℂ) ^ (-(1 : ℂ))) *
        (1 + β' p * (p : ℂ) ^ (-(1 : ℂ)))‖ := by
        gcongr
    _ ≤ (1 + u) ^ 2 / (1 - u) ^ 2 := by
        gcongr

end OesterleProductComparison

open OesterleProductComparison

/-- **Comparing Oesterlé's products over `P_U(d)` and `P(d)`.** Let `P` be a finite set of primes
(or of natural numbers),
let `U ≥ 4`, and let `G_p = eulerFactor α β α' β' p` be Euler factors
$$G_p(s) = \frac{(1 + \alpha_p p^{-s})(1 + \beta_p p^{-s})}
  {(1 + \alpha'_p p^{-s})(1 + \beta'_p p^{-s})}$$
with `‖α_p‖, ‖β_p‖, ‖α'_p‖, ‖β'_p‖ ≤ √p` for `p ∈ P`. Then, with `u = U^{-1/2}`,
$$\prod_{p \in P} \frac{|G_p(1)|}{1 + p^{-1}} \le \Bigl(\prod_{p \in P,\ p < U} |G_p(1)|\Bigr)
  \Bigl(\prod_{p \in P}\Bigl(1 + \frac1p\Bigr)\Bigr)^{-1} \Bigl(\frac{1 + u}{1 - u}\Bigr)^{2|P|}.$$

Source: J. Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki
exposé 631, Astérisque 121–122 (1985), 309–323, §3.5 and Théorème 2 (p. 318). -/
theorem prod_norm_eulerFactor_div_le {P : Finset ℕ} {U : ℝ} (hU : 4 ≤ U) {α β α' β' : ℕ → ℂ}
    (hab : ∀ p ∈ P,
      ‖α p‖ ≤ √(p : ℝ) ∧ ‖β p‖ ≤ √(p : ℝ) ∧ ‖α' p‖ ≤ √(p : ℝ) ∧ ‖β' p‖ ≤ √(p : ℝ)) :
    ∏ p ∈ P, ‖eulerFactor α β α' β' p 1‖ / (1 + (p : ℝ)⁻¹) ≤
      (∏ p ∈ P.filter (fun p : ℕ => (p : ℝ) < U), ‖eulerFactor α β α' β' p 1‖) *
        (∏ p ∈ P, (1 + (p : ℝ)⁻¹))⁻¹ *
          ((1 + U ^ (-(1 / 2 : ℝ))) / (1 - U ^ (-(1 / 2 : ℝ)))) ^ (2 * P.card) := by
  set B := (1 + U ^ (-(1 / 2 : ℝ))) / (1 - U ^ (-(1 / 2 : ℝ))) with hB
  have hU0 : 0 < U := by linarith
  have hu2 := rpow_neg_half_le hU
  have hu0 : 0 ≤ U ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hU0.le _
  have hB1 : 1 ≤ B := by
    rw [hB, le_div_iff₀ (by linarith)]
    linarith
  have hden : 0 < ∏ p ∈ P, (1 + (p : ℝ)⁻¹) :=
    Finset.prod_pos fun p _ => by positivity
  rw [Finset.prod_div_distrib, div_eq_mul_inv,
    ← Finset.prod_filter_mul_prod_filter_not P (fun p : ℕ => (p : ℝ) < U)]
  have hbig : ∏ p ∈ P.filter (fun p : ℕ => ¬ (p : ℝ) < U), ‖eulerFactor α β α' β' p 1‖ ≤
      B ^ (2 * P.card) := by
    calc ∏ p ∈ P.filter (fun p : ℕ => ¬ (p : ℝ) < U), ‖eulerFactor α β α' β' p 1‖
        ≤ ∏ _p ∈ P.filter (fun p : ℕ => ¬ (p : ℝ) < U), B ^ 2 := by
          gcongr with p hp
          rw [Finset.mem_filter] at hp
          exact norm_eulerFactor_one_le hU (not_lt.1 hp.2) (hab p hp.1)
      _ = B ^ (2 * (P.filter fun p : ℕ => ¬ (p : ℝ) < U).card) := by
          rw [Finset.prod_const, ← pow_mul, mul_comm]
      _ ≤ B ^ (2 * P.card) := by
          exact pow_le_pow_right₀ hB1 (Nat.mul_le_mul_left _ (Finset.card_filter_le _ _))
  have hsmall : 0 ≤ ∏ p ∈ P.filter (fun p : ℕ => (p : ℝ) < U), ‖eulerFactor α β α' β' p 1‖ :=
    Finset.prod_nonneg fun p _ => norm_nonneg _
  calc (∏ p ∈ P.filter (fun p : ℕ => (p : ℝ) < U), ‖eulerFactor α β α' β' p 1‖) *
        (∏ p ∈ P.filter (fun p : ℕ => ¬ (p : ℝ) < U), ‖eulerFactor α β α' β' p 1‖) *
          (∏ p ∈ P, (1 + (p : ℝ)⁻¹))⁻¹
      ≤ (∏ p ∈ P.filter (fun p : ℕ => (p : ℝ) < U), ‖eulerFactor α β α' β' p 1‖) *
          B ^ (2 * P.card) *
          (∏ p ∈ P, (1 + (p : ℝ)⁻¹))⁻¹ := by
        gcongr
    _ = _ := by ring

end MetaMathlibExt
