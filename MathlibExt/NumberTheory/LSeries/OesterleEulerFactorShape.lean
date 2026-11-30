/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.LSeries.OesterleFundamentalIdentity
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.Algebra.QuadraticDiscriminant
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Oesterlé's Euler factors with vanishing high coefficients

Oesterlé's Euler factor `G_p(s) = (1 + α p^{-s})(1 + β p^{-s}) / ((1 + α' p^{-s})(1 + β' p^{-s}))`
(`MetaMathlibExt.OesterleFundamentalIdentity.eulerFactor`) is, as a function of `x = p^{-s}`, the
power series `(1 + αx)(1 + βx)(1 + α'x)⁻¹(1 + β'x)⁻¹`; its coefficients are
`MetaMathlibExt.OesterleFundamentalIdentity.eulerFactorCoeff`. Under Oesterlé's condition (C2) at
`p`, `|α'|, |β'| ≤ √p`, and for `Re s > 1/2`:
* if all coefficients of degree `≥ 1` vanish, then `G_p(s) = 1`;
* if all coefficients of degree `≥ 3` vanish, then `G_p(s) = (1 + a p^{-s})(1 + b p^{-s})` with
  each of `a`, `b` one of `α`, `β` or `0`.

## Main results

* `MetaMathlibExt.OesterleFundamentalIdentity.eulerFactor_eq_of_eulerFactorCoeff_eq_zero`.
-/

@[expose] public section

namespace MetaMathlibExt
namespace OesterleFundamentalIdentity

open PowerSeries

-- The coefficient of `X^k` in the power series `(1 + αX)(1 + βX)(1 + α'X)⁻¹(1 + β'X)⁻¹`: the
-- coefficient of `p^{-ks}` in Oesterlé's Euler factor `G_p(s)` with these parameters.
noncomputable def eulerFactorCoeff (α β α' β' : ℂ) (k : ℕ) : ℂ :=
  coeff k ((1 + C α * X) * (1 + C β * X) * mk (fun i => (-α') ^ i) * mk (fun i => (-β') ^ i))

-- `(1 + aX) ∑ (-a)^i X^i = 1`.
private lemma one_add_C_mul_X_mul_mk (a : ℂ) :
    (1 + C a * X) * mk (fun i => (-a) ^ i) = 1 := by
  ext n
  rw [add_mul, one_mul, map_add, mul_assoc, coeff_C_mul, coeff_one]
  rcases n with _ | n
  · simp
  · simp [coeff_succ_X_mul, pow_succ]
    ring

-- The coefficient of `X^n` in `(1 + uX + vX²) φ`.
private lemma coeff_quad_mul (u v : ℂ) (φ : PowerSeries ℂ) (n : ℕ) :
    coeff (n + 2) ((1 + C u * X + C v * X ^ 2) * φ) =
      coeff (n + 2) φ + u * coeff (n + 1) φ + v * coeff n φ := by
  rw [add_mul, add_mul, one_mul, map_add, map_add, mul_assoc, mul_assoc, coeff_C_mul, coeff_C_mul,
    show n + 2 = (n + 1) + 1 by ring, coeff_succ_X_mul, coeff_X_pow_mul']
  simp

private lemma coeff_one_quad_mul (u v : ℂ) (φ : PowerSeries ℂ) :
    coeff 1 ((1 + C u * X + C v * X ^ 2) * φ) = coeff 1 φ + u * coeff 0 φ := by
  rw [add_mul, add_mul, one_mul, map_add, map_add, mul_assoc, mul_assoc, coeff_C_mul, coeff_C_mul,
    coeff_succ_X_mul, coeff_X_pow_mul']
  simp

-- The coefficients of `1 + uX + vX²`.
private lemma coeff_quad (u v : ℂ) (n : ℕ) :
    coeff n (1 + C u * X + C v * X ^ 2 : PowerSeries ℂ) =
      if n = 0 then 1 else if n = 1 then u else if n = 2 then v else 0 := by
  rw [map_add, map_add, coeff_one, coeff_C_mul, coeff_C_mul, coeff_X, coeff_X_pow]
  rcases n with _ | _ | _ | n <;> simp

/-- **Oesterlé's Euler factors with vanishing high coefficients.** Let `p` be a prime and let
`α_p, β_p, α'_p, β'_p` be complex numbers with `|α'_p|, |β'_p| ≤ √p` (Oesterlé's condition (C2) for
the denominator). Let `c_k` be the coefficient of `X^k` in the power series
`(1 + α_p X)(1 + β_p X)(1 + α'_p X)⁻¹(1 + β'_p X)⁻¹` (`eulerFactorCoeff`), so that
`G_p(s) = ∑_k c_k p^{-ks}` for Oesterlé's Euler factor `G_p` (`eulerFactor`). For `Re s > 1/2`:
* if `c_k = 0` for every `k ≥ 1`, then `G_p(s) = 1`;
* if `c_k = 0` for every `k ≥ 3`, then there are `a` and `b`, each one of `α_p`, `β_p` or `0`, with
  `G_p(s) = (1 + a p^{-s})(1 + b p^{-s})` for every `s` with `Re s > 1/2`.

Source: J. Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki
exposé 631, Astérisque 121–122 (1985), 309–323, §3, conditions (C1) and (C2) (p. 314), as used in
§3.5 (pp. 318–319): the step from the vanishing coefficients to the shape of `G_p`. -/
theorem eulerFactor_eq_of_eulerFactorCoeff_eq_zero {α β α' β' : ℕ → ℂ} {p : ℕ} (hp : p.Prime)
    (hα' : ‖α' p‖ ≤ √p) (hβ' : ‖β' p‖ ≤ √p) :
    ((∀ k, 1 ≤ k → eulerFactorCoeff (α p) (β p) (α' p) (β' p) k = 0) →
        ∀ s : ℂ, 1 / 2 < s.re → eulerFactor α β α' β' p s = 1) ∧
      ((∀ k, 3 ≤ k → eulerFactorCoeff (α p) (β p) (α' p) (β' p) k = 0) →
        ∃ a b : ℂ, (a = α p ∨ a = β p ∨ a = 0) ∧ (b = α p ∨ b = β p ∨ b = 0) ∧
          ∀ s : ℂ, 1 / 2 < s.re →
            eulerFactor α β α' β' p s = eulerFactor (fun _ => a) (fun _ => b) 0 0 p s) := by
  set c := eulerFactorCoeff (α p) (β p) (α' p) (β' p) with hc_def
  set S : PowerSeries ℂ := (1 + C (α p) * X) * (1 + C (β p) * X) * mk (fun i => (-α' p) ^ i) *
    mk (fun i => (-β' p) ^ i) with hS_def
  have hcS : ∀ k, c k = coeff k S := fun k => rfl
  -- the series identity `(1 + α'X)(1 + β'X) S = (1 + αX)(1 + βX)`
  have hid : (1 + C (α' p + β' p) * X + C (α' p * β' p) * X ^ 2) * S =
      1 + C (α p + β p) * X + C (α p * β p) * X ^ 2 := by
    have h1 := one_add_C_mul_X_mul_mk (α' p)
    have h2 := one_add_C_mul_X_mul_mk (β' p)
    calc (1 + C (α' p + β' p) * X + C (α' p * β' p) * X ^ 2) * S
        = ((1 + C (α' p) * X) * mk (fun i => (-α' p) ^ i)) *
            ((1 + C (β' p) * X) * mk (fun i => (-β' p) ^ i)) *
            ((1 + C (α p) * X) * (1 + C (β p) * X)) := by rw [hS_def, map_add, map_mul]; ring
      _ = 1 + C (α p + β p) * X + C (α p * β p) * X ^ 2 := by
          rw [h1, h2, map_add, map_mul]; ring
  have hc0 : c 0 = 1 := by simp [hcS, hS_def]
  -- the coefficient equations of degrees `1` to `4`
  have E1 : c 1 + (α' p + β' p) * c 0 = α p + β p := by
    have := congrArg (coeff 1) hid
    rw [coeff_one_quad_mul, coeff_quad, ← hcS, ← hcS] at this
    simpa using this
  have E : ∀ n, c (n + 2) + (α' p + β' p) * c (n + 1) + α' p * β' p * c n =
      if n = 0 then α p * β p else 0 := by
    intro n
    have := congrArg (coeff (n + 2)) hid
    rw [coeff_quad_mul, coeff_quad, ← hcS, ← hcS, ← hcS] at this
    rw [this]
    rcases n with _ | n <;> simp
  have E2 : c 2 + (α' p + β' p) * c 1 + α' p * β' p * c 0 = α p * β p := (E 0).trans (by simp)
  have E3 : c 3 + (α' p + β' p) * c 2 + α' p * β' p * c 1 = 0 := (E 1).trans (by simp)
  have E4 : c 4 + (α' p + β' p) * c 3 + α' p * β' p * c 2 = 0 := (E 2).trans (by simp)
  -- the denominator does not vanish for `Re s > 1/2`
  have hden : ∀ s : ℂ, 1 / 2 < s.re →
      (1 + α' p * (p : ℂ) ^ (-s)) * (1 + β' p * (p : ℂ) ^ (-s)) ≠ 0 := by
    intro s hs
    have hlt : (p : ℝ) ^ (1 / 2 - s.re) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt) (by linarith)
    have hne : ∀ {a : ℂ}, ‖a‖ ≤ √p → 1 + a * (p : ℂ) ^ (-s) ≠ 0 := fun {a} ha h => by
      have h1 := norm_coeff_mul_cpow_le hp ha s
      rw [show a * (p : ℂ) ^ (-s) = -1 by linear_combination h, norm_neg, norm_one] at h1
      linarith
    exact mul_ne_zero (hne hα') (hne hβ')
  -- with `c₁ = c₂ = 0` in addition the identity reads `num = den`
  refine ⟨fun h s hs => ?_, fun h => ?_⟩
  · have hc1 := h 1 le_rfl
    have hc2 := h 2 (by omega)
    have hc3 := h 3 (by omega)
    have hc4 := h 4 (by omega)
    set x := (p : ℂ) ^ (-s)
    rw [eulerFactor, div_eq_one_iff_eq (hden s hs)]
    linear_combination (-x) * E1 + (-x ^ 2) * E2 + ((α' p + β' p) * x + α' p * β' p * x ^ 2) * hc0 +
      (x + (α' p + β' p) * x ^ 2) * hc1 + x ^ 2 * hc2
  · have hc3 := h 3 le_rfl
    have hc4 := h 4 (by omega)
    -- factor `1 + c₁X + c₂X²` as `(1 + aX)(1 + bX)`
    obtain ⟨a, ha⟩ : ∃ a : ℂ, 1 * (a * a) + (-c 1) * a + c 2 = 0 :=
      exists_quadratic_eq_zero one_ne_zero (IsAlgClosed.isSquare _)
    set b := c 1 - a with hb_def
    have hab : a * b = c 2 := by rw [hb_def]; linear_combination -ha
    -- the polynomial identity `(1 + α'x)(1 + β'x)(1 + ax)(1 + bx) = (1 + αx)(1 + βx)`
    have key : ∀ x : ℂ, (1 + α' p * x) * (1 + β' p * x) * ((1 + a * x) * (1 + b * x)) =
        (1 + α p * x) * (1 + β p * x) := by
      intro x
      linear_combination x * E1 + x ^ 2 * E2 + x ^ 3 * E3 + x ^ 4 * E4 - x ^ 3 * hc3 -
        x ^ 4 * hc4 - (α' p + β' p) * x ^ 4 * hc3 -
        ((α' p + β' p) * x + α' p * β' p * x ^ 2) * hc0 +
        (x + (α' p + β' p) * x ^ 2 + α' p * β' p * x ^ 3) * hb_def +
        (x ^ 2 + (α' p + β' p) * x ^ 3 + α' p * β' p * x ^ 4) * hab
    have mem : ∀ e : ℂ, (∀ x : ℂ, 1 + e * x = 0 →
        (1 + α p * x) * (1 + β p * x) = 0) → e = α p ∨ e = β p ∨ e = 0 := by
      intro e he
      by_cases he0 : e = 0
      · exact Or.inr (Or.inr he0)
      have h0 := he (-e⁻¹) (by field_simp; ring)
      rcases mul_eq_zero.mp h0 with h1 | h1
      · left
        field_simp at h1
        linear_combination h1
      · right; left
        field_simp at h1
        linear_combination h1
    refine ⟨a, b, mem a fun x hx => by rw [← key x, hx]; ring,
      mem b fun x hx => by rw [← key x, hx]; ring, fun s hs => ?_⟩
    rw [eulerFactor, eulerFactor, div_eq_iff (hden s hs), ← key]
    simp
    ring

end OesterleFundamentalIdentity
end MetaMathlibExt
