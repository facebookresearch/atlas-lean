/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.LSeries.OesterleClosingInequalities
public import MathlibExt.NumberTheory.LSeries.OesterleProductComparison
public import MathlibExt.NumberTheory.LSeries.OesterleNonSmoothPart

/-!
# Closing the proof of Oesterlé's Théorème 2

The case distinction `d < e^{λh}` / `d ≥ e^{λh}` that ends Oesterlé's proof:
`min(1, ∏_{p ∈ P(d)} |G_p(1)|/(1 + p^{-1})) log d ≤ sup(λ, (c₅/|c₁|)(1 + c₇(λ)) κ(λ)) h`
(`MetaMathlibExt.OesterleFundamentalIdentity.oesterle_theorem_two_closing`).
-/

@[expose] public section

namespace MetaMathlibExt
namespace OesterleFundamentalIdentity

open Complex Set Filter Topology
open scoped LSeries.notation

-- Combining (3.5.5), (3.5.6) and `α₅/α₆ ≤ 1 + c₇`.
private lemma closing_combine {a5 a6 c1n c5 Lg A Q h c7 J : ℝ} (h6 : 0 < a6) (hr : a5 / a6 ≤ 1 + c7)
    (h55 : J ≤ c5 * a5 * h * Q) (h56 : c1n * a6 * Lg * A ≤ J) (hc5 : 0 ≤ c5) (hh : 0 ≤ h)
    (hQ : 0 ≤ Q) : c1n * Lg * A ≤ c5 * (1 + c7) * h * Q := by
  have ha5 : a5 ≤ (1 + c7) * a6 := by rwa [div_le_iff₀ h6] at hr
  have h1 : c1n * a6 * Lg * A ≤ c5 * ((1 + c7) * a6) * h * Q :=
    h56.trans (h55.trans (by
      have := mul_le_mul_of_nonneg_left ha5 (mul_nonneg (mul_nonneg hc5 hh) hQ)
      nlinarith [this]))
  have h2 : (c1n * Lg * A) * a6 ≤ (c5 * (1 + c7) * h * Q) * a6 := by nlinarith [h1]
  exact le_of_mul_le_mul_right h2 h6

-- `(1 + x)/(1 - x) ≤ (1 + x)^3` for `0 ≤ x ≤ 1/2`.
private lemma ratio_le_cube {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1 / 2) :
    (1 + x) / (1 - x) ≤ (1 + x) ^ 3 := by
  rw [div_le_iff₀ (by linarith)]
  nlinarith [mul_nonneg hx0 hx0, mul_nonneg (mul_nonneg hx0 hx0) hx0]


/-- **Closing the proof of Théorème 2.** Let `M > 0`, `γ(s) = M^s Γ(s)²` and `Ψ = L(ψ, ·)`, and
assume the hypotheses of the evaluation of `J(U)`: `Ψ'` agrees with `Ψ` on `Re s > 1` and is
defined on an open set `W ⊇ {Re s ≥ 1}`, `γΨ'` is of rapid decay in the vertical strips of
`Re s ≥ 1`, `Ψ' = (s - 1) Ψ₁` on `W` with `Ψ₁` holomorphic on `W` and `Ψ₁(1) ≠ 0`, `σ > 3/2`,
`0 < η ≤ 1/4`, `η' > 0` and the rectangle `[1 - η, σ] × [-η', η']` lies in `W`. Assume also
Oesterlé's condition (C1) on `ψ`, `|ψ_n n^{-1/2}| ≤ z_n` with `z_n` the coefficients of `ζ(2s)²`,
and that `Ψ` converges absolutely on `Re s > 1`. Let `c₁ = M Ψ₁(1)` and `c₅ = (2π⁴/3) M^{3/2}`.

There are `λ₀`, a function `c₇` with `c₇(λ) → 0` as `λ → ∞` and a function `κ` with `κ(λ) ≥ 1`
for `λ ≥ λ₀` such that the following holds for every `λ ≥ λ₀`. Let `-d` be a fundamental
discriminant with `d > 4`, `h = h(-d)` and `P(d)` the set of primes dividing `d` other than the
largest. Let `G = ∑ g_n n^{-s}` and `F` satisfy:
* `G` converges absolutely on `Re s > 3/2` and equals `∏_p G_p` there, where `G_p` are Oesterlé's
  Euler factors with parameters `α_p, β_p, α'_p, β'_p` of absolute value at most `√p` (C2);
* `|g_n n^{-1/2}| ≤ (b ⍟ b)(n)` for `n ≥ 1`, where `b` are the coefficients of the series of the
  reduced forms of discriminant `-d` (C1);
* `F` is entire, `F(s) = d^s M^s Γ(s)² Ψ(s) G(s)` for `Re s > 3/2`, `F` is of rapid decay in every
  vertical strip, `F(2 - s) = F(s)`, and `F = (s - 1)³ F₁` with `F₁` entire.

Then `min(1, ∏_{p ∈ P(d)} |G_p(1)|/(1 + p^{-1})) log d ≤ sup(λ, (c₅/|c₁|)(1 + c₇(λ)) κ(λ)) h`.
The statement is existential; in the proof `κ` is the constant `2`, and `λ₀`, `c₇` come from
`oesterle_closing_inequalities` and `exists_closingErrorTerms_le`; it does not record Oesterlé's
claim (p. 319) that `c₇` is effectively computable.

Source: J. Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki
exposé 631, Astérisque 121–122 (1985), 309–323, end of §3.5 (p. 319), the case distinction
`d ≥ e^{λh}` and the constant of Théorème 2. -/
theorem oesterle_theorem_two_closing {M : ℝ} (hM : 0 < M) {W : Set ℂ} {Ψ' Ψ₁ : ℂ → ℂ}
    {ψ : ℕ → ℂ} (hWo : IsOpen W) (hsub : {s : ℂ | 1 ≤ s.re} ⊆ W)
    (hΨ'eq : ∀ s : ℂ, 1 < s.re → Ψ' s = LSeries ψ s)
    (hdec : RapidDecayInStrips (fun s => (M : ℂ) ^ s * Gamma s ^ 2 * Ψ' s) (Ici 1))
    (hΨ₁ : DifferentiableOn ℂ Ψ₁ W) (hΨfac : ∀ s ∈ W, Ψ' s = (s - 1) * Ψ₁ s) (hΨ₁1 : Ψ₁ 1 ≠ 0)
    (hψ : ∀ n ≠ 0, ‖ψ n * (n : ℂ) ^ (-(1 / 2 : ℂ))‖ ≤ zetaTwoSqCoeffs n)
    (hψs : ∀ s : ℂ, 1 < s.re → LSeriesSummable ψ s)
    {σ : ℝ} (hσ : 3 / 2 < σ) {η η' : ℝ} (hη : 0 < η) (hη4 : η ≤ 1 / 4) (hη' : 0 < η')
    (hR : Icc (1 - η) σ ×ℂ Icc (-η') η' ⊆ W) :
    ∃ lam₀ : ℝ, ∃ c₇ κ : ℝ → ℝ, Tendsto c₇ atTop (𝓝 0) ∧ (∀ lam, lam₀ ≤ lam → 1 ≤ κ lam) ∧
      ∀ lam : ℝ, lam₀ ≤ lam → ∀ d : ℕ,
      ImaginaryQuadraticDiscriminant.IsFundamentalImaginaryQuadraticDiscriminant (-(d : ℤ)) →
      4 < d → ∀ (g α β α' β' : ℕ → ℂ) (F : ℂ → ℂ),
      (∀ s : ℂ, 3 / 2 < s.re → LSeriesSummable g s) →
      (∀ s : ℂ, 3 / 2 < s.re →
        HasProd (fun p : Nat.Primes => eulerFactor α β α' β' p s) (LSeries g s)) →
      (∀ p : ℕ, p.Prime → ‖α p‖ ≤ √p ∧ ‖β p‖ ≤ √p ∧ ‖α' p‖ ≤ √p ∧ ‖β' p‖ ≤ √p) →
      (∀ n ≠ 0, ‖g n * (n : ℂ) ^ (-(1 / 2 : ℂ))‖ ≤
        (reducedFormsCoeffs (reducedFormsOfDiscriminant (-(d : ℤ))) ⍟
          reducedFormsCoeffs (reducedFormsOfDiscriminant (-(d : ℤ)))) n) →
      Differentiable ℂ F →
      (∀ s : ℂ, 3 / 2 < s.re →
        F s = ((d : ℝ) : ℂ) ^ s * ((M : ℂ) ^ s * Gamma s ^ 2) * LSeries ψ s * LSeries g s) →
      RapidDecayInStrips F univ → (∀ s, F (2 - s) = F s) →
      (∃ F₁ : ℂ → ℂ, Differentiable ℂ F₁ ∧ ∀ s, F s = (s - 1) ^ 3 * F₁ s) →
      min 1 (∏ p ∈ d.primeFactors.erase (d.primeFactors.sup id),
          ‖eulerFactor α β α' β' p 1‖ / (1 + (p : ℝ)⁻¹)) * Real.log d ≤
        max lam (2 * Real.pi ^ 4 / 3 * M ^ (3 / 2 : ℝ) / ‖(M : ℂ) * Ψ₁ 1‖ * (1 + c₇ lam) *
          κ lam) * gaussClassNumber (-(d : ℤ)) := by
  obtain ⟨lamA, c₇, hc₇, HA⟩ := oesterle_closing_inequalities hM hWo hsub hΨ'eq hdec hΨ₁ hΨfac
    hΨ₁1 hψ hσ hη hη4 hη' hR (σ' := σ - 1 / 2) (by linarith)
  obtain ⟨lamE, HE⟩ := exists_closingErrorTerms_le M (ε := 1 / 4) (by norm_num)
  obtain ⟨C, -, HC⟩ := exists_closingPrimes_bounds
  have hΨ'd : DifferentiableOn ℂ Ψ' W :=
    ((differentiableOn_id.sub_const 1).mul hΨ₁).congr fun s hs => hΨfac s hs
  refine ⟨max lamA lamE, c₇, fun _ => 2, hc₇, fun _ _ => by norm_num, ?_⟩
  intro lam hlam d hD hd g α β α' β' F hg hprod hC2 hC1 hFd hFeq hFdec hsymm hzero
  have hlamA : lamA ≤ lam := le_trans (le_max_left _ _) hlam
  have hlamE : lamE ≤ lam := le_trans (le_max_right _ _) hlam
  obtain ⟨hh, hcardP, hm1, hm2, -⟩ := HC d hD
  set h := gaussClassNumber (-(d : ℤ)) with hhdef
  set U := oesterleU d h with hUdef
  set Pd := d.primeFactors.erase (d.primeFactors.sup id) with hPddef
  set PU := Pd.filter fun p : ℕ => (p : ℝ) < U with hPUdef
  set c₁ : ℂ := (M : ℂ) * Ψ₁ 1 with hc₁def
  set c₅ : ℝ := 2 * Real.pi ^ 4 / 3 * M ^ (3 / 2 : ℝ) with hc₅def
  have hhR : (1 : ℝ) ≤ h := by exact_mod_cast hh
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hlogd : 0 ≤ Real.log d := Real.log_nonneg (by exact_mod_cast (show 1 ≤ d by omega))
  have hc₁0 : 0 < ‖c₁‖ := norm_pos_iff.2 (mul_ne_zero (by exact_mod_cast hM.ne') hΨ₁1)
  have hc₅₀ : 0 < c₅ := by positivity
  have hX0 : 0 ≤ ∏ p ∈ Pd, ‖eulerFactor α β α' β' p 1‖ / (1 + (p : ℝ)⁻¹) :=
    Finset.prod_nonneg fun p _ => by positivity
  have hmin : min 1 (∏ p ∈ Pd, ‖eulerFactor α β α' β' p 1‖ / (1 + (p : ℝ)⁻¹)) ≤ 1 :=
    min_le_left _ _
  have hmin0 : 0 ≤ min 1 (∏ p ∈ Pd, ‖eulerFactor α β α' β' p 1‖ / (1 + (p : ℝ)⁻¹)) :=
    le_min zero_le_one hX0
  by_cases hdl : Real.exp (lam * h) ≤ d
  swap
  · -- the case `d < e^{λh}`
    push Not at hdl
    have hlog : Real.log d < lam * h := by
      rw [Real.log_lt_iff_lt_exp hd0]; exact hdl
    calc min 1 _ * Real.log d ≤ 1 * Real.log d := mul_le_mul_of_nonneg_right hmin hlogd
      _ ≤ lam * h := by linarith
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  -- the case `d ≥ e^{λh}`
  have HAd := HA lam hlamA d hD g α β α' β' hg hprod hC2 hC1 hdl
  obtain ⟨-, -, -, -, h355, h356, -, h6pos, hratio, -⟩ := HAd
  -- `U ≥ 4h` and the error term `(1 + U^{-1/2})^{2 log₂ h}`
  have hPprime : ∀ p ∈ Pd, p.Prime := fun p hp =>
    Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp)
  have hcardP1 : (Pd.card : ℝ) ≤ Real.logb 2 h + 1 := by linarith
  obtain ⟨ia, ib, -, -, -, -⟩ := HE d (oesterleM h) h Pd hh hm1 hm2 hPprime hcardP1
    ((Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hlamE (by positivity))).trans hdl)
  have hUeq : (√(d : ℝ) / 2) ^ (1 / oesterleM h) = U := rfl
  rw [hUeq] at ia ib
  have hU0 : 0 < U := by rw [← hUeq]; positivity
  have ie := one_add_rpow_neg_half_rpow_sub_one_le hh hU0 (by norm_num) ib
  have hU4 : 4 ≤ U := by
    have := (abs_le.1 ia).2
    rw [div_le_iff₀ hU0] at this
    linarith
  have hU1 : 1 ≤ U := by linarith
  -- `J(U) = -J(U*)`
  obtain ⟨-, hJ, -⟩ := oesterle_fundamental_identity (d := (d : ℝ)) hd0 hM hψs hg hprod hC2 F
    hFd hFeq hFdec hsymm hzero ⟨W, Ψ', hWo, hsub, hΨ'd, hΨ'eq, hdec⟩ hσ
  have hJU := (hJ U hU1).2.2
  have hbr := oesterleIntegral_congr (d := (d : ℝ)) (M := M) (ψ := ψ) (a := 3 / 2) hσ
    (fun s hs => lSeries_sub_partialEuler_eq_lSeries_nonSmooth hg hprod hC2 U hs)
  have hJJ : ‖oesterleIntegral d M ψ (partialEuler α β α' β' U) σ‖ =
      ‖oesterleIntegral (d : ℝ) M ψ
        (L fun n => if n ∈ Nat.smoothNumbers ⌈U⌉₊ then 0 else g n) (σ - 1 / 2 + 1 / 2)‖ := by
    rw [hJU, hbr, norm_neg, sub_add_cancel]
  rw [hJJ] at h356
  have hQ0 : 0 < ∏ p ∈ Pd, (1 + 1 / (p : ℝ)) := Finset.prod_pos fun p _ => by positivity
  have hcomb := closing_combine h6pos hratio h355 h356 hc₅₀.le (by positivity) hQ0.le
  -- the comparison of the products over `P_U(d)` and `P(d)`
  have hb := prod_norm_eulerFactor_div_le (P := Pd) hU4 (α := α) (β := β) (α' := α') (β' := β')
    fun p hp => hC2 p (hPprime p hp)
  set x := U ^ (-(1 / 2 : ℝ)) with hxdef
  have hx0 : 0 ≤ x := by positivity
  have hx2 : x ≤ 1 / 2 := by
    have h1 : U ^ (-(1 / 2 : ℝ)) ≤ (4 : ℝ) ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by norm_num) hU4 (by norm_num)
    have h2 : (4 : ℝ) ^ (-(1 / 2 : ℝ)) = 1 / 2 := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [hxdef]; linarith
  have hB0 : 0 ≤ (1 + x) / (1 - x) := div_nonneg (by linarith) (by linarith)
  have hBpow : ((1 + x) / (1 - x)) ^ (2 * Pd.card) ≤ 2 := by
    have h1 : ((1 + x) / (1 - x)) ^ (2 * Pd.card) ≤ ((1 + x) ^ (2 * Pd.card)) ^ 3 := by
      calc ((1 + x) / (1 - x)) ^ (2 * Pd.card) ≤ ((1 + x) ^ 3) ^ (2 * Pd.card) :=
            pow_le_pow_left₀ hB0 (ratio_le_cube hx0 hx2) _
        _ = ((1 + x) ^ (2 * Pd.card)) ^ 3 := by rw [← pow_mul, ← pow_mul, mul_comm]
    have h2 : (1 + x) ^ (2 * Pd.card) ≤ 1 + 1 / 4 := by
      have h3 : (1 + x) ^ (2 * Pd.card) ≤ (1 + x) ^ (2 * Real.logb 2 h) := by
        rw [← Real.rpow_natCast]
        refine Real.rpow_le_rpow_of_exponent_le (by linarith) ?_
        push_cast
        linarith
      linarith [(abs_le.1 ie).2]
    have h4 : ((1 + x) ^ (2 * Pd.card)) ^ 3 ≤ (1 + 1 / 4) ^ 3 :=
      pow_le_pow_left₀ (by positivity) h2 3
    have h5 : ((1 : ℝ) + 1 / 4) ^ 3 ≤ 2 := by norm_num
    linarith
  -- conclusion
  have hQeq : ∏ p ∈ Pd, (1 + (p : ℝ)⁻¹) = ∏ p ∈ Pd, (1 + 1 / (p : ℝ)) := by
    simp only [one_div]
  rw [hQeq] at hb
  set A := ∏ p ∈ PU, ‖eulerFactor α β α' β' p 1‖ with hAdef
  set Q := ∏ p ∈ Pd, (1 + 1 / (p : ℝ)) with hQdef
  set Bp := ((1 + x) / (1 - x)) ^ (2 * Pd.card) with hBpdef
  have hA0 : 0 ≤ A := Finset.prod_nonneg fun p _ => norm_nonneg _
  have hAL : A * Real.log d ≤ c₅ * (1 + c₇ lam) * h * Q / ‖c₁‖ := by
    rw [le_div_iff₀ hc₁0]
    calc A * Real.log d * ‖c₁‖ = ‖c₁‖ * Real.log d * A := by ring
      _ ≤ _ := hcomb
  have hKh : 0 ≤ c₅ * (1 + c₇ lam) * h := by
    have : 0 ≤ c₅ * (1 + c₇ lam) * h * Q :=
      le_trans (mul_nonneg (mul_nonneg (norm_nonneg _) hlogd) hA0) hcomb
    exact (mul_nonneg_iff_of_pos_right hQ0).1 this
  calc min 1 (∏ p ∈ Pd, ‖eulerFactor α β α' β' p 1‖ / (1 + (p : ℝ)⁻¹)) * Real.log d
      ≤ (∏ p ∈ Pd, ‖eulerFactor α β α' β' p 1‖ / (1 + (p : ℝ)⁻¹)) * Real.log d :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) hlogd
    _ ≤ A * Q⁻¹ * Bp * Real.log d := mul_le_mul_of_nonneg_right hb hlogd
    _ = (A * Real.log d) * Q⁻¹ * Bp := by ring
    _ ≤ (c₅ * (1 + c₇ lam) * h * Q / ‖c₁‖) * Q⁻¹ * Bp :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hAL (by positivity))
          (by positivity)
    _ = c₅ / ‖c₁‖ * (1 + c₇ lam) * h * Bp := by field_simp
    _ ≤ c₅ / ‖c₁‖ * (1 + c₇ lam) * h * 2 :=
        mul_le_mul_of_nonneg_left hBpow (by
          have := div_nonneg hKh hc₁0.le
          rw [show c₅ / ‖c₁‖ * (1 + c₇ lam) * h = c₅ * (1 + c₇ lam) * h / ‖c₁‖ by ring]
          exact this)
    _ = (c₅ / ‖c₁‖ * (1 + c₇ lam) * 2) * h := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

end OesterleFundamentalIdentity
end MetaMathlibExt
