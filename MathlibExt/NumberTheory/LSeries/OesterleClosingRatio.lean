/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.LSeries.OesterleClosingProductBound
public import MathlibExt.NumberTheory.LSeries.OesterleLowerBoundJ
public import MathlibExt.NumberTheory.QuadraticForms.OesterleClosingEstimates

/-!
# The ratio of Oesterlé's closing constants

There are `λ₀` and `c₇(λ) → 0` such that, for `d ≥ e^{λh}` with `λ ≥ λ₀`, `V ≥ e²`, `α₆ > 0` and
`α₅/α₆ ≤ 1 + c₇(λ)`, uniformly in `G`, `d` and `h`
(`MetaMathlibExt.OesterleFundamentalIdentity.exists_closingConstants_ratio_le`).
-/

@[expose] public section

namespace MetaMathlibExt
namespace OesterleFundamentalIdentity

open Real Finset Filter Topology

-- Oesterlé's `V = (d/4)^{1/h}`.
private noncomputable def cV (d h : ℕ) : ℝ := ((d : ℝ) / 4) ^ (1 / (h : ℝ))

-- Oesterlé's `α₅`, with `α₁ = (1 + h/U)(1 + V^{-1})/(1 - V^{-1})` and the constants of the bound
-- for `J(U*)`.
private noncomputable def cAlphaFive (M : ℝ) (d h : ℕ) : ℝ :=
  (1 + h / oesterleU d h) * (1 + (cV d h)⁻¹) / (1 - (cV d h)⁻¹) +
    M / 72 / (2 * π ^ 4 / 3 * M ^ (3 / 2 : ℝ)) * (h / √(oesterleU d h)) *
      (|log (d * M / oesterleU d h)| + 3) ^ 4 +
    4 * π ^ 2 * exp 1 * M ^ (3 / 2 : ℝ) * max 2 (log (4 * M)) /
      (2 * π ^ 4 / 3 * M ^ (3 / 2 : ℝ)) * (h / √(d : ℝ))

-- The product over the primes of `P(d)` at least `U`.
private noncomputable def cAbove (d h : ℕ) : ℝ :=
  ∏ p ∈ (d.primeFactors.erase (d.primeFactors.sup id)).filter (fun p : ℕ => oesterleU d h ≤ p),
    (1 + 1 / (p : ℝ))









-- `V = (d/4)^{1/h} ≥ e²` once `d ≥ e^{λh}` with `λ ≥ 2 + log 4`.
private lemma exp_two_le_cV {d h : ℕ} {lam : ℝ} (hh : 1 ≤ h) (hlam : 2 + log 4 ≤ lam)
    (hd : exp (lam * h) ≤ d) : exp 2 ≤ cV d h := by
  have hhR : (1 : ℝ) ≤ h := by exact_mod_cast hh
  have h4 : exp (2 * h) * 4 ≤ d := by
    have : exp (2 * h) * 4 ≤ exp (lam * h) := by
      rw [show (4 : ℝ) = exp (log 4) by rw [exp_log (by norm_num)], ← exp_add]
      exact exp_le_exp.2 (by nlinarith [log_nonneg (show (1 : ℝ) ≤ 4 by norm_num)])
    exact this.trans hd
  have : (exp (2 * h)) ^ (1 / (h : ℝ)) ≤ cV d h :=
    rpow_le_rpow (exp_pos _).le (by rw [le_div_iff₀ (by norm_num)]; exact h4) (by positivity)
  rwa [← exp_mul, show 2 * (h : ℝ) * (1 / h) = 2 by field_simp] at this

-- `(1 + U^{-1/2})^{2 log₂ h} - 1 ≤ ε` for `ε ≤ 1`, from `(h/√U)(|L| + 3)⁴ ≤ ε`: the factor
-- `(|L| + 3)⁴` is at least `81`, so `h/√U ≤ ε/81`; with `u = U^{-1/2}` and `s = 2 log₂ h ≤ 2h`,
-- `(1 + u)^s - 1 ≤ e^{us} - 1 ≤ 2us ≤ 4ε/81`.
private lemma one_add_rpow_neg_half_rpow_sub_one_le {U ε L : ℝ} {h : ℕ} (hh : 1 ≤ h)
    (hU : 0 < U) (hε : ε ≤ 1) (hb : |(h : ℝ) / √U * (|L| + 3) ^ 4| ≤ ε) :
    |(1 + U ^ (-(1 / 2) : ℝ)) ^ (2 * logb 2 (h : ℝ)) - 1| ≤ ε := by
  have hhR : (1 : ℝ) ≤ h := by exact_mod_cast hh
  have hsU : 0 < √U := sqrt_pos.2 hU
  have hx0 : 0 ≤ (h : ℝ) / √U := by positivity
  have h3 : (3 : ℝ) ≤ |L| + 3 := by linarith [abs_nonneg L]
  have h81 : (81 : ℝ) ≤ (|L| + 3) ^ 4 :=
    calc (81 : ℝ) = 3 ^ 4 := by norm_num
      _ ≤ (|L| + 3) ^ 4 := pow_le_pow_left₀ (by norm_num) h3 4
  have hxε : (h : ℝ) / √U * 81 ≤ ε :=
    (mul_le_mul_of_nonneg_left h81 hx0).trans ((le_abs_self _).trans hb)
  have hε0 : 0 ≤ ε := (abs_nonneg _).trans hb
  have hu : U ^ (-(1 / 2) : ℝ) = (√U)⁻¹ := by
    rw [rpow_neg hU.le, sqrt_eq_rpow]
  rw [hu]
  set u := (√U)⁻¹ with hu_def
  have hu0 : 0 ≤ u := by positivity
  have hlogb : logb 2 (h : ℝ) < h := by
    have h1 : (h : ℝ) < 2 ^ h := by exact_mod_cast Nat.lt_two_pow_self
    have := logb_lt_logb (b := 2) (by norm_num) (by linarith) h1
    rwa [logb_pow, logb_self_eq_one (by norm_num), mul_one] at this
  have hs0 : 0 ≤ 2 * logb 2 (h : ℝ) := by
    have := logb_nonneg (b := 2) (by norm_num) hhR
    linarith
  set s := 2 * logb 2 (h : ℝ) with hs_def
  have hus : u * s ≤ 2 * ((h : ℝ) / √U) := by
    rw [div_eq_mul_inv, ← hu_def]
    nlinarith [mul_le_mul_of_nonneg_left hlogb.le hu0]
  have hus0 : 0 ≤ u * s := mul_nonneg hu0 hs0
  have hus1 : u * s ≤ 1 := by linarith
  have hup : (1 + u) ^ s ≤ exp (u * s) := by
    rw [exp_mul]
    exact rpow_le_rpow (by linarith) (by linarith [add_one_le_exp u]) hs0
  have hge : 1 ≤ (1 + u) ^ s := one_le_rpow (by linarith) hs0
  have hexp := abs_exp_sub_one_le (x := u * s) (by rw [abs_of_nonneg hus0]; exact hus1)
  rw [abs_of_nonneg hus0] at hexp
  rw [abs_of_nonneg (by linarith)]
  linarith [le_abs_self (exp (u * s) - 1)]



-- For each small `ε`, a threshold `Λ` beyond which `V ≥ e²`, `α₆ ≥ (1 - 2ε)(1 - 14ε)` and
-- `α₅ · ∏_{p ∈ P(d), p ≥ U} (1 + 1/p) ≤ ((1 + ε)²/(1 - ε) + Kε)(1 + ε)`.
private lemma closing_eps {M : ℝ} (hM : 0 < M) {c₁ : ℂ} (hc₁ : c₁ ≠ 0) (c₂ : ℂ) (c₃ : ℝ)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 100) :
    ∃ Λ : ℝ, ∀ lam : ℝ, Λ ≤ lam → ∀ d : ℕ,
      ImaginaryQuadraticDiscriminant.IsFundamentalImaginaryQuadraticDiscriminant (-(d : ℤ)) →
      ∀ α β α' β' : ℕ → ℂ,
      (∀ p : ℕ, p.Prime → ‖α p‖ ≤ √p ∧ ‖β p‖ ≤ √p ∧ ‖α' p‖ ≤ √p ∧ ‖β' p‖ ≤ √p) →
      ∀ P ⊆ d.primeFactors.erase (d.primeFactors.sup id),
      exp (lam * gaussClassNumber (-(d : ℤ))) ≤ d →
      exp 2 ≤ cV d (gaussClassNumber (-(d : ℤ))) ∧
        (1 - 2 * ε) * (1 - 14 * ε) ≤ closingAlphaSix α β α' β' P
          (cV d (gaussClassNumber (-(d : ℤ)))) d c₁ c₂ c₃ ∧
        0 ≤ cAlphaFive M d (gaussClassNumber (-(d : ℤ))) ∧
        1 ≤ cAbove d (gaussClassNumber (-(d : ℤ))) ∧
        cAlphaFive M d (gaussClassNumber (-(d : ℤ))) * cAbove d (gaussClassNumber (-(d : ℤ))) ≤
          ((1 + ε) ^ 2 / (1 - ε) + (M / 72 / (2 * π ^ 4 / 3 * M ^ (3 / 2 : ℝ)) +
            4 * π ^ 2 * exp 1 * M ^ (3 / 2 : ℝ) * max 2 (log (4 * M)) /
              (2 * π ^ 4 / 3 * M ^ (3 / 2 : ℝ))) * ε) * (1 + ε) := by
  obtain ⟨lam₁, H⟩ := exists_closingErrorTerms_le M hε
  obtain ⟨C, hC0, HC⟩ := exists_closingPrimes_bounds
  have hc₁0 : 0 < ‖c₁‖ := norm_pos_iff.2 hc₁
  refine ⟨max (max lam₁ (2 + log 4)) (max 1 (max (‖c₂‖ / ε)
    (|c₃| * 5 / ‖c₁‖ * C / ε))), ?_⟩
  intro lam hlam d hD α β α' β' hC2 P hP hd
  have hlam1 : lam₁ ≤ lam := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hlam
  have hlam2 : 2 + log 4 ≤ lam := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hlam
  have hlam3 : 1 ≤ lam := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hlam
  have hlam4 : ‖c₂‖ ≤ ε * lam := by
    have := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
      (le_max_right _ _)) hlam
    rwa [div_le_iff₀ hε, mul_comm] at this
  have hlam5 : |c₃| * 5 / ‖c₁‖ * C ≤ ε * lam := by
    have := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _))
      (le_max_right _ _)) hlam
    exact ((div_le_iff₀ hε).1 this).trans_eq (mul_comm _ _)
  obtain ⟨hh, hcardPd, hm1, hm2, hprod⟩ := HC d hD
  have hhR : (1 : ℝ) ≤ gaussClassNumber (-(d : ℤ)) := by exact_mod_cast hh
  have hlogb : 0 ≤ logb 2 (gaussClassNumber (-(d : ℤ)) : ℝ) := logb_nonneg (by norm_num) hhR
  have hPprime : ∀ p ∈ P, p.Prime := fun p hp =>
    Nat.prime_of_mem_primeFactors (mem_of_mem_erase (hP hp))
  have hPcard : (P.card : ℝ) ≤ logb 2 (gaussClassNumber (-(d : ℤ)) : ℝ) + 1 := by
    have : (P.card : ℝ) ≤ (d.primeFactors.erase (d.primeFactors.sup id)).card := by
      exact_mod_cast card_le_card hP
    linarith
  have hd1 : exp (lam₁ * gaussClassNumber (-(d : ℤ))) ≤ d :=
    (exp_le_exp.2 (mul_le_mul_of_nonneg_right hlam1 (by positivity))).trans hd
  obtain ⟨ia, ib, ic, iD, -, ig⟩ :=
    H d (oesterleM (gaussClassNumber (-(d : ℤ)))) _ P hh hm1 hm2 hPprime hPcard hd1
  have hd0 : (0 : ℝ) < d := (exp_pos _).trans_le hd
  have hL : lam * gaussClassNumber (-(d : ℤ)) ≤ log d := (le_log_iff_exp_le hd0).2 hd
  have hL1 : lam ≤ log d := le_trans (le_mul_of_one_le_right (by linarith) hhR) hL
  have hVe := exp_two_le_cV hh hlam2 hd
  have hVdef : cV d (gaussClassNumber (-(d : ℤ))) =
      ((d : ℝ) / 4) ^ (1 / (gaussClassNumber (-(d : ℤ)) : ℝ)) := rfl
  rw [← hVdef] at iD
  obtain ⟨-, hlogV, ht0, htε, htl, ht2, ht4⟩ := closing_quarter_facts hVe iD
  have ht4ε : cV d (gaussClassNumber (-(d : ℤ))) ^ (-(1 / 4) : ℝ) ≤ 1 := by linarith
  -- `U ≥ 1`
  have hUdef : oesterleU d (gaussClassNumber (-(d : ℤ))) =
      (√(d : ℝ) / 2) ^ (1 / oesterleM (gaussClassNumber (-(d : ℤ)))) := rfl
  rw [← hUdef] at ia ib
  have hU0 : 0 < oesterleU d (gaussClassNumber (-(d : ℤ))) :=
    rpow_pos_of_pos (div_pos (sqrt_pos.2 hd0) two_pos) _
  have ie := one_add_rpow_neg_half_rpow_sub_one_le hh hU0 (by linarith) ib
  have hUh : (gaussClassNumber (-(d : ℤ)) : ℝ) / oesterleU d (gaussClassNumber (-(d : ℤ))) ≤ ε :=
    (abs_le.1 ia).2
  have hU1 : 1 ≤ oesterleU d (gaussClassNumber (-(d : ℤ))) := by
    rw [div_le_iff₀ hU0] at hUh
    nlinarith
  -- `α₅`
  have hb : (cV d (gaussClassNumber (-(d : ℤ))))⁻¹ ≤ ε := by
    rw [ht4]; nlinarith [pow_le_one₀ ht0 ht4ε (n := 3)]
  have hk₆ : 0 ≤ 4 * π ^ 2 * exp 1 * M ^ (3 / 2 : ℝ) * max 2 (log (4 * M)) /
      (2 * π ^ 4 / 3 * M ^ (3 / 2 : ℝ)) := by
    have : (0 : ℝ) ≤ max 2 (log (4 * M)) := le_max_of_le_left (by norm_num)
    positivity
  have hVpos : 0 < cV d (gaussClassNumber (-(d : ℤ))) := (exp_pos 2).trans_le hVe
  obtain ⟨h50, h5⟩ :=
    closing_alphaFive_bound (k₄ := M / 72 / (2 * π ^ 4 / 3 * M ^ (3 / 2 : ℝ))) hε1
    (div_nonneg (Nat.cast_nonneg _) hU0.le) hUh (inv_nonneg.2 hVpos.le) hb (by positivity) hk₆
    (by positivity) (abs_le.1 ib).2 (by positivity) (abs_le.1 ic).2
  have h5eq : cAlphaFive M d (gaussClassNumber (-(d : ℤ))) =
      (1 + (gaussClassNumber (-(d : ℤ)) : ℝ) / oesterleU d (gaussClassNumber (-(d : ℤ)))) *
        (1 + (cV d (gaussClassNumber (-(d : ℤ))))⁻¹) /
          (1 - (cV d (gaussClassNumber (-(d : ℤ))))⁻¹) +
      M / 72 / (2 * π ^ 4 / 3 * M ^ (3 / 2 : ℝ)) *
        ((gaussClassNumber (-(d : ℤ)) : ℝ) / √(oesterleU d (gaussClassNumber (-(d : ℤ)))) *
          (|log (d * M / oesterleU d (gaussClassNumber (-(d : ℤ))))| + 3) ^ 4) +
      4 * π ^ 2 * exp 1 * M ^ (3 / 2 : ℝ) * max 2 (log (4 * M)) /
        (2 * π ^ 4 / 3 * M ^ (3 / 2 : ℝ)) * ((gaussClassNumber (-(d : ℤ)) : ℝ) / √(d : ℝ)) := by
    unfold cAlphaFive; ring
  -- the primes of `P(d)` at least `U`
  have hcardQ : (((d.primeFactors.erase (d.primeFactors.sup id)).filter
      (fun p : ℕ => oesterleU d (gaussClassNumber (-(d : ℤ))) ≤ p)).card : ℝ) ≤
      2 * logb 2 (gaussClassNumber (-(d : ℤ)) : ℝ) := by
    have : (((d.primeFactors.erase (d.primeFactors.sup id)).filter
        (fun p : ℕ => oesterleU d (gaussClassNumber (-(d : ℤ))) ≤ p)).card : ℝ) ≤
        (d.primeFactors.erase (d.primeFactors.sup id)).card := by
      exact_mod_cast card_filter_le _ _
    linarith
  obtain ⟨hA1, hA⟩ :=
    closing_prod_above_le (ε := ε) hU1 (fun p hp => (mem_filter.1 hp).2) hcardQ
    (by linarith only [(abs_le.1 ie).2])
  replace hA1 : 1 ≤ cAbove d (gaussClassNumber (-(d : ℤ))) := hA1
  replace hA : cAbove d (gaussClassNumber (-(d : ℤ))) ≤ 1 + ε := hA
  -- `α₆`
  have hκ := closing_kappa_le (c₃ := c₃) (n := ‖c₁‖) (L := log d)
    (closing_alphaFour_le ht0 (by linarith)).1 (closing_alphaFour_le ht0 (by linarith)).2 hc₁0
    (prod_nonneg fun p _ => inv_nonneg.2 (sq_nonneg _)) (hprod P hP) hC0 hhR hlam5 hL hε.le
  have hS : -4 * ∑ p ∈ P, (p : ℝ) ^ (-(1 / 2) : ℝ) * log p / (1 - (p : ℝ)⁻¹) ≤
      ∑ p ∈ P, (deriv (eulerFactor α β α' β' p) 1 / eulerFactor α β α' β' p 1).re := by
    rw [mul_sum]
    refine sum_le_sum fun p hp => ?_
    have := (re_logDeriv_eulerFactor_ge hC2 (hPprime p hp)).2.2
    rw [logDeriv_apply] at this
    calc -4 * ((p : ℝ) ^ (-(1 / 2) : ℝ) * log p / (1 - (p : ℝ)⁻¹)) =
        -(4 * (p : ℝ) ^ (-(1 / 2) : ℝ) / (1 - (p : ℝ)⁻¹) * log p) := by ring
      _ ≤ _ := this
  have hG : ∑ p ∈ P, (p : ℝ) ^ (-(1 / 2) : ℝ) * log p / (1 - (p : ℝ)⁻¹) ≤ ε * log d := by
    have := (abs_le.1 ig).2
    rw [inv_mul_le_iff₀ (by linarith only [hL1, hlam3])] at this
    linarith only [this]
  have hc2 : -(ε * log d) ≤ c₂.re := by
    have h1 := neg_abs_le c₂.re
    have h2 := Complex.abs_re_le_norm c₂
    have h3 : ε * lam ≤ ε * log d := mul_le_mul_of_nonneg_left hL1 hε.le
    linarith only [h1, h2, h3, hlam4]
  have h6 :=
    closing_alphaSix_bound hε hε1 ht0 htε htl hS hG (by linarith only [hL1, hlam3]) hc2 hκ
  refine ⟨hVe, ?_, h50.trans_eq h5eq.symm, hA1, ?_⟩
  · unfold closingAlphaSix
    rw [ht2, ht4]
    exact h6
  · rw [h5eq]
    exact mul_le_mul h5 hA (zero_le_one.trans hA1) (h50.trans h5)


/-- **The ratio of Oesterlé's closing constants.** Let `M > 0`, `c₁ ≠ 0`, `c₂` and `c₃` be the
constants of the evaluation of `J(U)` (they depend only on `Ψ`, `M` and the path `Δ`). There are
`λ₀` and a function `c₇` with `c₇(λ) → 0` as `λ → ∞` such that the following holds for every
`λ ≥ λ₀`. Let `-d` be a fundamental discriminant, `h = h(-d)` its class number, with
`d ≥ e^{λh}`, let `U = (√d/2)^{1/m}` be Oesterlé's parameter (`oesterleU`), `V = (d/4)^{1/h}`,
`P(d)` the set of primes dividing `d` other than the largest one, `P ⊆ P(d)`, and let
`α_p, β_p, α'_p, β'_p` satisfy (C2). With `α₁ = (1 + h/U)(1 + V^{-1})/(1 - V^{-1})`,
`α₅ = α₁ + (c₄/c₅)(h/√U)(|log(dM/U)| + 3)⁴ + (c₆/c₅)(h/√d)` (the constants of the bound for
`J(U*)`) and `α₆ = closingAlphaSix α β α' β' P V d c₁ c₂ c₃`:
`V ≥ e²`, `α₆ > 0`, `α₅/α₆ ≤ 1 + c₇(λ)`, and even
`α₅ ∏_{p ∈ P(d), p ≥ U} (1 + 1/p) ≤ (1 + c₇(λ)) α₆`, which absorbs the primes of `P(d)` at least
`U`. The statement is existential; the proof gives `λ₀` and `c₇` explicitly (Oesterlé calls them
effectively computable), and they depend only on `M`, `c₁`, `c₂`, `c₃`, not on `G`, `d` or `h`.

Source: J. Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki
exposé 631, Astérisque 121–122 (1985), 309–323, §3.5, `λ₀` and `c₇(λ)` (p. 319, "on vérifie
aisément"), with `P(d)` restricted to the primes below `U` in `α₆`. -/
theorem exists_closingConstants_ratio_le {M : ℝ} (hM : 0 < M) {c₁ : ℂ} (hc₁ : c₁ ≠ 0) (c₂ : ℂ)
    (c₃ : ℝ) :
    ∃ lam₀ : ℝ, ∃ c₇ : ℝ → ℝ, Tendsto c₇ atTop (𝓝 0) ∧ ∀ lam : ℝ, lam₀ ≤ lam → ∀ d : ℕ,
      ImaginaryQuadraticDiscriminant.IsFundamentalImaginaryQuadraticDiscriminant (-(d : ℤ)) →
      ∀ α β α' β' : ℕ → ℂ,
      (∀ p : ℕ, p.Prime → ‖α p‖ ≤ √p ∧ ‖β p‖ ≤ √p ∧ ‖α' p‖ ≤ √p ∧ ‖β' p‖ ≤ √p) →
      ∀ P ⊆ d.primeFactors.erase (d.primeFactors.sup id),
      exp (lam * gaussClassNumber (-(d : ℤ))) ≤ d →
      exp 2 ≤ ((d : ℝ) / 4) ^ (1 / (gaussClassNumber (-(d : ℤ)) : ℝ)) ∧
        0 < closingAlphaSix α β α' β' P (((d : ℝ) / 4) ^ (1 / (gaussClassNumber (-(d : ℤ)) : ℝ)))
            d c₁ c₂ c₃ ∧
        ((1 + gaussClassNumber (-(d : ℤ)) / oesterleU d (gaussClassNumber (-(d : ℤ)))) *
            (1 + (((d : ℝ) / 4) ^ (1 / (gaussClassNumber (-(d : ℤ)) : ℝ)))⁻¹) /
            (1 - (((d : ℝ) / 4) ^ (1 / (gaussClassNumber (-(d : ℤ)) : ℝ)))⁻¹) +
          M / 72 / (2 * π ^ 4 / 3 * M ^ (3 / 2 : ℝ)) *
            (gaussClassNumber (-(d : ℤ)) / √(oesterleU d (gaussClassNumber (-(d : ℤ))))) *
            (|log (d * M / oesterleU d (gaussClassNumber (-(d : ℤ))))| + 3) ^ 4 +
          4 * π ^ 2 * exp 1 * M ^ (3 / 2 : ℝ) * max 2 (log (4 * M)) /
            (2 * π ^ 4 / 3 * M ^ (3 / 2 : ℝ)) * (gaussClassNumber (-(d : ℤ)) / √(d : ℝ))) /
          closingAlphaSix α β α' β' P (((d : ℝ) / 4) ^ (1 / (gaussClassNumber (-(d : ℤ)) : ℝ)))
            d c₁ c₂ c₃ ≤ 1 + c₇ lam ∧
        ((1 + gaussClassNumber (-(d : ℤ)) / oesterleU d (gaussClassNumber (-(d : ℤ)))) *
            (1 + (((d : ℝ) / 4) ^ (1 / (gaussClassNumber (-(d : ℤ)) : ℝ)))⁻¹) /
            (1 - (((d : ℝ) / 4) ^ (1 / (gaussClassNumber (-(d : ℤ)) : ℝ)))⁻¹) +
          M / 72 / (2 * π ^ 4 / 3 * M ^ (3 / 2 : ℝ)) *
            (gaussClassNumber (-(d : ℤ)) / √(oesterleU d (gaussClassNumber (-(d : ℤ))))) *
            (|log (d * M / oesterleU d (gaussClassNumber (-(d : ℤ))))| + 3) ^ 4 +
          4 * π ^ 2 * exp 1 * M ^ (3 / 2 : ℝ) * max 2 (log (4 * M)) /
            (2 * π ^ 4 / 3 * M ^ (3 / 2 : ℝ)) * (gaussClassNumber (-(d : ℤ)) / √(d : ℝ))) *
          (∏ p ∈ (d.primeFactors.erase (d.primeFactors.sup id)).filter
            (fun p : ℕ => oesterleU d (gaussClassNumber (-(d : ℤ))) ≤ p), (1 + 1 / (p : ℝ))) ≤
          (1 + c₇ lam) * closingAlphaSix α β α' β' P
            (((d : ℝ) / 4) ^ (1 / (gaussClassNumber (-(d : ℤ)) : ℝ)))
            d c₁ c₂ c₃ := by
  set K := M / 72 / (2 * π ^ 4 / 3 * M ^ (3 / 2 : ℝ)) +
    4 * π ^ 2 * exp 1 * M ^ (3 / 2 : ℝ) * max 2 (log (4 * M)) / (2 * π ^ 4 / 3 * M ^ (3 / 2 : ℝ))
  have hK : 0 ≤ K := by
    have : (0 : ℝ) ≤ max 2 (log (4 * M)) := le_max_of_le_left (by norm_num)
    positivity
  set F : ℝ → ℝ := fun ε => ((1 + ε) ^ 2 / (1 - ε) + K * ε) * (1 + ε) /
    ((1 - 2 * ε) * (1 - 14 * ε)) - 1
  set Q : ℝ → ℝ → Prop := fun lam c => ∀ d : ℕ,
    ImaginaryQuadraticDiscriminant.IsFundamentalImaginaryQuadraticDiscriminant (-(d : ℤ)) →
    ∀ α β α' β' : ℕ → ℂ,
    (∀ p : ℕ, p.Prime → ‖α p‖ ≤ √p ∧ ‖β p‖ ≤ √p ∧ ‖α' p‖ ≤ √p ∧ ‖β' p‖ ≤ √p) →
    ∀ P ⊆ d.primeFactors.erase (d.primeFactors.sup id),
    exp (lam * gaussClassNumber (-(d : ℤ))) ≤ d →
    cAlphaFive M d (gaussClassNumber (-(d : ℤ))) * cAbove d (gaussClassNumber (-(d : ℤ))) ≤
      (1 + c) * closingAlphaSix α β α' β' P (cV d (gaussClassNumber (-(d : ℤ)))) d c₁ c₂ c₃
  -- for `λ` beyond the threshold of `ε`, `F ε` is an admissible constant
  have hkey : ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 100 → ∃ Λ : ℝ, ∀ lam, Λ ≤ lam → 0 ≤ F ε ∧ Q lam (F ε) := by
    intro ε hε hε1
    obtain ⟨Λ, HΛ⟩ := closing_eps hM hc₁ c₂ c₃ hε hε1
    have hD : 0 < (1 - 2 * ε) * (1 - 14 * ε) := mul_pos (by linarith) (by linarith)
    have hN1 : 1 ≤ ((1 + ε) ^ 2 / (1 - ε) + K * ε) * (1 + ε) := by
      have h1 : 1 ≤ (1 + ε) ^ 2 / (1 - ε) := by
        rw [le_div_iff₀ (by linarith)]; nlinarith
      nlinarith [mul_nonneg hK hε.le]
    have hD1 : (1 - 2 * ε) * (1 - 14 * ε) ≤ 1 := by nlinarith
    have hF : 1 + F ε = ((1 + ε) ^ 2 / (1 - ε) + K * ε) * (1 + ε) /
        ((1 - 2 * ε) * (1 - 14 * ε)) := by simp only [F]; ring
    refine ⟨Λ, fun lam hlam => ⟨?_, ?_⟩⟩
    · have : 1 ≤ 1 + F ε := by rw [hF, le_div_iff₀ hD]; linarith
      linarith
    · intro d hd α β α' β' hC2 P hP hdl
      obtain ⟨-, h6, -, -, h5⟩ := HΛ lam hlam d hd α β α' β' hC2 P hP hdl
      refine h5.trans ?_
      rw [hF]
      calc ((1 + ε) ^ 2 / (1 - ε) + K * ε) * (1 + ε)
          = ((1 + ε) ^ 2 / (1 - ε) + K * ε) * (1 + ε) / ((1 - 2 * ε) * (1 - 14 * ε)) *
              ((1 - 2 * ε) * (1 - 14 * ε)) := (div_mul_cancel₀ _ hD.ne').symm
        _ ≤ _ := mul_le_mul_of_nonneg_left h6 (div_nonneg (by linarith) hD.le)
  set c₇ : ℝ → ℝ := fun lam => sInf {c : ℝ | 0 ≤ c ∧ Q lam c}
  have hc₇0 : ∀ lam, 0 ≤ c₇ lam := fun lam => Real.sInf_nonneg fun c hc => hc.1
  obtain ⟨Λ₀, HΛ₀⟩ := hkey (1 / 100) (by norm_num) le_rfl
  obtain ⟨Λ₁, H₁⟩ := closing_eps hM hc₁ c₂ c₃ (ε := 1 / 100) (by norm_num) le_rfl
  refine ⟨max Λ₀ Λ₁, c₇, ?_, ?_⟩
  · -- `c₇(λ) → 0`
    rw [Metric.tendsto_atTop]
    intro δ hδ
    have hFc : ContinuousAt F 0 := by
      simp only [F]
      fun_prop (disch := norm_num)
    have hF0 : F 0 = 0 := by simp only [F]; norm_num
    obtain ⟨r, hr, hrF⟩ := Metric.continuousAt_iff.1 hFc δ hδ
    set ε := min (r / 2) (1 / 100)
    have hε : 0 < ε := lt_min (by linarith) (by norm_num)
    have hε1 : ε ≤ 1 / 100 := min_le_right _ _
    have hεr : dist ε 0 < r := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hε]
      exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
    obtain ⟨Λ, HΛ⟩ := hkey ε hε hε1
    refine ⟨Λ, fun lam hlam => ?_⟩
    have hmem : F ε ∈ {c : ℝ | 0 ≤ c ∧ Q lam c} := HΛ lam hlam
    have hle : c₇ lam ≤ F ε := csInf_le ⟨0, fun c hc => hc.1⟩ hmem
    have := hrF hεr
    rw [hF0, Real.dist_eq, sub_zero] at this
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hc₇0 lam)]
    exact lt_of_le_of_lt hle (lt_of_le_of_lt (le_abs_self _) this)
  · intro lam hlam d hd α β α' β' hC2 P hP hdl
    change exp 2 ≤ cV d (gaussClassNumber (-(d : ℤ))) ∧
      0 < closingAlphaSix α β α' β' P (cV d (gaussClassNumber (-(d : ℤ)))) d c₁ c₂ c₃ ∧
      cAlphaFive M d (gaussClassNumber (-(d : ℤ))) /
        closingAlphaSix α β α' β' P (cV d (gaussClassNumber (-(d : ℤ)))) d c₁ c₂ c₃ ≤
          1 + c₇ lam ∧
      cAlphaFive M d (gaussClassNumber (-(d : ℤ))) * cAbove d (gaussClassNumber (-(d : ℤ))) ≤
        (1 + c₇ lam) *
          closingAlphaSix α β α' β' P (cV d (gaussClassNumber (-(d : ℤ)))) d c₁ c₂ c₃
    obtain ⟨hVe, h6, h50, hA1, -⟩ := H₁ lam (le_trans (le_max_right _ _) hlam) d hd α β α' β'
      hC2 P hP hdl
    have h6pos : 0 < closingAlphaSix α β α' β' P (cV d (gaussClassNumber (-(d : ℤ)))) d c₁ c₂ c₃ :=
      lt_of_lt_of_le (by norm_num) h6
    have hne : ({c : ℝ | 0 ≤ c ∧ Q lam c}).Nonempty :=
      ⟨F (1 / 100), HΛ₀ lam (le_trans (le_max_left _ _) hlam)⟩
    have hbound : cAlphaFive M d (gaussClassNumber (-(d : ℤ))) *
        cAbove d (gaussClassNumber (-(d : ℤ))) ≤ (1 + c₇ lam) *
          closingAlphaSix α β α' β' P (cV d (gaussClassNumber (-(d : ℤ)))) d c₁ c₂ c₃ := by
      have hlow : cAlphaFive M d (gaussClassNumber (-(d : ℤ))) *
          cAbove d (gaussClassNumber (-(d : ℤ))) /
            closingAlphaSix α β α' β' P (cV d (gaussClassNumber (-(d : ℤ)))) d c₁ c₂ c₃ - 1 ≤
          c₇ lam := by
        refine le_csInf hne fun c hc => ?_
        have := hc.2 d hd α β α' β' hC2 P hP hdl
        rw [sub_le_iff_le_add, div_le_iff₀ h6pos]
        linarith
      rw [sub_le_iff_le_add, div_le_iff₀ h6pos] at hlow
      linarith
    refine ⟨hVe, h6pos, ?_, hbound⟩
    rw [div_le_iff₀ h6pos]
    refine le_trans ?_ hbound
    exact le_mul_of_one_le_right h50 hA1

end OesterleFundamentalIdentity
end MetaMathlibExt
