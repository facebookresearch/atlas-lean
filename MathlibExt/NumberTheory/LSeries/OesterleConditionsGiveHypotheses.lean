/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.QuadraticForms.ReducedFormsCoefficients
public import MathlibExt.NumberTheory.LSeries.OesterleFundamentalIdentity
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.PSeriesComplex

/-!
# The conditions of Oesterlé's Théorème 2 give the hypotheses of its proof

Oesterlé's conditions (C1), (C3) and (C4) on `M`, `Ψ = Σ ψ_n n^{-s}` and `G = Σ g_n n^{-s}` are
turned into the forms used by the steps of his proof:
* (C1) in coefficient form, `|ψ_n n^{-1/2}| ≤ z_n` and `|g_n n^{-1/2}| ≤ Σ_{kl = n} b_k b_l` with
  the coefficients `b_n` of the series of reduced forms (Oesterlé's (1.3.2),
  `MetaMathlibExt.reducedFormsCoeffs_eq_nu`), and the absolute convergence of `Ψ` and `G`;
* `F = (s - 1)³ F₁` with `F₁` entire (C3), and `Ψ = (s - 1) Ψ₁` with `Ψ₁(1) ≠ 0` and a rectangle
  `[1 - η, σ] × [-η', η']` inside the domain of `Ψ` (C4), as in the evaluation of `J(U)`.

Condition (C1) for `G` compares its coefficients with those of `(ζ_K(s - 1/2)/ζ(2s - 1))²`, whose
`n`-th coefficient is `√n (ν_D ⋆ ν_D)(n)`, where `ν_D = |μ| ⋆ χ_D`
(`MetaMathlibExt.AbsMoebiusKronecker.nu`) has Dirichlet series `ζ_K(s)/ζ(2s)`
(`MetaMathlibExt.absMoebius_mul_kroneckerSym_values_hasProd`).

## Main results

* `MetaMathlibExt.OesterleFundamentalIdentity.oesterle_conditions_give_hypotheses`.
-/

@[expose] public section

namespace MetaMathlibExt
namespace OesterleFundamentalIdentity

open Complex Set Filter
open scoped LSeries.notation Topology

namespace ConditionsGiveHypotheses

-- `‖a · n^{-1/2}‖ ≤ c` when `‖a‖ ≤ √n · c`.
private lemma norm_mul_cpow_neg_half_le {n : ℕ} (hn : n ≠ 0) {a : ℂ} {c : ℝ}
    (h : ‖a‖ ≤ √(n : ℝ) * c) : ‖a * (n : ℂ) ^ (-(1 / 2 : ℂ))‖ ≤ c := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  rw [norm_mul, norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn),
    show (-(1 / 2 : ℂ)).re = -(1 / 2 : ℝ) by norm_num]
  have hone : √(n : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ)) = 1 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hn0]; norm_num
  calc ‖a‖ * (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ √(n : ℝ) * c * (n : ℝ) ^ (-(1 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_right h (by positivity)
    _ = c := by rw [mul_right_comm, hone, one_mul]

-- Summability transfers from `c` at `s - 1/2` to `a` at `s` when `‖a_n‖ ≤ √n c_n`.
private lemma lSeriesSummable_of_le {a : ℕ → ℂ} {c : ℕ → ℝ}
    (h : ∀ n : ℕ, n ≠ 0 → ‖a n‖ ≤ √(n : ℝ) * c n) {s : ℂ}
    (hc : LSeriesSummable (fun n => (c n : ℂ)) (s - 1 / 2)) : LSeriesSummable a s := by
  refine Summable.of_norm_bounded hc.norm fun n => ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hcn : 0 ≤ c n := nonneg_of_mul_nonneg_right ((norm_nonneg (a n)).trans (h n hn))
    (Real.sqrt_pos.2 hn0)
  rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn, norm_div, norm_div,
    norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn), norm_natCast_cpow_of_pos
      (Nat.pos_of_ne_zero hn), Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hcn,
    show (s - 1 / 2).re = s.re - 1 / 2 by simp, Real.rpow_sub hn0, div_div_eq_mul_div,
    ← Real.sqrt_eq_rpow, mul_comm (c n)]
  exact div_le_div_of_nonneg_right (h n hn) (by positivity)

-- The indicator of the squares has a summable L-series for `Re s > 1/2`.
private lemma lSeriesSummable_squares {s : ℂ} (hs : 1 / 2 < s.re) :
    LSeriesSummable (fun n => ((if IsSquare n then (1 : ℝ) else 0 : ℝ) : ℂ)) s := by
  have h2s : 1 < (2 * s).re := by simp; linarith
  set g : ℕ → ℕ := fun k => (k + 1) ^ 2
  have hg : Function.Injective g := fun k l h => by
    simpa using Nat.pow_left_injective (by norm_num : 2 ≠ 0) h
  unfold LSeriesSummable
  rw [← hg.summable_iff]
  · have hval : ∀ k : ℕ, (LSeries.term (fun n => ((if IsSquare n then (1 : ℝ) else 0 : ℝ) : ℂ)) s
        ∘ g) k = 1 / ((k : ℂ) + 1) ^ (2 * s) := by
      intro k
      have hk : (((k + 1 : ℕ) : ℂ)) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
      simp only [Function.comp_apply, g, LSeries.term_def, pow_eq_zero_iff, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, Nat.succ_ne_zero, ite_false,
        show IsSquare ((k + 1) ^ 2) from ⟨k + 1, sq _⟩, ite_true, ofReal_one]
      rw [show ((k : ℂ) + 1) = ((k + 1 : ℕ) : ℂ) by push_cast; ring, Nat.cast_pow, sq,
        natCast_mul_natCast_cpow, two_mul, cpow_add _ _ hk]
    rw [funext hval]
    simpa using (summable_nat_add_iff 1).2 (Complex.summable_one_div_nat_cpow.2 h2s)
  · intro n hn
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    have hsq : ¬IsSquare n := fun ⟨r, hr⟩ => hn ⟨r - 1, by
      have : r ≠ 0 := by rintro rfl; exact hn0 (by simpa using hr)
      simp only [g]; rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero this), hr, sq]⟩
    simp [hn0, hsq]

-- The coefficients `z_n` of `ζ(2s)²` have a summable L-series for `Re s > 1/2`.
private lemma lSeriesSummable_zetaTwoSq {s : ℂ} (hs : 1 / 2 < s.re) :
    LSeriesSummable (fun n => (zetaTwoSqCoeffs n : ℂ)) s := by
  have h := (lSeriesSummable_squares hs).convolution (lSeriesSummable_squares hs)
  convert h using 1
  funext n
  simp only [zetaTwoSqCoeffs, LSeries.convolution_def, ofReal_sum, ofReal_mul]

-- An entire `F` with `F(1) = F'(1) = F''(1) = 0` is `(s - 1)³ F₁` with `F₁` entire.
private lemma exists_cube_mul {F : ℂ → ℂ} (hF : Differentiable ℂ F)
    (h0 : ∀ k < 3, iteratedDeriv k F 1 = 0) :
    ∃ F₁ : ℂ → ℂ, Differentiable ℂ F₁ ∧ ∀ s, F s = (s - 1) ^ 3 * F₁ s := by
  -- dividing an entire function vanishing at `1` by `s - 1`
  have hdiv : ∀ {H : ℂ → ℂ}, Differentiable ℂ H → H 1 = 0 →
      Differentiable ℂ (dslope H 1) ∧ (∀ s, H s = (s - 1) * dslope H 1 s) ∧
        dslope H 1 1 = deriv H 1 := fun {H} hH hH1 => by
    refine ⟨differentiableOn_univ.1 ((Complex.differentiableOn_dslope univ_mem).2
      hH.differentiableOn), fun s => ?_, dslope_same H 1⟩
    have := sub_smul_dslope H 1 s
    rw [hH1, sub_zero, smul_eq_mul] at this
    exact this.symm
  have hF1 : F 1 = 0 := by simpa using h0 0 (by norm_num)
  obtain ⟨hG, hFG, hG1'⟩ := hdiv hF hF1
  set G := dslope F 1
  have hG1 : G 1 = 0 := by rw [hG1', ← iteratedDeriv_one]; exact h0 1 (by norm_num)
  -- `F'' (1) = 2 G'(1)`
  have hderF : deriv F = fun s => G s + (s - 1) * deriv G s := by
    funext s
    rw [show F = fun s => (s - 1) * G s from funext hFG]
    have h : HasDerivAt (fun s => (s - 1) * G s) (1 * G s + (s - 1) * deriv G s) s :=
      ((hasDerivAt_id s).sub_const 1).mul (hG s).hasDerivAt
    rw [h.deriv]; ring
  have hcont : Continuous (deriv G) := (hG.contDiff (n := 1)).continuous_deriv le_rfl
  have hlin : HasDerivAt (fun s : ℂ => (s - 1) * deriv G s) (deriv G 1) 1 := by
    rw [hasDerivAt_iff_tendsto_slope]
    refine ((hcont.tendsto 1).mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [slope_def_field, sub_self, zero_mul, sub_zero,
      mul_div_cancel_left₀ _ (sub_ne_zero.2 hs)]
  have hF2 : deriv (deriv F) 1 = 2 * deriv G 1 := by
    have h : HasDerivAt (fun s => G s + (s - 1) * deriv G s) (deriv G 1 + deriv G 1) 1 :=
      (hG 1).hasDerivAt.add hlin
    rw [hderF, h.deriv]; ring
  have hG1d : deriv G 1 = 0 := by
    have h2 := h0 2 (by norm_num)
    rw [iteratedDeriv_succ, iteratedDeriv_one, hF2] at h2
    simpa using h2
  obtain ⟨hK, hGK, hK1'⟩ := hdiv hG hG1
  obtain ⟨hL, hKL, -⟩ := hdiv hK (by rw [hK1', hG1d])
  exact ⟨dslope (dslope G 1) 1, hL, fun s => by rw [hFG, hGK, hKL]; ring⟩

-- A rectangle `[1 - η, σ] × [-η', η']` inside an open set containing `Re s ≥ 1`.
private lemma exists_rectangle_subset {V : Set ℂ} (hVo : IsOpen V)
    (hsub : {s : ℂ | 1 ≤ s.re} ⊆ V) {σ : ℝ} (hσ : 1 < σ) :
    ∃ η η' : ℝ, 0 < η ∧ η ≤ 1 / 4 ∧ 0 < η' ∧ Icc (1 - η) σ ×ℂ Icc (-η') η' ⊆ V := by
  obtain ⟨r, hr, hrV⟩ := (isCompact_Icc.reProdIm isCompact_Icc).exists_thickening_subset_open hVo
    (fun z hz => hsub (mem_reProdIm.1 hz).1.1 : Icc 1 σ ×ℂ Icc (-1 : ℝ) 1 ⊆ V)
  refine ⟨min (r / 2) (1 / 4), 1, by positivity, min_le_right _ _, one_pos, fun z hz => ?_⟩
  obtain ⟨⟨hre1, hre2⟩, him⟩ := mem_reProdIm.1 hz
  rcases le_or_gt 1 z.re with h | h
  · exact hsub h
  refine hrV (Metric.mem_thickening_iff.2 ⟨1 + z.im * I, mem_reProdIm.2 ⟨by simp; linarith,
    by simpa using him⟩, ?_⟩)
  rw [dist_eq_norm, show z - (1 + z.im * I) = ((z.re - 1 : ℝ) : ℂ) by
    apply Complex.ext <;> simp, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]
  have := min_le_left (r / 2) (1 / 4)
  linarith

end ConditionsGiveHypotheses

open ConditionsGiveHypotheses in
/-- **The conditions of Oesterlé's Théorème 2 give the hypotheses of its proof.** Let `M > 0`,
`γ(s) = M^s Γ(s)²` and `Ψ(s) = Σ ψ_n n^{-s}` satisfy Oesterlé's conditions (C1),
`Ψ(s) ≪ ζ(2s - 1)²`, that is `|ψ_n| ≤ √n z_n` with `z_n` the coefficients of `ζ(2s)²`
(`zetaTwoSqCoeffs`), and (C4): `Ψ` extends to a holomorphic `Ψ'` on an open `V ⊇ {Re s ≥ 1}`,
`γΨ'` is of rapid decay in the vertical strips of `{Re s ≥ 1}`, and `Ψ'` has a simple zero at
`s = 1`. Then:
* `|ψ_n n^{-1/2}| ≤ z_n`, `Ψ` converges absolutely for `Re s > 1`, and `Ψ' = (s - 1) Ψ₁` on `V`
  with `Ψ₁` holomorphic and `Ψ₁(1) ≠ 0`; for every `σ > 3/2` there are `0 < η ≤ 1/4` and `η' > 0`
  with `[1 - η, σ] × [-η', η'] ⊆ V`;
* for `-d` a fundamental discriminant with `d > 4` and `G(s) = Σ g_n n^{-s}` with (C1),
  `G(s) ≪ (ζ_K(s - 1/2)/ζ(2s - 1))²`, that is `|g_n| ≤ √n (ν_D ⋆ ν_D)(n)` with
  `ν_D = |μ| ⋆ χ_D` the coefficients of `ζ_K(s)/ζ(2s)`: `G` converges absolutely for
  `Re s > 3/2`, `|g_n n^{-1/2}| ≤ Σ_{kl = n} b_k b_l` with `b_n` the coefficients of the series of
  reduced forms (`reducedFormsCoeffs`), and their number is `h(-d)`; and for an entire `F` with a
  zero of order at least `3` at `s = 1` (C3), `F = (s - 1)³ F₁` with `F₁` entire.

Source: J. Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki
exposé 631, Astérisque 121–122 (1985), 309–323, §3, conditions (C1)–(C4) (p. 314), and their use
in §§3.1–3.4 (pp. 314–318), with (1.3.2) (p. 311). -/
theorem oesterle_conditions_give_hypotheses {M : ℝ} {ψ : ℕ → ℂ}
    (hC1ψ : ∀ n : ℕ, n ≠ 0 → ‖ψ n‖ ≤ √(n : ℝ) * zetaTwoSqCoeffs n)
    (hC4 : ∃ (V : Set ℂ) (Ψ' : ℂ → ℂ), IsOpen V ∧ {s : ℂ | 1 ≤ s.re} ⊆ V ∧
      DifferentiableOn ℂ Ψ' V ∧ (∀ s : ℂ, 1 < s.re → Ψ' s = LSeries ψ s) ∧
      RapidDecayInStrips (fun s => (M : ℂ) ^ s * Gamma s ^ 2 * Ψ' s) (Ici 1) ∧
      Ψ' 1 = 0 ∧ deriv Ψ' 1 ≠ 0) :
    ((∀ n : ℕ, n ≠ 0 → ‖ψ n * (n : ℂ) ^ (-(1 / 2 : ℂ))‖ ≤ zetaTwoSqCoeffs n) ∧
      (∀ s : ℂ, 1 < s.re → LSeriesSummable ψ s) ∧
      ∃ (V : Set ℂ) (Ψ' Ψ₁ : ℂ → ℂ), IsOpen V ∧ {s : ℂ | 1 ≤ s.re} ⊆ V ∧
        DifferentiableOn ℂ Ψ' V ∧ (∀ s : ℂ, 1 < s.re → Ψ' s = LSeries ψ s) ∧
        RapidDecayInStrips (fun s => (M : ℂ) ^ s * Gamma s ^ 2 * Ψ' s) (Ici 1) ∧
        DifferentiableOn ℂ Ψ₁ V ∧ (∀ s ∈ V, Ψ' s = (s - 1) * Ψ₁ s) ∧ Ψ₁ 1 ≠ 0 ∧
        ∀ σ : ℝ, 3 / 2 < σ → ∃ η η' : ℝ, 0 < η ∧ η ≤ 1 / 4 ∧ 0 < η' ∧
          Icc (1 - η) σ ×ℂ Icc (-η') η' ⊆ V) ∧
    ∀ d : ℕ, ImaginaryQuadraticDiscriminant.IsFundamentalImaginaryQuadraticDiscriminant
      (-(d : ℤ)) → 4 < d → ∀ (g : ℕ → ℂ) (F : ℂ → ℂ),
      (∀ n : ℕ, n ≠ 0 → ‖g n‖ ≤ √(n : ℝ) *
        ((AbsMoebiusKronecker.nu (-(d : ℤ)) ⍟ AbsMoebiusKronecker.nu (-(d : ℤ))) n : ℝ)) →
      Differentiable ℂ F → (∀ k < 3, iteratedDeriv k F 1 = 0) →
      (∀ s : ℂ, 3 / 2 < s.re → LSeriesSummable g s) ∧
      (∀ n : ℕ, n ≠ 0 → ‖g n * (n : ℂ) ^ (-(1 / 2 : ℂ))‖ ≤
        (reducedFormsCoeffs (reducedFormsOfDiscriminant (-(d : ℤ))) ⍟
          reducedFormsCoeffs (reducedFormsOfDiscriminant (-(d : ℤ)))) n) ∧
      (reducedFormsOfDiscriminant (-(d : ℤ))).card = gaussClassNumber (-(d : ℤ)) ∧
      ∃ F₁ : ℂ → ℂ, Differentiable ℂ F₁ ∧ ∀ s, F s = (s - 1) ^ 3 * F₁ s := by
  refine ⟨⟨fun n hn => norm_mul_cpow_neg_half_le hn (hC1ψ n hn),
    fun s hs => lSeriesSummable_of_le hC1ψ (lSeriesSummable_zetaTwoSq (by simp; linarith)), ?_⟩,
    fun d hD hd4 g F hC1g hFd hF0 => ?_⟩
  · obtain ⟨V, Ψ', hVo, hsub, hΨ', hΨ'eq, hdec, hΨ'1, hΨ'd⟩ := hC4
    have h1V : V ∈ 𝓝 (1 : ℂ) := hVo.mem_nhds (hsub (by simp))
    refine ⟨V, Ψ', dslope Ψ' 1, hVo, hsub, hΨ', hΨ'eq, hdec,
      (Complex.differentiableOn_dslope h1V).2 hΨ', fun s _ => ?_, by rwa [dslope_same],
      fun σ hσ => exists_rectangle_subset hVo hsub (by linarith)⟩
    have := sub_smul_dslope Ψ' 1 s
    rw [hΨ'1, sub_zero, smul_eq_mul] at this
    exact this.symm
  · set R := reducedFormsOfDiscriminant (-(d : ℤ))
    -- `b ⋆ b = ν ⋆ ν` away from `0`, by (1.3.2)
    have hconv : ∀ n : ℕ, n ≠ 0 → (reducedFormsCoeffs R ⍟ reducedFormsCoeffs R) n =
        ((AbsMoebiusKronecker.nu (-(d : ℤ)) ⍟ AbsMoebiusKronecker.nu (-(d : ℤ))) n : ℝ) := by
      intro n hn
      simp only [LSeries.convolution_def, Int.cast_sum, Int.cast_mul]
      refine Finset.sum_congr rfl fun x hx => ?_
      obtain ⟨hx1, -⟩ := Nat.mem_divisorsAntidiagonal.1 hx
      have h1 : 0 < x.1 := Nat.pos_of_ne_zero fun h => hn (by rw [← hx1, h, zero_mul])
      have h2 : 0 < x.2 := Nat.pos_of_ne_zero fun h => hn (by rw [← hx1, h, mul_zero])
      rw [reducedFormsCoeffs_eq_nu hD.2 (by omega) h1, reducedFormsCoeffs_eq_nu hD.2 (by omega) h2]
    have hC1b : ∀ n : ℕ, n ≠ 0 →
        ‖g n‖ ≤ √(n : ℝ) * (reducedFormsCoeffs R ⍟ reducedFormsCoeffs R) n :=
      fun n hn => by rw [hconv n hn]; exact hC1g n hn
    have hR : ∀ q ∈ R, 0 < q.1 ∧ q.2.1 ^ 2 - 4 * q.1 * q.2.2 < 0 := fun q hq => by
      obtain ⟨hr, hdisc⟩ := GaussClassNumberTotient.mem_reducedForms.1 hq
      refine ⟨hr.1, ?_⟩
      rw [discrim] at hdisc
      omega
    refine ⟨fun s hs => lSeriesSummable_of_le hC1b
      (LSeries_oesterleDominatingSeries_eq R hR 0 (by simp; linarith)).2.1,
      fun n hn => norm_mul_cpow_neg_half_le hn (hC1b n hn),
      card_reducedFormsOfDiscriminant_of_isFundamental hD, exists_cube_mul hFd hF0⟩

end OesterleFundamentalIdentity
end MetaMathlibExt
