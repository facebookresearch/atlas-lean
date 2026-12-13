/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.LSeries.OesterleResidueBoundNine
public import MathlibExt.NumberTheory.LSeries.OesterleDominatingSeriesBound
public import MathlibExt.NumberTheory.ImaginaryQuadraticDiscriminant
public import MathlibExt.NumberTheory.QuadraticForms.GaussClassNumberTotient
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup

/-!
# Oesterlé's Proposition 1 c): the bound for `J₃`

For `d, M > 0`, `σ > 1` and `h ≥ 0`,
`J₃ = (π²/4) (h²/√d) ∫_σ 2^{2s} γ(s + 1/2) (s/(s - 1))² (s - 1/2)^{-3} ds/(2πi)`, with
`γ(s) = M^s Γ(s)²`, is at most `c₆ h²/√d` with `c₆ = 4π² e M^{3/2} sup(2, log (4M))`.

## Proof

`2^{2s} M^{s+1/2} = M^{1/2} y^{-s}` with `y = 1/(4M)`, and `Γ(s + 1/2)²` is the product of the
transforms of the Γ measure (twice). By `MetaMathlibExt.mellinInv_prod_transform_mul` with the
kernel `(s/(s - 1))² (s - 1/2)^{-3}`, the integral is `M^{1/2} ∫ H(y t₁ t₂)`, where
`H(z) ≤ 4 z^{-1-ε}/ε` by (3.4.9)
(`MetaMathlibExt.mellinInv_div_sub_one_sq_mul_inv_sub_half_pow_three`).
Integrating gives `M^{1/2} (4/ε) (4M)^{1+ε} Γ(3/2 + ε)²`; with `ε = 1/sup(2, log (4M))`,
`(4M)^ε ≤ e` and `Γ(3/2 + ε) ≤ 1` (`Γ` is convex on `(0, ∞)` with `Γ(1) = Γ(2) = 1`).
-/

@[expose] public section

namespace MetaMathlibExt

open Complex MeasureTheory Set OesterleDominatingSeriesBound OesterleResidueBoundEight
open scoped ComplexOrder

namespace OesterlePropositionOneJThree

-- `x^z = exp(log x · z)` for `x > 0`.
private theorem cpow_pos {x : ℝ} (hx : 0 < x) (z : ℂ) :
    (x : ℂ) ^ z = exp ((Real.log x : ℂ) * z) := by
  rw [cpow_def_of_ne_zero (ofReal_ne_zero.2 hx.ne'), ofReal_log hx.le]

-- `2^{2s} M^{s+1/2} = M^{1/2} (1/(4M))^{-s}`.
private theorem kernel_split {M : ℝ} (hM : 0 < M) (s : ℂ) :
    (2 : ℂ) ^ (2 * s) * (M : ℂ) ^ (s + 1 / 2) =
      ((M ^ (1 / 2 : ℝ) : ℝ) : ℂ) * (((4 * M)⁻¹ : ℝ) : ℂ) ^ (-s) := by
  have hy : 0 < (4 * M)⁻¹ := by positivity
  have hc : 0 < M ^ (1 / 2 : ℝ) := by positivity
  rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, cpow_pos two_pos, cpow_pos hM, cpow_pos hy,
    ← exp_add, show ((M ^ (1 / 2 : ℝ) : ℝ) : ℂ) = exp ((Real.log (M ^ (1 / 2 : ℝ)) : ℂ)) by
      rw [← ofReal_exp, Real.exp_log hc], ← exp_add]
  congr 1
  rw [Real.log_rpow hM, Real.log_inv, Real.log_mul (by norm_num) hM.ne',
    show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul two_ne_zero two_ne_zero]
  push_cast
  ring

-- The Γ measure twice.
private noncomputable def nus : Fin 2 → Measure ℝ := fun _ => gammaMeasure

private theorem integrableOn_nus {τ : ℝ} (hτ : -1 / 2 < τ) (j : Fin 2) :
    IntegrableOn (fun t : ℝ => t ^ (-τ)) (Ioi 0) (nus j) := integrableOn_gammaMeasure hτ

private theorem prod_transform_nus {s : ℂ} (hs : -1 / 2 < s.re) :
    ∏ j, ∫ t in Ioi 0, (t : ℂ) ^ (-s) ∂nus j = Gamma (s + 1 / 2) ^ 2 := by
  rw [Fin.prod_univ_two]
  simp only [nus]
  rw [transform_gammaMeasure hs]
  ring

-- `∫_{(0, ∞)} t^{-τ} dμ_Γ = Γ(τ + 1/2)` for `τ > -1/2`.
private theorem integral_rpow_gamma {τ : ℝ} (hτ : -1 / 2 < τ) :
    ∫ t in Ioi 0, t ^ (-τ) ∂gammaMeasure = Real.Gamma (τ + 1 / 2) := by
  apply ofReal_injective
  have hc : ((∫ t in Ioi 0, t ^ (-τ) ∂gammaMeasure : ℝ) : ℂ) =
      ∫ t in Ioi 0, (t : ℂ) ^ (-(τ : ℂ)) ∂gammaMeasure := by
    rw [← integral_complex_ofReal]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    rw [ofReal_cpow (le_of_lt ht)]
    push_cast; rfl
  rw [hc, transform_gammaMeasure (by simpa using hτ),
    show (τ : ℂ) + 1 / 2 = ((τ + 1 / 2 : ℝ) : ℂ) by push_cast; ring, Gamma_ofReal]

-- The kernel `(s/(s - 1))² (s - 1/2)^{-3}` is integrable on `Re s = σ > 1`.
private theorem integrable_G {σ : ℝ} (hσ : 1 < σ) :
    Integrable fun y : ℝ => (((σ : ℂ) + y * I) / ((σ : ℂ) + y * I - 1)) ^ 2 *
      (((σ : ℂ) + y * I - 1 / 2) ^ 3)⁻¹ := by
  have h := integrable_div_sub_one_mul_inv_sub_half_pow_three hσ
  refine (h.bdd_mul (c := 1 + 1 / (σ - 1))
    (by fun_prop : Measurable fun y : ℝ =>
      ((σ : ℂ) + y * I) / ((σ : ℂ) + y * I - 1)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun y => ?_)).congr
    (Filter.Eventually.of_forall fun y => by simp only; ring)
  have hne : (σ : ℂ) + y * I - 1 ≠ 0 := fun h => by
    have := congrArg Complex.re h; simp at this; linarith
  have hre : σ - 1 ≤ ‖(σ : ℂ) + y * I - 1‖ := by
    have h := Complex.abs_re_le_norm ((σ : ℂ) + y * I - 1)
    have hr : ((σ : ℂ) + y * I - 1).re = σ - 1 := by simp
    rw [hr, abs_of_pos (by linarith)] at h
    exact h
  rw [show ((σ : ℂ) + y * I) / ((σ : ℂ) + y * I - 1) = 1 + 1 / ((σ : ℂ) + y * I - 1) by
    field_simp; ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_one, norm_div, norm_one]
  gcongr

-- (3.4.9) as a bound on the kernel: `H(z)` is real and at most `4 z^{-(1+ε)}/ε`.
private theorem H_le {σ : ℝ} (hσ : 1 < σ) {z : ℝ} (hz : 0 < z) {ε : ℝ} (hε : 0 < ε) :
    mellinInv σ (fun s => (s / (s - 1)) ^ 2 * ((s - 1 / 2) ^ 3)⁻¹) z =
        ((mellinInv σ (fun s => (s / (s - 1)) ^ 2 * ((s - 1 / 2) ^ 3)⁻¹) z).re : ℂ) ∧
      (mellinInv σ (fun s => (s / (s - 1)) ^ 2 * ((s - 1 / 2) ^ 3)⁻¹) z).re ≤
        4 * z ^ (-(1 + ε)) / ε := by
  obtain ⟨h1, h2⟩ := mellinInv_div_sub_one_sq_mul_inv_sub_half_pow_three hσ (inv_pos.2 hz)
  rw [inv_inv] at h1 h2
  refine ⟨by rw [h1, ofReal_re], ?_⟩
  rw [h1, ofReal_re]
  have := Complex.real_le_real.1 (h1 ▸ h2 ε hε)
  rwa [Real.inv_rpow hz.le, ← Real.rpow_neg hz.le] at this

-- `Γ ≤ 1` on `[1, 2]`.
private theorem Gamma_le_one {x : ℝ} (h1 : 1 ≤ x) (h2 : x ≤ 2) : Real.Gamma x ≤ 1 := by
  have h := Real.convexOn_Gamma.le_on_segment (x := 1) (y := 2) (z := x) (by norm_num)
    (by norm_num) (by rw [segment_eq_Icc (by norm_num)]; exact ⟨h1, h2⟩)
  rwa [Real.Gamma_one, Real.Gamma_two, max_self] at h

end OesterlePropositionOneJThree

open OesterlePropositionOneJThree

/-- **Oesterlé's Proposition 1 c): the bound for `J₃`.** Let `d, M > 0`, put `γ(s) = M^s Γ(s)²`,
let `σ > 1` and let `h` be a natural number (for instance the class number). Then
$$J_3 = \frac{\pi^2}{4}\frac{h^2}{\sqrt d}\int_{\sigma-i\infty}^{\sigma+i\infty} 2^{2s}
  \gamma(s + \tfrac12)\Bigl(\frac{s}{s - 1}\Bigr)^2 (s - \tfrac12)^{-3}\,\frac{ds}{2\pi i}
  \le c_6 \frac{h^2}{\sqrt d}, \qquad c_6 = 4\pi^2 e M^{3/2} \sup(2, \log(4M)).$$

Here the line integral is `(2π)⁻¹ ∫_ℝ … dt` on `s = σ + it`, and `≤` is the order of
`ComplexOrder` (so `J₃` is real). `J₃` is Oesterlé's integral (3.4.6).

Source: recomputed; it is Oesterlé's Proposition 1 c), J. Oesterlé, *Nombres de classes des corps
quadratiques imaginaires*, Séminaire Bourbaki exposé 631, Astérisque 121–122 (1985), 309–323,
§3.4, Proposition 1 c) (p. 317) and its proof (p. 318). -/
theorem oesterle_jThree_le (h : ℕ) {d M : ℝ} (hd : 0 < d) (hM : 0 < M) {σ : ℝ} (hσ : 1 < σ) :
    Real.pi ^ 2 / 4 * (h : ℂ) ^ 2 / (√d : ℝ) * ((1 / (2 * Real.pi)) • ∫ t : ℝ,
        (2 : ℂ) ^ (2 * ((σ : ℂ) + t * I)) *
          ((M : ℂ) ^ ((σ : ℂ) + t * I + 1 / 2) * Gamma ((σ : ℂ) + t * I + 1 / 2) ^ 2) *
          (((σ : ℂ) + t * I) / ((σ : ℂ) + t * I - 1)) ^ 2 *
          (((σ : ℂ) + t * I - 1 / 2) ^ 3)⁻¹) ≤
      ((4 * Real.pi ^ 2 * Real.exp 1 * M ^ (3 / 2 : ℝ) * max 2 (Real.log (4 * M)) * h ^ 2 / √d :
        ℝ) : ℂ) := by
  set y : ℝ := (4 * M)⁻¹ with hydef
  have hy : 0 < y := by positivity
  set c : ℝ := M ^ (1 / 2 : ℝ) with hcdef
  have hc : 0 < c := by positivity
  set S : ℝ := max 2 (Real.log (4 * M)) with hSdef
  have hS : 2 ≤ S := le_max_left _ _
  set ε : ℝ := 1 / S with hεdef
  have hε : 0 < ε := by positivity
  have hε2 : ε ≤ 1 / 2 := by rw [hεdef]; gcongr
  set G : ℂ → ℂ := fun s => (s / (s - 1)) ^ 2 * ((s - 1 / 2) ^ 3)⁻¹ with hGdef
  have hσ' : -1 / 2 < σ := by linarith
  obtain ⟨-, hint2, hform⟩ := mellinInv_prod_transform_mul G (integrable_G hσ) nus
    (integrableOn_nus hσ') hy
  have hpt : ∀ t : ℝ, (2 : ℂ) ^ (2 * ((σ : ℂ) + t * I)) *
      ((M : ℂ) ^ ((σ : ℂ) + t * I + 1 / 2) * Gamma ((σ : ℂ) + t * I + 1 / 2) ^ 2) *
      (((σ : ℂ) + t * I) / ((σ : ℂ) + t * I - 1)) ^ 2 * (((σ : ℂ) + t * I - 1 / 2) ^ 3)⁻¹ =
      (c : ℂ) * ((y : ℂ) ^ (-((σ : ℂ) + t * I)) •
        ((∏ j, ∫ u in Ioi 0, (u : ℂ) ^ (-((σ : ℂ) + t * I)) ∂nus j) * G ((σ : ℂ) + t * I))) := by
    intro t
    have hk := kernel_split hM ((σ : ℂ) + t * I)
    rw [prod_transform_nus (by simp; linarith), smul_eq_mul, hGdef]
    simp only
    rw [hcdef, hydef]
    linear_combination (Gamma ((σ : ℂ) + t * I + 1 / 2) ^ 2 *
      (((σ : ℂ) + t * I) / ((σ : ℂ) + t * I - 1)) ^ 2 * (((σ : ℂ) + t * I - 1 / 2) ^ 3)⁻¹) * hk
  have hkey : (1 / (2 * Real.pi)) • ∫ t : ℝ, (2 : ℂ) ^ (2 * ((σ : ℂ) + t * I)) *
      ((M : ℂ) ^ ((σ : ℂ) + t * I + 1 / 2) * Gamma ((σ : ℂ) + t * I + 1 / 2) ^ 2) *
      (((σ : ℂ) + t * I) / ((σ : ℂ) + t * I - 1)) ^ 2 * (((σ : ℂ) + t * I - 1 / 2) ^ 3)⁻¹ =
      (c : ℂ) * mellinInv σ (fun s => (∏ j, ∫ u in Ioi 0, (u : ℂ) ^ (-s) ∂nus j) * G s) y := by
    rw [integral_congr_ae (Filter.Eventually.of_forall hpt), integral_const_mul, mellinInv,
      mul_smul_comm]
  rw [hkey, hform]
  set P : Measure (Fin 2 → ℝ) := Measure.pi fun j => (nus j).restrict (Ioi 0) with hP
  have : ∀ j, SigmaFinite ((nus j).restrict (Ioi 0)) := fun j =>
    sigmaFinite_restrict_Ioi_of_integrableOn_rpow (integrableOn_nus (τ := 1) (by norm_num) j)
  have hposP : ∀ᵐ t ∂P, ∀ j, 0 < t j := by
    rw [ae_all_iff]
    exact fun j => Measure.tendsto_eval_ae_ae.eventually (ae_restrict_mem measurableSet_Ioi)
  have hpos : ∀ t : Fin 2 → ℝ, (∀ j, 0 < t j) → 0 < y * ∏ j, t j :=
    fun t ht => mul_pos hy (Finset.prod_pos fun j _ => ht j)
  have hinv : Integrable (fun t : Fin 2 → ℝ => ∏ j, t j ^ (-(1 + ε))) P :=
    Integrable.fintype_prod (f := fun _ t => t ^ (-(1 + ε))) fun j =>
      integrableOn_nus (by linarith) j
  have hreal : ∫ t, mellinInv σ G (y * ∏ j, t j) ∂P =
      ((∫ t, (mellinInv σ G (y * ∏ j, t j)).re ∂P : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    exact integral_congr_ae (hposP.mono fun t ht => (H_le hσ (hpos t ht) hε).1)
  have hle : ∫ t, (mellinInv σ G (y * ∏ j, t j)).re ∂P ≤
      ∫ t, 4 / ε * y ^ (-(1 + ε)) * ∏ j, t j ^ (-(1 + ε)) ∂P := by
    refine integral_mono_ae hint2.re (hinv.const_mul _) (hposP.mono fun t ht => ?_)
    refine (H_le hσ (hpos t ht) hε).2.trans (le_of_eq ?_)
    simp only [Fin.prod_univ_two]
    rw [Real.mul_rpow hy.le (mul_pos (ht 0) (ht 1)).le, Real.mul_rpow (ht 0).le (ht 1).le]
    ring
  have hval : ∫ t, 4 / ε * y ^ (-(1 + ε)) * ∏ j, t j ^ (-(1 + ε)) ∂P =
      4 / ε * y ^ (-(1 + ε)) * Real.Gamma (3 / 2 + ε) ^ 2 := by
    rw [integral_const_mul, integral_fintype_prod_eq_prod (E := fun _ => ℝ)
      (f := fun _ t => t ^ (-(1 + ε))), Fin.prod_univ_two]
    simp only [nus]
    rw [integral_rpow_gamma (by linarith), show 1 + ε + 1 / 2 = 3 / 2 + ε by ring]
    ring
  rw [hreal]
  have hmain : (c : ℂ) * ((∫ t, (mellinInv σ G (y * ∏ j, t j)).re ∂P : ℝ) : ℂ) ≤
      ((c * (4 / ε * y ^ (-(1 + ε)) * Real.Gamma (3 / 2 + ε) ^ 2) : ℝ) : ℂ) := by
    rw [ofReal_mul]
    refine mul_le_mul_of_nonneg_left (Complex.real_le_real.2 (hle.trans hval.le)) ?_
    exact_mod_cast hc.le
  have hpc : (0 : ℂ) ≤ Real.pi ^ 2 / 4 * (h : ℂ) ^ 2 / (√d : ℝ) := by
    exact_mod_cast (by positivity : (0 : ℝ) ≤ Real.pi ^ 2 / 4 * (h : ℝ) ^ 2 / √d)
  refine (mul_le_mul_of_nonneg_left hmain hpc).trans ?_
  rw [show (Real.pi : ℂ) ^ 2 / 4 * (h : ℂ) ^ 2 / ((√d : ℝ) : ℂ) =
      ((Real.pi ^ 2 / 4 * (h : ℝ) ^ 2 / √d : ℝ) : ℂ) by push_cast; ring, ← ofReal_mul,
    Complex.real_le_real]
  -- The real inequality.
  have hyp : y ^ (-(1 + ε)) = 4 * M * (4 * M) ^ ε := by
    rw [hydef, Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity), neg_neg,
      Real.rpow_add (by positivity), Real.rpow_one]
  have hexp : (4 * M) ^ ε ≤ Real.exp 1 := by
    rw [Real.rpow_def_of_pos (by positivity)]
    refine Real.exp_le_exp.2 ?_
    rw [hεdef, mul_one_div, div_le_one (by linarith)]
    exact le_max_right _ _
  have hG1 : Real.Gamma (3 / 2 + ε) ≤ 1 := Gamma_le_one (by linarith) (by linarith)
  have hG0 : 0 < Real.Gamma (3 / 2 + ε) := Real.Gamma_pos_of_pos (by linarith)
  have hGG : (4 * M) ^ ε * Real.Gamma (3 / 2 + ε) ^ 2 ≤ Real.exp 1 := by
    calc (4 * M) ^ ε * Real.Gamma (3 / 2 + ε) ^ 2 ≤ Real.exp 1 * 1 := by
          refine mul_le_mul hexp ?_ (by positivity) (Real.exp_pos 1).le
          nlinarith
      _ = Real.exp 1 := mul_one _
  have hM' : M ^ (1 / 2 : ℝ) * M = M ^ (3 / 2 : ℝ) := by
    rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.rpow_add hM, Real.rpow_one]
  have hK : 0 ≤ 4 * Real.pi ^ 2 * M ^ (3 / 2 : ℝ) * S * (h : ℝ) ^ 2 / √d := by positivity
  calc Real.pi ^ 2 / 4 * (h : ℝ) ^ 2 / √d *
        (c * (4 / ε * y ^ (-(1 + ε)) * Real.Gamma (3 / 2 + ε) ^ 2))
      = 4 * Real.pi ^ 2 * M ^ (3 / 2 : ℝ) * S * (h : ℝ) ^ 2 / √d *
          ((4 * M) ^ ε * Real.Gamma (3 / 2 + ε) ^ 2) := by
        rw [hyp, hcdef, hεdef, ← hM']
        field_simp
    _ ≤ 4 * Real.pi ^ 2 * M ^ (3 / 2 : ℝ) * S * (h : ℝ) ^ 2 / √d * Real.exp 1 :=
        mul_le_mul_of_nonneg_left hGG hK
    _ = 4 * Real.pi ^ 2 * Real.exp 1 * M ^ (3 / 2 : ℝ) * max 2 (Real.log (4 * M)) * h ^ 2 /
          √d := by
        rw [hSdef]; ring

/-- **Oesterlé's Proposition 1 c): the bound for `J₃`.** Let `-d` be a fundamental discriminant
with `d > 4`, `Q_d^{réd}` the finite set of Gauss-reduced
forms `q = (a, b, c)` with `b² - 4ac = -d`, `h = |Q_d^{réd}|` and `a(q) = a`, let `M > 0`,
`γ(s) = M^s Γ(s)²`, and let `σ > 1`. Then
$$J_3 = \frac{\pi^2}{4}\frac{h^2}{\sqrt d}\int_{\sigma-i\infty}^{\sigma+i\infty} 2^{2s}
  \gamma(s + \tfrac12)\Bigl(\frac{s}{s - 1}\Bigr)^2 (s - \tfrac12)^{-3}\,\frac{ds}{2\pi i}
  \le c_6 \frac{h^2}{\sqrt d}, \qquad c_6 = 4\pi^2 e M^{3/2} \sup(2, \log(4M)).$$

Here the line integral is `(2π)⁻¹ ∫_ℝ … dt` on `s = σ + it`, and `≤` is the order of
`ComplexOrder` (so `J₃` is real). This is `oesterle_jThree_le` at `h = |Q_d^{réd}|`.

Source: J. Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki
exposé 631, Astérisque 121–122 (1985), 309–323, §3.4, Proposition 1 c) (p. 317) and its proof (p.
318). -/
theorem oesterle_jThree_le_of_reducedForms {d : ℤ}
    (_hD : ImaginaryQuadraticDiscriminant.IsFundamentalImaginaryQuadraticDiscriminant (-d))
    (hd : 4 < d)
    {M : ℝ} (hM : 0 < M) {σ : ℝ} (hσ : 1 < σ) :
    Real.pi ^ 2 / 4 * ((reducedFormsOfDiscriminant (-d)).card : ℂ) ^ 2 / (√(d : ℝ) : ℝ) * ((1 /
        (2 * Real.pi)) • ∫ t : ℝ,
        (2 : ℂ) ^ (2 * ((σ : ℂ) + t * I)) *
          ((M : ℂ) ^ ((σ : ℂ) + t * I + 1 / 2) * Gamma ((σ : ℂ) + t * I + 1 / 2) ^ 2) *
          (((σ : ℂ) + t * I) / ((σ : ℂ) + t * I - 1)) ^ 2 *
          (((σ : ℂ) + t * I - 1 / 2) ^ 3)⁻¹) ≤
      ((4 * Real.pi ^ 2 * Real.exp 1 * M ^ (3 / 2 : ℝ) * max 2 (Real.log (4 * M)) *
          ((reducedFormsOfDiscriminant (-d)).card : ℝ) ^ 2 / √(d : ℝ) :
        ℝ) : ℂ) :=
  oesterle_jThree_le _ (by have : (4 : ℝ) < d := by exact_mod_cast hd
                           linarith) hM hσ

end MetaMathlibExt
