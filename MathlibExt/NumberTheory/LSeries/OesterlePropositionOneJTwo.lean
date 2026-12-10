/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.LSeries.OesterleResidueBoundEight
public import MathlibExt.NumberTheory.LSeries.OesterleDominatingSeriesBound
public import MathlibExt.NumberTheory.LSeries.SquaresMeasureComparison
public import MathlibExt.NumberTheory.ImaginaryQuadraticDiscriminant
public import MathlibExt.NumberTheory.QuadraticForms.GaussClassNumberTotient
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Oesterlé's Proposition 1 b): the bound for `J₂`

For `d, M > 0`, `σ > 1` and a finite set `R` of integer triples `q` with `a(q) = q.1 > 0`,
`J₂ = π h ∫_σ 2^s d^{(s-1)/2} γ(s + 1/2) (s/(s - 1)) (Σ_q a(q)^{-s}) ζ(2s) (s - 1/2)^{-3} ds/(2πi)`,
with `h = |R|` and `γ(s) = M^s Γ(s)²`, is at most `(2π⁴/3) M^{3/2} h Σ_q a(q)^{-1}`.

## Proof

For each `q`, `2^s d^{(s-1)/2} M^{s+1/2} a^{-s} = d^{-1/2} M^{1/2} x^{-s}` with `x = a/(2√d M)`, and
`Γ(s + 1/2)² ζ(2s)` is the product of the transforms of the Γ measure (twice) and of the squares.
By `MetaMathlibExt.mellinInv_prod_transform_mul` with the kernel `G(s) = (s/(s - 1))(s - 1/2)^{-3}`,
the `q`-term is `d^{-1/2} M^{1/2} ∫ H(x t₁ t₂ t₃)`, where `H(z) ≤ 8/z` by (3.4.8)
(`MetaMathlibExt.mellinInv_div_sub_one_mul_inv_sub_half_pow_three`). Integrating `8/(x t₁ t₂ t₃)`
gives `(8/x) Γ(3/2)² ζ(2) = (8/x) (π/4)(π²/6)`.
-/

@[expose] public section

namespace MetaMathlibExt

open Complex MeasureTheory Set OesterleDominatingSeriesBound
open scoped ComplexOrder

namespace OesterlePropositionOneJTwo

-- `x^z = exp(log x · z)` for `x > 0`.
private theorem cpow_pos {x : ℝ} (hx : 0 < x) (z : ℂ) :
    (x : ℂ) ^ z = exp ((Real.log x : ℂ) * z) := by
  rw [cpow_def_of_ne_zero (ofReal_ne_zero.2 hx.ne'), ofReal_log hx.le]

-- `2^s d^{(s-1)/2} M^{s+1/2} a^{-s} = d^{-1/2} M^{1/2} (a/(2√d M))^{-s}`.
private theorem kernel_split {d M a : ℝ} (hd : 0 < d) (hM : 0 < M) (ha : 0 < a) (s : ℂ) :
    (2 : ℂ) ^ s * (d : ℂ) ^ ((s - 1) / 2) * (M : ℂ) ^ (s + 1 / 2) * (a : ℂ) ^ (-s) =
      ((d ^ (-(1 / 2 : ℝ)) * M ^ (1 / 2 : ℝ) : ℝ) : ℂ) * ((a / (2 * √d * M) : ℝ) : ℂ) ^ (-s) := by
  have hx : 0 < a / (2 * √d * M) := by positivity
  have hc : 0 < d ^ (-(1 / 2 : ℝ)) * M ^ (1 / 2 : ℝ) := by positivity
  rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, cpow_pos two_pos, cpow_pos hd, cpow_pos hM,
    cpow_pos ha, cpow_pos hx, ← exp_add, ← exp_add, ← exp_add,
    show ((d ^ (-(1 / 2 : ℝ)) * M ^ (1 / 2 : ℝ) : ℝ) : ℂ) =
      exp ((Real.log (d ^ (-(1 / 2 : ℝ)) * M ^ (1 / 2 : ℝ)) : ℂ)) by
    rw [← ofReal_exp, Real.exp_log hc], ← exp_add]
  congr 1
  rw [Real.log_mul (by positivity) (by positivity), Real.log_rpow hd, Real.log_rpow hM,
    Real.log_div ha.ne' (by positivity), Real.log_mul (by positivity) hM.ne',
    Real.log_mul two_ne_zero (Real.sqrt_pos.2 hd).ne', Real.log_sqrt hd.le]
  push_cast
  ring

-- The Γ measure twice and the measure of the squares.
private noncomputable def nus : Fin 3 → Measure ℝ :=
  ![gammaMeasure, gammaMeasure,
    (Measure.sum fun n : ℕ => Measure.dirac ((n : ℝ) + 1)).map fun u : ℝ => u ^ 2]

private theorem integrableOn_nus {τ : ℝ} (hτ : 1 / 2 < τ) (j : Fin 3) :
    IntegrableOn (fun t : ℝ => t ^ (-τ)) (Ioi 0) (nus j) := by
  fin_cases j
  · exact integrableOn_gammaMeasure (by linarith)
  · exact integrableOn_gammaMeasure (by linarith)
  · exact (squares_measure_comparison.2.2.2.1 τ hτ).1

private theorem prod_transform_nus {s : ℂ} (hs : 1 / 2 < s.re) :
    ∏ j, ∫ t in Ioi 0, (t : ℂ) ^ (-s) ∂nus j = Gamma (s + 1 / 2) ^ 2 * riemannZeta (2 * s) := by
  rw [Fin.prod_univ_three]
  simp only [nus, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  rw [transform_gammaMeasure (by linarith), (squares_measure_comparison.2.2.2.2 s hs).1]
  ring

-- `∫_{(0, ∞)} t^{-1}` against a measure, as the complex transform at `s = 1`.
private theorem ofReal_integral_inv {μ : Measure ℝ} :
    ((∫ t in Ioi 0, t ^ (-(1 : ℝ)) ∂μ : ℝ) : ℂ) = ∫ t in Ioi 0, (t : ℂ) ^ (-(1 : ℂ)) ∂μ := by
  rw [← integral_complex_ofReal]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  rw [ofReal_cpow (le_of_lt ht)]
  push_cast; rfl

private theorem integral_inv_gamma :
    ∫ t in Ioi 0, t ^ (-(1 : ℝ)) ∂gammaMeasure = Real.Gamma (3 / 2) := by
  apply ofReal_injective
  rw [ofReal_integral_inv, transform_gammaMeasure (by norm_num),
    show (1 : ℂ) + 1 / 2 = ((3 / 2 : ℝ) : ℂ) by push_cast; ring, Gamma_ofReal]

private theorem integral_inv_squares :
    ∫ t in Ioi 0, t ^ (-(1 : ℝ))
      ∂((Measure.sum fun n : ℕ => Measure.dirac ((n : ℝ) + 1)).map fun u : ℝ => u ^ 2) =
      Real.pi ^ 2 / 6 := by
  apply ofReal_injective
  rw [ofReal_integral_inv, (squares_measure_comparison.2.2.2.2 1 (by norm_num)).1, mul_one,
    riemannZeta_two]
  push_cast; ring

-- (3.4.8) as a bound on the kernel: `H(z) = mellinInv σ G z` is real and at most `8/z`.
private theorem H_le {σ : ℝ} (hσ : 1 < σ) {z : ℝ} (hz : 0 < z) :
    mellinInv σ (fun s => s / (s - 1) * ((s - 1 / 2) ^ 3)⁻¹) z =
        ((mellinInv σ (fun s => s / (s - 1) * ((s - 1 / 2) ^ 3)⁻¹) z).re : ℂ) ∧
      (mellinInv σ (fun s => s / (s - 1) * ((s - 1 / 2) ^ 3)⁻¹) z).re ≤ 8 / z := by
  obtain ⟨h1, h2⟩ := mellinInv_div_sub_one_mul_inv_sub_half_pow_three hσ (inv_pos.2 hz)
  rw [inv_inv] at h1 h2
  refine ⟨by rw [h1, ofReal_re], ?_⟩
  rw [h1, ofReal_re]
  have := Complex.real_le_real.1 (h1 ▸ h2)
  simpa [div_eq_mul_inv] using this

-- The `q`-term of `J₂`: for `a > 0` its kernel integral is at most `(2π³/3) M^{3/2}/a`.
private theorem term_le {d M : ℝ} (hd : 0 < d) (hM : 0 < M) {σ : ℝ} (hσ : 1 < σ) {a : ℝ}
    (ha : 0 < a) :
    Integrable (fun y : ℝ => (2 : ℂ) ^ ((σ : ℂ) + y * I) * (d : ℂ) ^ (((σ : ℂ) + y * I - 1) / 2) *
        ((M : ℂ) ^ ((σ : ℂ) + y * I + 1 / 2) * Gamma ((σ : ℂ) + y * I + 1 / 2) ^ 2) *
        (((σ : ℂ) + y * I) / ((σ : ℂ) + y * I - 1)) *
        ((a : ℂ) ^ (-((σ : ℂ) + y * I)) * riemannZeta (2 * ((σ : ℂ) + y * I))) *
        (((σ : ℂ) + y * I - 1 / 2) ^ 3)⁻¹) ∧
      (1 / (2 * Real.pi)) • ∫ y : ℝ, (2 : ℂ) ^ ((σ : ℂ) + y * I) *
        (d : ℂ) ^ (((σ : ℂ) + y * I - 1) / 2) *
        ((M : ℂ) ^ ((σ : ℂ) + y * I + 1 / 2) * Gamma ((σ : ℂ) + y * I + 1 / 2) ^ 2) *
        (((σ : ℂ) + y * I) / ((σ : ℂ) + y * I - 1)) *
        ((a : ℂ) ^ (-((σ : ℂ) + y * I)) * riemannZeta (2 * ((σ : ℂ) + y * I))) *
        (((σ : ℂ) + y * I - 1 / 2) ^ 3)⁻¹ ≤
        ((2 * Real.pi ^ 3 / 3 * M ^ (3 / 2 : ℝ) / a : ℝ) : ℂ) := by
  set x : ℝ := a / (2 * √d * M) with hxdef
  have hx : 0 < x := by positivity
  set c : ℝ := d ^ (-(1 / 2 : ℝ)) * M ^ (1 / 2 : ℝ) with hcdef
  have hc : 0 < c := by positivity
  set G : ℂ → ℂ := fun s => s / (s - 1) * ((s - 1 / 2) ^ 3)⁻¹ with hGdef
  obtain ⟨hint1, hint2, hform⟩ := mellinInv_prod_transform_mul G
    (OesterleResidueBoundEight.integrable_div_sub_one_mul_inv_sub_half_pow_three hσ) nus
    (integrableOn_nus (by linarith)) hx
  -- The integrand is `c x^{-s} (∏ ν̂_j) G`.
  have hpt : ∀ y : ℝ, (2 : ℂ) ^ ((σ : ℂ) + y * I) * (d : ℂ) ^ (((σ : ℂ) + y * I - 1) / 2) *
      ((M : ℂ) ^ ((σ : ℂ) + y * I + 1 / 2) * Gamma ((σ : ℂ) + y * I + 1 / 2) ^ 2) *
      (((σ : ℂ) + y * I) / ((σ : ℂ) + y * I - 1)) *
      ((a : ℂ) ^ (-((σ : ℂ) + y * I)) * riemannZeta (2 * ((σ : ℂ) + y * I))) *
      (((σ : ℂ) + y * I - 1 / 2) ^ 3)⁻¹ = (c : ℂ) * ((x : ℂ) ^ (-((σ : ℂ) + y * I)) •
        ((∏ j, ∫ t in Ioi 0, (t : ℂ) ^ (-((σ : ℂ) + y * I)) ∂nus j) * G ((σ : ℂ) + y * I))) := by
    intro y
    have hk := kernel_split hd hM ha ((σ : ℂ) + y * I)
    rw [prod_transform_nus (by simp; linarith), smul_eq_mul, hGdef]
    simp only
    rw [hcdef, hxdef]
    linear_combination (Gamma ((σ : ℂ) + y * I + 1 / 2) ^ 2 * riemannZeta (2 * ((σ : ℂ) + y * I)) *
      (((σ : ℂ) + y * I) / ((σ : ℂ) + y * I - 1)) * (((σ : ℂ) + y * I - 1 / 2) ^ 3)⁻¹) * hk
  refine ⟨(hint1.const_mul (c : ℂ)).congr (Filter.Eventually.of_forall fun y => (hpt y).symm),
    ?_⟩
  have hkey : (1 / (2 * Real.pi)) • ∫ y : ℝ, (2 : ℂ) ^ ((σ : ℂ) + y * I) *
      (d : ℂ) ^ (((σ : ℂ) + y * I - 1) / 2) *
      ((M : ℂ) ^ ((σ : ℂ) + y * I + 1 / 2) * Gamma ((σ : ℂ) + y * I + 1 / 2) ^ 2) *
      (((σ : ℂ) + y * I) / ((σ : ℂ) + y * I - 1)) *
      ((a : ℂ) ^ (-((σ : ℂ) + y * I)) * riemannZeta (2 * ((σ : ℂ) + y * I))) *
      (((σ : ℂ) + y * I - 1 / 2) ^ 3)⁻¹ =
      (c : ℂ) * mellinInv σ (fun s => (∏ j, ∫ t in Ioi 0, (t : ℂ) ^ (-s) ∂nus j) * G s) x := by
    rw [integral_congr_ae (Filter.Eventually.of_forall hpt), integral_const_mul, mellinInv,
      mul_smul_comm]
  rw [hkey, hform]
  -- Positivity of the coordinates, the bound on `H`, and the integrals.
  set P : Measure (Fin 3 → ℝ) := Measure.pi fun j => (nus j).restrict (Ioi 0) with hP
  have : ∀ j, SigmaFinite ((nus j).restrict (Ioi 0)) := fun j =>
    sigmaFinite_restrict_Ioi_of_integrableOn_rpow
      (integrableOn_nus (by norm_num : (1 : ℝ) / 2 < 1) j)
  have hposP : ∀ᵐ t ∂P, ∀ j, 0 < t j := by
    rw [ae_all_iff]
    exact fun j => Measure.tendsto_eval_ae_ae.eventually (ae_restrict_mem measurableSet_Ioi)
  have hpos : ∀ t : Fin 3 → ℝ, (∀ j, 0 < t j) → 0 < x * ∏ j, t j :=
    fun t ht => mul_pos hx (Finset.prod_pos fun j _ => ht j)
  have hinv : Integrable (fun t : Fin 3 → ℝ => ∏ j, t j ^ (-(1 : ℝ))) P :=
    Integrable.fintype_prod (f := fun _ t => t ^ (-(1 : ℝ))) fun j =>
      integrableOn_nus (by norm_num) j
  have hre_int : Integrable (fun t => (mellinInv σ G (x * ∏ j, t j)).re) P := hint2.re
  have hreal : ∫ t, mellinInv σ G (x * ∏ j, t j) ∂P =
      ((∫ t, (mellinInv σ G (x * ∏ j, t j)).re ∂P : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    exact integral_congr_ae (hposP.mono fun t ht => (H_le hσ (hpos t ht)).1)
  have hle : ∫ t, (mellinInv σ G (x * ∏ j, t j)).re ∂P ≤
      ∫ t, 8 / x * ∏ j, t j ^ (-(1 : ℝ)) ∂P := by
    refine integral_mono_ae hre_int (hinv.const_mul _) (hposP.mono fun t ht => ?_)
    refine (H_le hσ (hpos t ht)).2.trans (le_of_eq ?_)
    simp only [Real.rpow_neg_one, Finset.prod_inv_distrib]
    field_simp
  have hval : ∫ t, 8 / x * ∏ j, t j ^ (-(1 : ℝ)) ∂P =
      8 / x * (Real.Gamma (3 / 2) * Real.Gamma (3 / 2) * (Real.pi ^ 2 / 6)) := by
    rw [integral_const_mul, integral_fintype_prod_eq_prod (E := fun _ => ℝ)
      (f := fun _ t => t ^ (-(1 : ℝ))), Fin.prod_univ_three]
    simp only [nus, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    rw [integral_inv_gamma, integral_inv_squares]
  rw [hreal]
  calc (c : ℂ) * ((∫ t, (mellinInv σ G (x * ∏ j, t j)).re ∂P : ℝ) : ℂ)
      ≤ (c : ℂ) * ((8 / x * (Real.Gamma (3 / 2) * Real.Gamma (3 / 2) * (Real.pi ^ 2 / 6)) :
          ℝ) : ℂ) := by
        refine mul_le_mul_of_nonneg_left (Complex.real_le_real.2 (hle.trans hval.le)) ?_
        exact_mod_cast hc.le
    _ = ((2 * Real.pi ^ 3 / 3 * M ^ (3 / 2 : ℝ) / a : ℝ) : ℂ) := by
        rw [← ofReal_mul]
        congr 1
        have hG : Real.Gamma (3 / 2) = √Real.pi / 2 := by
          rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
            Real.Gamma_one_half_eq]
          ring
        have hpi : √Real.pi * √Real.pi = Real.pi := Real.mul_self_sqrt Real.pi_pos.le
        have hd' : d ^ (-(1 / 2 : ℝ)) * √d = 1 := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_add hd]; norm_num
        have hM' : M ^ (1 / 2 : ℝ) * M = M ^ (3 / 2 : ℝ) := by
          rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.rpow_add hM, Real.rpow_one]
        have hA : d ^ (-(1 / 2 : ℝ)) = (√d)⁻¹ := eq_inv_of_mul_eq_one_left hd'
        have hsd : 0 < √d := Real.sqrt_pos.2 hd
        rw [hcdef, hxdef, hG, hA, ← hM']
        set s := √Real.pi with hs
        rw [← hpi]
        field_simp
        ring

end OesterlePropositionOneJTwo

open OesterlePropositionOneJTwo

/-- **Oesterlé's Proposition 1 b): the bound for `J₂`.** Let `d, M > 0`, put `γ(s) = M^s Γ(s)²`,
let `σ > 1`, and let `R` be a finite set of integer triples `q` with `a(q) = q.1 > 0` (for instance
the reduced forms of discriminant `-d`), with `h = |R|`. Then
$$J_2 = \pi h \int_{\sigma-i\infty}^{\sigma+i\infty} 2^s d^{(s-1)/2} \gamma(s + \tfrac12)
  \frac{s}{s - 1} \Bigl(\sum_{q \in R} a(q)^{-s}\Bigr) \zeta(2s) (s - \tfrac12)^{-3}
  \,\frac{ds}{2\pi i} \le c_5 h \sum_{q \in R} a(q)^{-1}, \qquad
  c_5 = 16\pi\Gamma(\tfrac32)^2\zeta(2) M^{3/2} = \frac{2\pi^4}{3} M^{3/2}.$$

Here the line integral is `(2π)⁻¹ ∫_ℝ … dt` on `s = σ + it`, `ζ` is Mathlib's `riemannZeta`, and
`≤` is the order of `ComplexOrder` (so `J₂` is real). `J₂` is Oesterlé's integral (3.4.5).

Source: recomputed; it is Oesterlé's Proposition 1 b), J. Oesterlé, *Nombres de classes des corps
quadratiques imaginaires*, Séminaire Bourbaki exposé 631, Astérisque 121–122 (1985), 309–323,
§3.4, Proposition 1 and its proof (pp. 317–318). -/
theorem oesterle_jTwo_le (R : Finset (ℤ × ℤ × ℤ)) (hR : ∀ q ∈ R, 0 < q.1) {d M : ℝ}
    (hd : 0 < d) (hM : 0 < M) {σ : ℝ} (hσ : 1 < σ) :
    Real.pi * R.card * ((1 / (2 * Real.pi)) • ∫ t : ℝ,
        (2 : ℂ) ^ ((σ : ℂ) + t * I) * (d : ℂ) ^ (((σ : ℂ) + t * I - 1) / 2) *
          ((M : ℂ) ^ ((σ : ℂ) + t * I + 1 / 2) * Gamma ((σ : ℂ) + t * I + 1 / 2) ^ 2) *
          (((σ : ℂ) + t * I) / ((σ : ℂ) + t * I - 1)) *
          (∑ q ∈ R, (q.1 : ℂ) ^ (-((σ : ℂ) + t * I))) * riemannZeta (2 * ((σ : ℂ) + t * I)) *
          (((σ : ℂ) + t * I - 1 / 2) ^ 3)⁻¹) ≤
      ((2 * Real.pi ^ 4 / 3 * M ^ (3 / 2 : ℝ) * R.card * ∑ q ∈ R, ((q.1 : ℝ))⁻¹ : ℝ) : ℂ) := by
  have ha : ∀ q ∈ R, (0 : ℝ) < q.1 := fun q hq => by exact_mod_cast hR q hq
  have hterm := fun q (hq : q ∈ R) => term_le hd hM hσ (ha q hq)
  have hsplit : ∀ t : ℝ, (2 : ℂ) ^ ((σ : ℂ) + t * I) * (d : ℂ) ^ (((σ : ℂ) + t * I - 1) / 2) *
      ((M : ℂ) ^ ((σ : ℂ) + t * I + 1 / 2) * Gamma ((σ : ℂ) + t * I + 1 / 2) ^ 2) *
      (((σ : ℂ) + t * I) / ((σ : ℂ) + t * I - 1)) *
      (∑ q ∈ R, (q.1 : ℂ) ^ (-((σ : ℂ) + t * I))) * riemannZeta (2 * ((σ : ℂ) + t * I)) *
      (((σ : ℂ) + t * I - 1 / 2) ^ 3)⁻¹ = ∑ q ∈ R, ((2 : ℂ) ^ ((σ : ℂ) + t * I) *
        (d : ℂ) ^ (((σ : ℂ) + t * I - 1) / 2) *
        ((M : ℂ) ^ ((σ : ℂ) + t * I + 1 / 2) * Gamma ((σ : ℂ) + t * I + 1 / 2) ^ 2) *
        (((σ : ℂ) + t * I) / ((σ : ℂ) + t * I - 1)) *
        ((((q.1 : ℝ)) : ℂ) ^ (-((σ : ℂ) + t * I)) * riemannZeta (2 * ((σ : ℂ) + t * I))) *
        (((σ : ℂ) + t * I - 1 / 2) ^ 3)⁻¹) := by
    intro t
    rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun q _ => ?_
    push_cast
    ring
  rw [integral_congr_ae (Filter.Eventually.of_forall hsplit),
    integral_finsetSum _ fun q hq => (hterm q hq).1, Finset.smul_sum]
  have hsum : ∑ q ∈ R, ((1 / (2 * Real.pi)) • ∫ y : ℝ, (2 : ℂ) ^ ((σ : ℂ) + y * I) *
        (d : ℂ) ^ (((σ : ℂ) + y * I - 1) / 2) *
        ((M : ℂ) ^ ((σ : ℂ) + y * I + 1 / 2) * Gamma ((σ : ℂ) + y * I + 1 / 2) ^ 2) *
        (((σ : ℂ) + y * I) / ((σ : ℂ) + y * I - 1)) *
        ((((q.1 : ℝ)) : ℂ) ^ (-((σ : ℂ) + y * I)) * riemannZeta (2 * ((σ : ℂ) + y * I))) *
        (((σ : ℂ) + y * I - 1 / 2) ^ 3)⁻¹) ≤
      ∑ q ∈ R, ((2 * Real.pi ^ 3 / 3 * M ^ (3 / 2 : ℝ) / (q.1 : ℝ) : ℝ) : ℂ) :=
    Finset.sum_le_sum fun q hq => (hterm q hq).2
  have hpc : (0 : ℂ) ≤ (Real.pi * R.card : ℂ) := by
    exact_mod_cast (by positivity : (0 : ℝ) ≤ Real.pi * R.card)
  refine (mul_le_mul_of_nonneg_left hsum hpc).trans (le_of_eq ?_)
  rw [← ofReal_sum]
  push_cast
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  ring

/-- **Oesterlé's Proposition 1 b): the bound for `J₂`.** Let `-d` be a fundamental discriminant
with `d > 4`, `Q_d^{réd}` the finite set of Gauss-reduced
forms `q = (a, b, c)` with `b² - 4ac = -d`, `h = |Q_d^{réd}|` and `a(q) = a`, let `M > 0`,
`γ(s) = M^s Γ(s)²`, and let `σ > 1`. Then
$$J_2 = \pi h \int_{\sigma-i\infty}^{\sigma+i\infty} 2^s d^{(s-1)/2} \gamma(s + \tfrac12)
  \frac{s}{s - 1} \Bigl(\sum_{q \in Q_d^{\mathrm{réd}}} a(q)^{-s}\Bigr) \zeta(2s) (s -
\tfrac12)^{-3}
  \,\frac{ds}{2\pi i} \le c_5 h \sum_{q \in Q_d^{\mathrm{réd}}} a(q)^{-1}, \qquad
  c_5 = 16\pi\Gamma(\tfrac32)^2\zeta(2) M^{3/2} = \frac{2\pi^4}{3} M^{3/2}.$$

Here the line integral is `(2π)⁻¹ ∫_ℝ … dt` on `s = σ + it`, `ζ` is Mathlib's `riemannZeta`, and
`≤` is the order of `ComplexOrder` (so `J₂` is real). This is `oesterle_jTwo_le` at
`R = Q_d^{réd}`.

Source: J. Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki
exposé 631, Astérisque 121–122 (1985), 309–323, §3.4, Proposition 1 b) and its proof (pp. 317–318).
-/
theorem oesterle_jTwo_le_of_reducedForms {d : ℤ}
    (_hD : ImaginaryQuadraticDiscriminant.IsFundamentalImaginaryQuadraticDiscriminant (-d))
    (hd : 4 < d)
    {M : ℝ} (hM : 0 < M) {σ : ℝ} (hσ : 1 < σ) :
    Real.pi * (reducedFormsOfDiscriminant (-d)).card * ((1 / (2 * Real.pi)) • ∫ t : ℝ,
        (2 : ℂ) ^ ((σ : ℂ) + t * I) * ((d : ℝ) : ℂ) ^ (((σ : ℂ) + t * I - 1) / 2) *
          ((M : ℂ) ^ ((σ : ℂ) + t * I + 1 / 2) * Gamma ((σ : ℂ) + t * I + 1 / 2) ^ 2) *
          (((σ : ℂ) + t * I) / ((σ : ℂ) + t * I - 1)) *
          (∑ q ∈ reducedFormsOfDiscriminant (-d), (q.1 : ℂ) ^ (-((σ : ℂ) + t * I))) *
              riemannZeta (2 * ((σ : ℂ) + t * I)) *
          (((σ : ℂ) + t * I - 1 / 2) ^ 3)⁻¹) ≤
      ((2 * Real.pi ^ 4 / 3 * M ^ (3 / 2 : ℝ) * (reducedFormsOfDiscriminant (-d)).card *
          ∑ q ∈ reducedFormsOfDiscriminant (-d), ((q.1 : ℝ))⁻¹ : ℝ) : ℂ) := by
  have hR : ∀ q ∈ reducedFormsOfDiscriminant (-d), 0 < q.1 ∧ |q.2.1| ≤ q.1 ∧ q.1 ≤ q.2.2 ∧
      q.2.1 ^ 2 - 4 * q.1 * q.2.2 = -d := by
    intro q hq
    obtain ⟨hr, hdisc⟩ := GaussClassNumberTotient.mem_reducedForms.1 hq
    obtain ⟨ha, -, hb, hac, -⟩ := hr
    exact ⟨ha, hb, hac, hdisc⟩
  exact oesterle_jTwo_le _ (fun q hq => (hR q hq).1)
    (by have : (4 : ℝ) < d := by exact_mod_cast hd
        linarith) hM hσ

end MetaMathlibExt
