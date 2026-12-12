/-
Copyright (c) 2025 Auguste Poiroux. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Auguste Poiroux, Chris Birkbeck
-/
/-
Attribution and modification notice (Apache License 2.0, Section 4): this file is adapted
from
`SpherePacking/MagicFunction/g/CohnElkies/AnotherIntegral/A/IntegralLemmas.lean`
in thefundamentaltheor3m/Sphere-Packing-Lean
(https://github.com/thefundamentaltheor3m/Sphere-Packing-Lean) at commit
5df95c5124ba691f0d377dbe8a54d6972276b0ef.
Changes made: ported to Lean 4.36 and Mathlib fc4f59e5; moved the namespaces `MagicFunction` and
`SpherePacking` into `MathlibExt.Geometry.SpherePacking`; adapted to dimension 24 (the kernel `φ` of
Cohn, Kumar, Miller, Radchenko and Viazovska and the range `u > 4`); split the source file into
several files; adapted the proofs to the current Mathlib API.
-/

module

public import MathlibExt.Geometry.SpherePacking.MagicFunction.Dim24.g.LaplaceA

/-!
# The Laplace representation of `a₂₄'`

We prove [CKMRV, (2.7)]: for `u > 4`,
`a₂₄'(u) = 4i sin²(πu/2) ∫₀^∞ t¹⁰ φ(i/t) e^{-πut} dt`.
The three vertical pieces `I₂₄₁'`, `I₂₄₃'`, `I₂₄₅'` are the imaginary-axis integral of `Φ₅'` over
`(0, 1]` with the phases `e^{-πiu}`, `e^{πiu}`, `-2`. The horizontal pieces `I₂₄₂'`, `I₂₄₄'` are
pushed up to `i∞` by Cauchy's theorem on half-infinite rectangles (the top edge vanishes for
`u > 4`), and the second difference identity turns `I₂₄₆'` into the same rays, so that the six
pieces add up to `(e^{πiu} + e^{-πiu} - 2) i ∫₀^∞ Φ₅'(it) dt`.

## Main statements

* `a₂₄Radial_eq_laplace`: [CKMRV, (2.7)].

## References

* [CKMRV] H. Cohn, A. Kumar, S. D. Miller, D. Radchenko, M. Viazovska, *The sphere packing
  problem in dimension 24*, Ann. of Math. 185 (2017), arXiv:1603.06518, Section 2.
-/

namespace MathlibExt.Geometry.SpherePacking.Dim24

open scoped UpperHalfPlane Topology Interval
open Complex Real MeasureTheory Filter Set
  MathlibExt.Geometry.SpherePacking.MagicFunction.Parametrisations
  a.ComplexIntegrands a.RealIntegrands

noncomputable section

/-- The top edge of a half-infinite rectangle of width at most `1` over the strip vanishes in
the limit, given the envelope `K t² e^{-π(u-4)t}` with `u > 4`. -/
private lemma tendsto_intervalIntegral_top₂₄ {u : ℝ} (hu : 4 < u) {F : ℂ → ℂ} {x₁ x₂ K : ℝ}
    (hlen : |x₂ - x₁| ≤ 1) (hK : 0 ≤ K)
    (hF : ∀ x t : ℝ, x ∈ Ι x₁ x₂ → 1 ≤ t →
      ‖F ((x : ℂ) + (t : ℂ) * I)‖ ≤ K * (t ^ 2 * Real.exp (-(π * (u - 4)) * t))) :
    Tendsto (fun m : ℝ => ∫ x in x₁..x₂, F ((x : ℂ) + (m : ℂ) * I)) atTop (𝓝 0) := by
  have ha : 0 < π * (u - 4) := mul_pos Real.pi_pos (by linarith)
  have hlim : Tendsto (fun m : ℝ => K * (m ^ 2 * Real.exp (-(π * (u - 4)) * m))) atTop (𝓝 0) := by
    simpa [mul_zero] using tendsto_const_nhds.mul
      (by simpa using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (s := (2 : ℝ)) _ ha :
        Tendsto (fun t : ℝ => t ^ (2 : ℕ) * Real.exp (-(π * (u - 4)) * t)) atTop (𝓝 0))
  refine squeeze_zero_norm' (Filter.eventually_atTop.2 ⟨1, fun m hm => ?_⟩) hlim
  have hC : 0 ≤ K * (m ^ 2 * Real.exp (-(π * (u - 4)) * m)) := mul_nonneg hK (by positivity)
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (fun x hx => hF x m hx hm)).trans ?_
  nlinarith [abs_nonneg (x₂ - x₁)]

/-- Cauchy's theorem on the half-infinite rectangle `[x₁, x₂] × [1, ∞)`: the bottom edge equals
`i` times the difference of the two vertical rays. -/
private lemma bottom_eq_I_smul_sub_of_rect_deform₂₄ {f : ℂ → ℂ} {x₁ x₂ : ℝ}
    (hcontU : ContinuousOn f {z : ℂ | 0 < z.im})
    (hdiffU : DifferentiableOn ℂ f {z : ℂ | 0 < z.im})
    (hint₁ : IntegrableOn (fun t : ℝ => f ((x₁ : ℂ) + (t : ℂ) * I)) (Ioi (1 : ℝ)) volume)
    (hint₂ : IntegrableOn (fun t : ℝ => f ((x₂ : ℂ) + (t : ℂ) * I)) (Ioi (1 : ℝ)) volume)
    (htop : Tendsto (fun m : ℝ => ∫ x in x₁..x₂, f ((x : ℂ) + (m : ℂ) * I)) atTop (𝓝 0)) :
    (∫ x in x₁..x₂, f ((x : ℂ) + I)) =
      I • ((∫ t in Ioi (1 : ℝ), f ((x₁ : ℂ) + (t : ℂ) * I)) -
        ∫ t in Ioi (1 : ℝ), f ((x₂ : ℂ) + (t : ℂ) * I)) := by
  simpa [smul_eq_mul, mul_sub, one_mul] using eq_sub_of_add_eq (by
    simpa [one_mul] using sub_eq_zero.mp <| Complex.rect_deform_of_tendsto_top
      (f := f) (x₁ := x₁) (x₂ := x₂) (y := (1 : ℝ))
      (hcontU.mono fun z hz => show 0 < z.im from lt_of_lt_of_le zero_lt_one
        (by simpa [mem_reProdIm] using hz : _ ∧ z.im ∈ Ici (1 : ℝ)).2)
      (fun z hz =>
        have hz0 : 0 < z.im :=
          lt_trans zero_lt_one (by simpa [mem_reProdIm] using hz : _ ∧ z.im ∈ Ioi (1 : ℝ)).2
        (hdiffU z hz0).differentiableAt
          (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds hz0))
      hint₁ hint₂ htop)

private lemma tendsto_intervalIntegral_Φ₂'_top₂₄ {u : ℝ} (hu : 4 < u) :
    Tendsto (fun m : ℝ => ∫ x in (-1 : ℝ)..0, Φ₂' u ((x : ℂ) + (m : ℂ) * I)) atTop (𝓝 0) := by
  obtain ⟨K, hK0, hK⟩ := exists_bound_norm_φ₂₄''_neg_inv_mul_pow_ten
  refine tendsto_intervalIntegral_top₂₄ hu (by norm_num) hK0 fun x t hx ht => ?_
  have hx' : x ∈ Ioc (-1 : ℝ) 0 := uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 0) ▸ hx
  have h := norm_strip_le₂₄ (u := u) hK (w := ((x + 1 : ℝ) : ℂ) + (t : ℂ) * I)
    (z := (x : ℂ) + (t : ℂ) * I) (by simp) (by simp)
    (by simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
          sub_self, add_zero]
        rw [abs_of_nonneg (by linarith [hx'.1])]; linarith [hx'.2]) ht
  convert h using 3
  simp only [Φ₂', Φ₁']
  push_cast; ring_nf

private lemma tendsto_intervalIntegral_Φ₄'_top₂₄ {u : ℝ} (hu : 4 < u) :
    Tendsto (fun m : ℝ => ∫ x in (1 : ℝ)..0, Φ₄' u ((x : ℂ) + (m : ℂ) * I)) atTop (𝓝 0) := by
  obtain ⟨K, hK0, hK⟩ := exists_bound_norm_φ₂₄''_neg_inv_mul_pow_ten
  refine tendsto_intervalIntegral_top₂₄ hu (by norm_num) hK0 fun x t hx ht => ?_
  have hx' : x ∈ Ioc (0 : ℝ) 1 := uIoc_of_ge (by norm_num : (0 : ℝ) ≤ 1) ▸ hx
  have h := norm_strip_le₂₄ (u := u) hK (w := ((x - 1 : ℝ) : ℂ) + (t : ℂ) * I)
    (z := (x : ℂ) + (t : ℂ) * I) (by simp) (by simp)
    (by simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
          sub_self, add_zero]
        rw [abs_sub_comm, abs_of_nonneg (by linarith [hx'.2])]; linarith [hx'.1]) ht
  convert h using 3
  simp only [Φ₄', Φ₃']
  push_cast; ring_nf

private lemma I₂₄₂'_eq_deform {u : ℝ} (hu : 4 < u) :
    I₂₄₂' u = I • ((∫ t in Ioi (1 : ℝ), Φ₂' u ((-1 : ℂ) + (t : ℂ) * I)) -
      ∫ t in Ioi (1 : ℝ), Φ₂' u ((t : ℂ) * I)) := by
  let g : ℝ → ℂ := fun x : ℝ => Φ₂' u ((x : ℂ) + I)
  have hΦ₁' := Φ₁'_contDiffOn_ℂ (r := u)
  rw [show I₂₄₂' u = ∫ x in (-1 : ℝ)..0, g x by
    dsimp [I₂₄₂', Φ₂]
    rw [show (∫ t in (0 : ℝ)..1, Φ₂' u (z₂' t)) =
        ∫ t in (0 : ℝ)..1, g (t + (-1 : ℝ)) from intervalIntegral.integral_congr fun t ht => by
          simp [g, show z₂' t = (-1 : ℂ) + (t : ℂ) + I by
            simpa using z₂'_eq_of_mem (by simpa [uIcc_of_le zero_le_one] using ht), add_comm],
      show (∫ t in (0 : ℝ)..1, g (t + (-1 : ℝ))) = ∫ x in (-1 : ℝ)..0, g x by norm_num] ]
  simpa [zero_add] using bottom_eq_I_smul_sub_of_rect_deform₂₄ (f := Φ₂' u)
    (x₁ := (-1 : ℝ)) (x₂ := (0 : ℝ)) hΦ₁'.continuousOn (hΦ₁'.differentiableOn (by simp))
    (by simpa [show (fun t : ℝ => Φ₂' u ((-1 : ℂ) + (t : ℂ) * I)) =
        fun t : ℝ => cexp (-(((π * u : ℝ) : ℂ) * I)) * Φ₅' u ((t : ℂ) * I)
        from funext fun t => Φ₁'_shift_left₂₄ u t, IntegrableOn]
      using (integrableOn_Φ₅'_imag_axis₂₄ hu).const_mul _)
    (by simpa using integrableOn_Φ₂'_imag_axis₂₄ hu) (tendsto_intervalIntegral_Φ₂'_top₂₄ hu)

private lemma I₂₄₄'_eq_deform {u : ℝ} (hu : 4 < u) :
    I₂₄₄' u = I • ((∫ t in Ioi (1 : ℝ), Φ₄' u ((1 : ℂ) + (t : ℂ) * I)) -
      ∫ t in Ioi (1 : ℝ), Φ₄' u ((t : ℂ) * I)) := by
  let g : ℝ → ℂ := fun x : ℝ => Φ₄' u ((x : ℂ) + I)
  have hΦ₃' := Φ₃'_contDiffOn_ℂ (r := u)
  rw [show I₂₄₄' u = ∫ x in (1 : ℝ)..0, g x by
    dsimp [I₂₄₄', Φ₄]
    rw [show (∫ t in (0 : ℝ)..1, (-1 : ℂ) * Φ₄' u (z₄' t)) =
        ∫ t in (0 : ℝ)..1, (-1 : ℂ) * g (1 - t) from
      intervalIntegral.integral_congr fun t ht => by
        simp [g, sub_eq_add_neg, show z₄' t = (1 : ℂ) - (t : ℂ) + I by
          simpa using z₄'_eq_of_mem (t := t) (by simpa [uIcc_of_le zero_le_one] using ht)],
      show (∫ t in (0 : ℝ)..1, (-1 : ℂ) * g (1 - t)) =
          (-1 : ℂ) * ∫ t in (0 : ℝ)..1, g (1 - t) from
        intervalIntegral.integral_const_mul _ _,
      show (∫ t in (0 : ℝ)..1, g (1 - t)) = ∫ t in (0 : ℝ)..1, g t by norm_num]
    simpa using (intervalIntegral.integral_symm (a := (0 : ℝ)) (b := (1 : ℝ)) (f := g)).symm]
  simpa [zero_add] using bottom_eq_I_smul_sub_of_rect_deform₂₄ (f := Φ₄' u)
    (x₁ := (1 : ℝ)) (x₂ := (0 : ℝ)) hΦ₃'.continuousOn (hΦ₃'.differentiableOn (by simp))
    (by simpa [show (fun t : ℝ => Φ₄' u ((1 : ℂ) + (t : ℂ) * I)) =
        fun t : ℝ => cexp (((π * u : ℝ) : ℂ) * I) * Φ₅' u ((t : ℂ) * I)
        from funext fun t => Φ₃'_shift_right₂₄ u t, IntegrableOn]
      using (integrableOn_Φ₅'_imag_axis₂₄ hu).const_mul _)
    (by simpa using integrableOn_Φ₄'_imag_axis₂₄ hu) (tendsto_intervalIntegral_Φ₄'_top₂₄ hu)

private lemma I₂₄₆'_eq_deform {u : ℝ} (hu : 4 < u) :
    I₂₄₆' u = I * ((∫ t in Ioi (1 : ℝ), Φ₂' u ((t : ℂ) * I)) -
      2 * (∫ t in Ioi (1 : ℝ), Φ₅' u ((t : ℂ) * I)) + ∫ t in Ioi (1 : ℝ), Φ₄' u ((t : ℂ) * I)) := by
  let μ : Measure ℝ := volume.restrict (Ioi (1 : ℝ))
  let f2 : ℝ → ℂ := fun t => Φ₂' u ((t : ℂ) * I)
  let f5 : ℝ → ℂ := fun t => Φ₅' u ((t : ℂ) * I)
  let f4 : ℝ → ℂ := fun t => Φ₄' u ((t : ℂ) * I)
  have hf2 : Integrable f2 μ := integrableOn_Φ₂'_imag_axis₂₄ hu
  have hf5 : Integrable f5 μ := integrableOn_Φ₅'_imag_axis₂₄ hu
  have hf4 : Integrable f4 μ := integrableOn_Φ₄'_imag_axis₂₄ hu
  dsimp [I₂₄₆', Φ₆]
  rw [show (∫ t in Ici (1 : ℝ), I * Φ₆' u (z₆' t)) = ∫ t in Ici (1 : ℝ), I * Φ₆' u ((t : ℂ) * I)
      from setIntegral_congr_fun measurableSet_Ici fun t ht => by
        simp [show z₆' t = I * (t : ℂ) by
          simpa [mul_assoc, mul_comm, mul_left_comm] using z₆'_eq_of_mem ht, mul_comm],
    integral_Ici_eq_integral_Ioi,
    show (2 * ∫ t in Ioi (1 : ℝ), I * Φ₆' u ((t : ℂ) * I)) =
        ∫ t in Ioi (1 : ℝ), (2 : ℂ) * (I * Φ₆' u ((t : ℂ) * I)) from
      (integral_const_mul (μ := μ) (r := (2 : ℂ))
        (f := fun t : ℝ => I * Φ₆' u ((t : ℂ) * I))).symm,
    setIntegral_congr_fun measurableSet_Ioi (fun t ht => by
      have hfd := Φ_finite_difference_imag_axis₂₄ (u := u) (lt_trans zero_lt_one ht)
      simp only [f2, f5, f4]
      linear_combination (-I) * hfd :
      ∀ t ∈ Ioi (1 : ℝ), (2 : ℂ) * (I * Φ₆' u ((t : ℂ) * I)) = I * (f2 t - 2 * f5 t + f4 t)),
    show (∫ t in Ioi (1 : ℝ), I * (f2 t - 2 * f5 t + f4 t)) =
        I * ∫ t in Ioi (1 : ℝ), (f2 t - 2 * f5 t + f4 t) from
      integral_const_mul (μ := μ) (r := I) (f := fun t => f2 t - 2 * f5 t + f4 t)]
  calc I * (∫ t, (f2 t - 2 * f5 t + f4 t) ∂μ)
      = I * ((∫ t, f2 t - 2 * f5 t ∂μ) + ∫ t, f4 t ∂μ) := by
        simpa using congrArg (I * ·) (integral_add (μ := μ) (hf2.sub (hf5.const_mul 2)) hf4)
    _ = I * ((∫ t, f2 t ∂μ) - 2 * (∫ t, f5 t ∂μ) + ∫ t, f4 t ∂μ) := by
        rw [integral_sub (μ := μ) hf2 (hf5.const_mul 2),
          show (∫ a, (2 : ℂ) * f5 a ∂μ) = (2 : ℂ) * ∫ a, f5 a ∂μ from
            integral_const_mul (μ := μ) (r := (2 : ℂ)) (f := f5)]

private lemma ray_integral_eq_const_mul_central₂₄ {u : ℝ} {G : ℝ → ℂ} {E : ℂ}
    (hG : ∀ t, 1 < t → G t = E * Φ₅' u ((t : ℂ) * I)) :
    (∫ t in Ioi (1 : ℝ), G t) = E * (∫ t in Ioi (1 : ℝ), Φ₅' u ((t : ℂ) * I)) := by
  rw [setIntegral_congr_fun measurableSet_Ioi hG]
  exact integral_const_mul (μ := volume.restrict (Ioi (1 : ℝ))) E
    (fun t : ℝ => Φ₅' u ((t : ℂ) * I))

/-- `I₂₄₂' + I₂₄₄' + I₂₄₆'` is the imaginary-axis tail integral of `Φ₅'` with the phase
`e^{πiu} + e^{-πiu} - 2`, for `u > 4`. -/
private lemma I₂₄₂'_add_I₂₄₄'_add_I₂₄₆'_eq_imag_axis_tail {u : ℝ} (hu : 4 < u) :
    I₂₄₂' u + I₂₄₄' u + I₂₄₆' u =
      I * ((cexp (((π * u : ℝ) : ℂ) * I) + cexp (-(((π * u : ℝ) : ℂ) * I)) - 2) *
        (∫ t in Ioi (1 : ℝ), Φ₅' u ((t : ℂ) * I))) := by
  rw [I₂₄₂'_eq_deform hu, I₂₄₄'_eq_deform hu, I₂₄₆'_eq_deform hu,
    ray_integral_eq_const_mul_central₂₄ (G := fun t => Φ₂' u ((-1 : ℂ) + (t : ℂ) * I))
      (E := cexp (-(((π * u : ℝ) : ℂ) * I)))
      (fun t _ => by simpa [Φ₂'] using Φ₁'_shift_left₂₄ u t),
    ray_integral_eq_const_mul_central₂₄ (G := fun t => Φ₄' u ((1 : ℂ) + (t : ℂ) * I))
      (E := cexp (((π * u : ℝ) : ℂ) * I))
      (fun t _ => by simpa [Φ₄'] using Φ₃'_shift_right₂₄ u t)]
  simp only [smul_eq_mul]; ring

/-- `I₂₄₁' + I₂₄₃' + I₂₄₅'` is the imaginary-axis integral of `Φ₅'` over `[0, 1]` with the phase
`e^{πiu} + e^{-πiu} - 2`. -/
private lemma I₂₄₁'_add_I₂₄₃'_add_I₂₄₅'_eq_imag_axis (u : ℝ) :
    I₂₄₁' u + I₂₄₃' u + I₂₄₅' u =
      I * ((cexp (((π * u : ℝ) : ℂ) * I) + cexp (-(((π * u : ℝ) : ℂ) * I)) - 2) *
        (∫ t in (0 : ℝ)..1, Φ₅' u ((t : ℂ) * I))) := by
  let V0 : ℂ := ∫ t in (0 : ℝ)..1, Φ₅' u ((t : ℂ) * I)
  have hmem : ∀ {t : ℝ}, t ∈ uIcc (0 : ℝ) 1 → t ∈ Icc (0 : ℝ) 1 := fun ht ↦ by
    simpa [uIcc_of_le zero_le_one] using ht
  have hIshift : ∀ (sign : ℂ) (zp : ℝ → ℂ) (Φⱼ : ℝ → ℂ → ℂ)
      (_ : ∀ {t : ℝ}, t ∈ Icc (0 : ℝ) 1 → zp t = sign + (t : ℂ) * I)
      (_ : ∀ t : ℝ, Φⱼ u (sign + (t : ℂ) * I) =
        cexp (sign * (((π * u : ℝ) : ℂ) * I)) * Φ₅' u ((t : ℂ) * I)),
      (∫ t in (0 : ℝ)..1, I * Φⱼ u (zp t)) =
        I * cexp (sign * (((π * u : ℝ) : ℂ) * I)) * V0 := fun sign zp Φⱼ hzp hΦ ↦ by
    rw [intervalIntegral.integral_congr (g := fun t ↦
      (I * cexp (sign * (((π * u : ℝ) : ℂ) * I))) * Φ₅' u ((t : ℂ) * I))
      fun t ht ↦ by simp [hzp (hmem ht), hΦ, mul_assoc] ]
    exact intervalIntegral.integral_const_mul _ (fun t : ℝ => Φ₅' u ((t : ℂ) * I))
  rw [show I₂₄₁' u = I * cexp (-(((π * u : ℝ) : ℂ) * I)) * V0 from by
        simpa [I₂₄₁', Φ₁, mul_assoc, neg_mul, one_mul] using hIshift (-1 : ℂ) z₁' Φ₁'
          (fun ht ↦ by simpa [mul_comm] using z₁'_eq_of_mem ht)
          (fun t ↦ by simpa [neg_mul, one_mul, mul_comm] using Φ₁'_shift_left₂₄ u t),
      show I₂₄₃' u = I * cexp (((π * u : ℝ) : ℂ) * I) * V0 from by
        simpa [I₂₄₃', Φ₃, mul_assoc, one_mul] using hIshift (1 : ℂ) z₃' Φ₃'
          (fun ht ↦ by simpa [mul_comm] using z₃'_eq_of_mem ht)
          (fun t ↦ by simpa [one_mul, mul_comm] using Φ₃'_shift_right₂₄ u t),
      show I₂₄₅' u = (-2 : ℂ) * I * V0 from by
        simpa [I₂₄₅', Φ₅, mul_assoc] using congrArg (fun z : ℂ ↦ (-2 : ℂ) * z) (by
          rw [intervalIntegral.integral_congr (g := fun t ↦ I * Φ₅' u ((t : ℂ) * I))
            fun t ht ↦ by simp [z₅'_eq_of_mem (hmem ht), mul_comm] ]
          exact intervalIntegral.integral_const_mul I (fun t : ℝ => Φ₅' u ((t : ℂ) * I)) :
          (∫ t in (0 : ℝ)..1, I * Φ₅' u (z₅' t)) = I * V0)]
  ring

/-- For real $u$, $e^{i\pi u} + e^{-i\pi u} - 2 = -4 \sin^2(\pi u/2)$. -/
public lemma exp_add_exp_sub_two_eq_neg_four_sin_sq₂₄ (u : ℝ) :
    cexp (((π * u : ℝ) : ℂ) * I) + cexp (-(((π * u : ℝ) : ℂ) * I)) - 2 =
      -((4 * (Real.sin (π * u / 2)) ^ 2 : ℝ) : ℂ) := by
  have htrig := MagicFunction.g.CohnElkies.Trig.two_sub_exp_pi_mul_I_sub_exp_neg_pi_mul_I u
  have hhalf := Real.two_sub_two_cos_eq_four_sin_sq_half (π * u)
  rw [← hhalf, ← htrig]; ring

/-- **Laplace representation of `a₂₄'`** [CKMRV, (2.7)]: for real $u > 4$, the radial profile
$a'_{24}$ (`a₂₄'`) satisfies

$$a'_{24}(u) = 4 i \sin^2\!\left(\frac{\pi u}{2}\right)
\int_0^\infty t^{10} \varphi(i/t)\, e^{-\pi u t}\, dt,$$

where $\varphi$ (`φ₂₄''`) is the kernel of [CKMRV, (2.1)] extended by $0$ outside
$\mathbb{H}$. -/
public theorem a₂₄Radial_eq_laplace : ∀ u : ℝ, 4 < u →
    a₂₄' u = 4 * I * (Real.sin (π * u / 2)) ^ 2 *
      ∫ t in Set.Ioi (0 : ℝ), ((t : ℂ) ^ 10 * φ₂₄'' (I / t)) * Real.exp (-π * u * t) := by
  intro u hu
  have h5Ioi0 : IntegrableOn (fun t : ℝ => Φ₅' u ((t : ℂ) * I)) (Ioi 0) :=
    (aLaplaceIntegrand₂₄_integrableOn hu).neg.congr_fun
      (fun t _ => by simp [Φ₅'_imag_axis₂₄, aLaplaceIntegrand₂₄]) measurableSet_Ioi
  have hsplit : (∫ t in Ioc (0 : ℝ) 1, Φ₅' u ((t : ℂ) * I)) +
      (∫ t in Ioi (1 : ℝ), Φ₅' u ((t : ℂ) * I)) = ∫ t in Ioi (0 : ℝ), Φ₅' u ((t : ℂ) * I) := by
    rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one' ℝ)]
    exact (setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (h5Ioi0.mono_set Ioc_subset_Ioi_self)
      (h5Ioi0.mono_set (Ioi_subset_Ioi zero_le_one))).symm
  have hneg : (∫ t in Ioi (0 : ℝ), Φ₅' u ((t : ℂ) * I)) =
      -∫ t in Ioi (0 : ℝ), ((t : ℂ) ^ 10 * φ₂₄'' (I / t)) * (Real.exp (-π * u * t) : ℂ) := by
    rw [← integral_neg]
    exact setIntegral_congr_fun measurableSet_Ioi fun t _ => by
      simp [Φ₅'_imag_axis₂₄, aLaplaceIntegrand₂₄]
  have hsum : a₂₄' u = (I₂₄₁' u + I₂₄₃' u + I₂₄₅' u) + (I₂₄₂' u + I₂₄₄' u + I₂₄₆' u) := by
    simp only [a₂₄']; ring
  rw [hsum, I₂₄₁'_add_I₂₄₃'_add_I₂₄₅'_eq_imag_axis, I₂₄₂'_add_I₂₄₄'_add_I₂₄₆'_eq_imag_axis_tail hu,
    intervalIntegral.integral_of_le zero_le_one,
    show ∀ A B C : ℂ, I * (C * A) + I * (C * B) = I * (C * (A + B)) from fun _ _ _ ↦ by ring,
    hsplit, hneg, exp_add_exp_sub_two_eq_neg_four_sin_sq₂₄]
  push_cast
  ring

end

end MathlibExt.Geometry.SpherePacking.Dim24
