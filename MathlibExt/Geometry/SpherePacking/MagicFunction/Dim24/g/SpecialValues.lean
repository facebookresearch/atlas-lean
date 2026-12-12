/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
/-
Portions of this file are adapted from:

`SpherePacking/MainTheorem.lean`
(Sphere-Packing-Lean, https://github.com/thefundamentaltheor3m/Sphere-Packing-Lean, at commit
5df95c5124ba691f0d377dbe8a54d6972276b0ef):
Copyright (c) 2025 Bhavik Mehta. All rights reserved.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: Bhavik Mehta, Gareth Ma

Changes made: ported to Lean 4.36 and Mathlib v4.36.0, moved into the `MathlibExt` namespace,
and adapted the statements and proofs to this file and to the current Mathlib API.
-/

module

public import MathlibExt.Geometry.SpherePacking.MagicFunction.Dim24.g.AnotherIntegralB
public import MathlibExt.Geometry.SpherePacking.MagicFunction.Dim24.a.Eigenfunction
public import MathlibExt.Geometry.SpherePacking.MagicFunction.Dim24.b.Eigenfunction
import Mathlib.Topology.Algebra.Module.Cardinality
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Special values of the 24-dimensional eigenfunctions

From the "another integral" representation [CKMRV, (2.10)] we compute the value at the origin
`a(0) = 113218560 i / π` [CKMRV, p. 7]: as `u → 0⁺`, `4i sin²(πu/2) · 113218560/(π³u²)` tends to
`113218560 i/π`, every other term of `p̃(u)` is `O(1/u)`, and the remainder integral stays
bounded. We also show that `a₂₄'` and `b₂₄'` take purely imaginary values on `(0, ∞)`
[CKMRV, p. 7 and p. 10]: by (2.10) and its analogue for `b` they are `±4i sin²(πu/2)` times a real
number for `u ∉ {2, 4}`, and the remaining two points follow by continuity.

## Main statements

* `a₂₄_zero`: `a₂₄ 0 = 113218560 i / π`.
* `fourier_a₂₄_zero`: `𝓕 a₂₄ 0 = 113218560 i / π`.
* `a₂₄'_re_eq_zero`, `b₂₄'_re_eq_zero`: `a₂₄'` and `b₂₄'` are purely imaginary on `(0, ∞)`.

## References

* [CKMRV] H. Cohn, A. Kumar, S. D. Miller, D. Radchenko, M. Viazovska, *The sphere packing
  problem in dimension 24*, Ann. of Math. 185 (2017), arXiv:1603.06518, Sections 2 and 3.
-/

namespace MathlibExt.Geometry.SpherePacking.Dim24

open scoped Topology FourierTransform
open Complex Real MeasureTheory Filter Set b.RealIntegrals

local notation "ℝ²⁴" => EuclideanSpace ℝ (Fin 24)

noncomputable section

/-! ### The value at the origin -/

/-- The radial profile `a₂₄'` is continuous from the right at `0`. -/
private lemma tendsto_a₂₄'_zero : Tendsto a₂₄' (𝓝[>] 0) (𝓝 (a₂₄' 0)) := by
  have h := (SchwartzMap.continuous a₂₄Profile).continuousAt (x := 0) |>.tendsto
  rw [a₂₄Profile_apply_of_nonneg 0 le_rfl] at h
  refine (h.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u hu
  exact a₂₄Profile_apply_of_nonneg u (le_of_lt hu)

/-- `sin(πu/2)/u → π/2` as `u → 0⁺`. -/
private lemma tendsto_sin_div : Tendsto (fun u : ℝ => Real.sin (π * u / 2) / u) (𝓝[>] 0)
    (𝓝 (π / 2)) := by
  have hx : Tendsto (fun u : ℝ => π * u / 2) (𝓝[>] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have : Tendsto (fun u : ℝ => π * u / 2) (𝓝 0) (𝓝 (π * 0 / 2)) :=
        ((continuous_const.mul continuous_id).div_const 2).tendsto 0
      simpa using this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u)
      exact (by positivity : π * u / 2 ≠ 0)
  have h := (Real.tendsto_sin_div_nhdsNE_zero.comp hx).const_mul (π / 2)
  rw [mul_one] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u)
  simp only [Function.comp_apply]
  field_simp

/-- The value of the $+1$ Fourier eigenfunction $a_{24}$ (`a₂₄`) at the origin:
$a_{24}(0) = 113218560\, i/\pi$ [CKMRV, p. 7]. -/
public theorem a₂₄_zero : a₂₄ 0 = 113218560 * I / π := by
  rw [a₂₄_apply, norm_zero, sq, mul_zero]
  have hπ : (π : ℂ) ≠ 0 := mod_cast Real.pi_ne_zero
  -- the remainder integral is bounded for `u ≥ 0`
  set R : ℝ → ℂ := fun u => ∫ t in Ioi (0 : ℝ),
    ((t : ℂ) ^ 10 * φ₂₄'' (I / t) - p₂₄ t) * Real.exp (-π * u * t)
  have hint0 : Integrable (fun t : ℝ => ‖aAnotherBase₂₄ t‖) (volume.restrict (Ioi 0)) := by
    have := (aAnotherIntegrand₂₄_integrableOn (u := 0) le_rfl).norm
    simpa using this
  set B : ℝ := ∫ t in Ioi (0 : ℝ), ‖aAnotherBase₂₄ t‖
  have hRb : ∀ u : ℝ, 0 ≤ u → ‖R u‖ ≤ B := fun u hu => by
    refine norm_integral_le_of_norm_le hint0 (ae_restrict_of_forall_mem measurableSet_Ioi
      fun t (ht : 0 < t) => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    have h0 : 0 ≤ π * u * t := mul_nonneg (mul_nonneg Real.pi_pos.le hu) ht.le
    exact mul_le_of_le_one_right (norm_nonneg _) (Real.exp_le_one_iff.2 (by nlinarith))
  -- the rational part of `p̃` that is regular at `0`
  set Q : ℝ → ℂ := fun u => -864 / (π ^ 3 * ((u : ℂ) - 4)) + 725760 / (π ^ 3 * ((u : ℂ) - 2) ^ 2) -
    2218752 / (π ^ 3 * ((u : ℂ) - 2))
  have hQ : ContinuousAt Q 0 := by
    have hc := Complex.continuous_ofReal.continuousAt (x := (0 : ℝ))
    refine ((continuousAt_const.div (continuousAt_const.mul (hc.sub continuousAt_const)) ?_).add
      (continuousAt_const.div (continuousAt_const.mul ((hc.sub continuousAt_const).pow 2)) ?_)).sub
      (continuousAt_const.div (continuousAt_const.mul (hc.sub continuousAt_const)) ?_) <;>
    exact mul_ne_zero (pow_ne_zero _ hπ) (by norm_num)
  set s : ℝ → ℝ := fun u => Real.sin (π * u / 2)
  set g : ℝ → ℂ := fun u => 4 * I * ((s u : ℂ) ^ 2 * Q u +
    113218560 / π ^ 3 * (((s u / u : ℝ) : ℂ)) ^ 2 -
    223140096 / π ^ 3 * ((s u : ℂ) * ((s u / u : ℝ) : ℂ)) + (s u : ℂ) ^ 2 * R u)
  have hs0 : Tendsto s (𝓝[>] 0) (𝓝 0) := by
    have h := ((by fun_prop : Continuous s).tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    simpa [s] using h
  have hs : Tendsto (fun u : ℝ => (s u : ℂ)) (𝓝[>] 0) (𝓝 0) := by
    simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto 0).comp hs0
  have hsu : Tendsto (fun u : ℝ => ((s u / u : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 ((π / 2 : ℝ) : ℂ)) :=
    (Complex.continuous_ofReal.tendsto _).comp tendsto_sin_div
  have hsR : Tendsto (fun u : ℝ => (s u : ℂ) ^ 2 * R u) (𝓝[>] 0) (𝓝 0) := by
    have hlim : Tendsto (fun u : ℝ => ‖(s u : ℂ)‖ ^ 2 * B) (𝓝[>] 0) (𝓝 0) := by
      have h := (hs.norm.pow 2).mul_const B
      rwa [norm_zero, zero_pow two_ne_zero, zero_mul] at h
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u)
    rw [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_left (hRb u hu.le) (by positivity)
  have hg : Tendsto g (𝓝[>] 0) (𝓝 (113218560 * I / π)) := by
    have h1 := (hs.pow 2).mul (hQ.tendsto.mono_left nhdsWithin_le_nhds)
    have h2 := (hsu.pow 2).const_mul (113218560 / π ^ 3 : ℂ)
    have h3 := (hs.mul hsu).const_mul (223140096 / π ^ 3 : ℂ)
    have h := (((h1.add h2).sub h3).add hsR).const_mul (4 * I)
    have hval : 4 * I * ((0 : ℂ) ^ 2 * Q 0 + 113218560 / π ^ 3 * ((π / 2 : ℝ) : ℂ) ^ 2 -
        223140096 / π ^ 3 * (0 * ((π / 2 : ℝ) : ℂ)) + 0) = 113218560 * I / π := by
      push_cast
      field_simp
      ring
    rw [hval] at h
    exact h
  have hev : ∀ᶠ u in 𝓝[>] (0 : ℝ), a₂₄' u = g u := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with u hu
    have hu0 : (u : ℂ) ≠ 0 := mod_cast hu.1.ne'
    rw [a₂₄Radial_eq_another_integral hu.1 (by linarith [hu.2]) (by linarith [hu.2])]
    change 4 * I * (Real.sin (π * u / 2) : ℂ) ^ 2 * (pTilde₂₄ u + R u) = g u
    simp only [g, pTilde₂₄, Q, s]
    generalize R u = r
    push_cast
    field_simp
  exact tendsto_nhds_unique tendsto_a₂₄'_zero (hg.congr' (hev.mono fun _ h => h.symm))

/-- For the $+1$ Fourier eigenfunction $a_{24}$ (`a₂₄`) of [CKMRV, Lemma 2.1], the Fourier
transform of $a_{24}$ takes the value $(\mathcal{F} a_{24})(0) = 113218560\, i/\pi$ at the
origin. -/
public theorem fourier_a₂₄_zero : 𝓕 (a₂₄ : ℝ²⁴ → ℂ) 0 = 113218560 * I / π := by
  have h := congrArg (fun f : SchwartzMap ℝ²⁴ ℂ => (f : ℝ²⁴ → ℂ)) eig_a₂₄
  have h' : 𝓕 (a₂₄ : ℝ²⁴ → ℂ) = (a₂₄ : ℝ²⁴ → ℂ) := by
    simpa [FourierTransform.fourierCLE_apply, SchwartzMap.fourier_coe] using h
  rw [h', a₂₄_zero]

/-! ### Purely imaginary values -/

/-- Extension of `re f = 0` from `(0, ∞) \ S`, `S` finite, to `(0, ∞)` for continuous `f`. -/
private lemma re_eq_zero_of_pos_of_finite (f : ℝ → ℂ) (hf : Continuous f) {S : Set ℝ}
    (hS : S.Finite) (h : ∀ u : ℝ, 0 < u → u ∉ S → (f u).re = 0) {u : ℝ} (hu : 0 < u) :
    (f u).re = 0 := by
  have hdense : Dense Sᶜ := hS.countable.dense_compl ℝ
  have hsub : Ioi (0 : ℝ) ⊆ closure (Ioi 0 ∩ Sᶜ) := hdense.open_subset_closure_inter isOpen_Ioi
  have hclosed : IsClosed {v : ℝ | (f v).re = 0} :=
    isClosed_eq (Complex.continuous_re.comp hf) continuous_const
  exact closure_minimal (fun v (hv : v ∈ Ioi 0 ∩ Sᶜ) => h v hv.1 hv.2) hclosed (hsub hu)

/-- A complex number of the form `c i sin²(x) E` with `c`, `x` real and `E` real is purely
imaginary. -/
private lemma re_mul_I_sin_sq_eq_zero (c x : ℝ) {E : ℂ} (hE : E.im = 0) :
    ((c : ℂ) * I * (Real.sin x : ℂ) ^ 2 * E).re = 0 := by
  have h : E = (E.re : ℂ) := Complex.ext rfl (by simp [hE])
  rw [h, show (Real.sin x : ℂ) ^ 2 = ((Real.sin x ^ 2 : ℝ) : ℂ) by push_cast; ring]
  generalize Real.sin x ^ 2 = r
  simp [Complex.mul_re, Complex.mul_im]

/-- The integral over `(0, ∞)` of a real-valued function, viewed in `ℂ`, has zero imaginary
part. -/
private lemma im_setIntegral_eq_zero {f : ℝ → ℂ} (hf : ∀ t ∈ Ioi (0 : ℝ), (f t).im = 0) :
    (∫ t in Ioi (0 : ℝ), f t).im = 0 := by
  rw [show (∫ t in Ioi (0 : ℝ), f t) = ∫ t in Ioi (0 : ℝ), (((f t).re : ℝ) : ℂ) from
    setIntegral_congr_fun measurableSet_Ioi fun t ht => Complex.ext rfl (by simp [hf t ht])]
  exact (congrArg Complex.im (integral_ofReal (𝕜 := ℂ) (μ := volume.restrict (Ioi (0 : ℝ)))
    (f := fun t => (f t).re))).trans (Complex.ofReal_im _)

/-- The radial profile $a'_{24}$ (`a₂₄'`) of $a_{24}$, with $a_{24}(x) = a'_{24}(\lVert x\rVert^2)$,
is purely imaginary on $(0, \infty)$: $\operatorname{Re} a'_{24}(u) = 0$ for every $u > 0$
[CKMRV, p. 7]. -/
public theorem a₂₄'_re_eq_zero {u : ℝ} (hu : 0 < u) : (a₂₄' u).re = 0 := by
  have key : ∀ v : ℝ, 0 < v → v ∉ ({2, 4} : Set ℝ) → (a₂₄Profile v).re = 0 := by
    intro v hv hvS
    have hv2 : v ≠ 2 := fun h => hvS (by simp [h])
    have hv4 : v ≠ 4 := fun h => hvS (by simp [h])
    rw [a₂₄Profile_apply_of_nonneg v hv.le, a₂₄Radial_eq_another_integral hv hv2 hv4,
      show (4 : ℂ) = ((4 : ℝ) : ℂ) by norm_num]
    refine re_mul_I_sin_sq_eq_zero 4 (π * v / 2) ?_
    rw [Complex.add_im, im_setIntegral_eq_zero fun t (ht : 0 < t) => ?_]
    · rw [show pTilde₂₄ v = ((-864 / (π ^ 3 * (v - 4)) + 725760 / (π ^ 3 * (v - 2) ^ 2) -
          2218752 / (π ^ 3 * (v - 2)) + 113218560 / (π ^ 3 * v ^ 2) - 223140096 / (π ^ 3 * v) :
          ℝ) : ℂ) by simp only [pTilde₂₄]; push_cast; ring, Complex.ofReal_im, zero_add]
    · have him := im_φ₂₄''_I_div ht
      have hφ : φ₂₄'' (I / t) = ((φ₂₄'' (I / t)).re : ℂ) := Complex.ext rfl (by simp [him])
      rw [hφ, show ((t : ℂ) ^ 10 * ((φ₂₄'' (I / t)).re : ℂ) - (p₂₄ t : ℂ)) *
          (Real.exp (-π * v * t) : ℂ) = (((t ^ 10 * (φ₂₄'' (I / t)).re - p₂₄ t) *
            Real.exp (-π * v * t) : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_im]
  rw [← a₂₄Profile_apply_of_nonneg u hu.le]
  exact re_eq_zero_of_pos_of_finite _ (SchwartzMap.continuous _) (by simp) key hu

private lemma b₂₄Radial_apply_of_nonneg {u : ℝ} (hu : 0 ≤ u) : b₂₄Radial u = b₂₄' u := by
  simp [b₂₄Radial, b₂₄', hu, add_assoc]

/-- The radial profile $b'_{24}$ (`b₂₄'`) of $b_{24}$, with $b_{24}(x) = b'_{24}(\lVert x\rVert^2)$,
is purely imaginary on $(0, \infty)$: $\operatorname{Re} b'_{24}(u) = 0$ for every $u > 0$
[CKMRV, p. 10]. -/
public theorem b₂₄'_re_eq_zero {u : ℝ} (hu : 0 < u) : (b₂₄' u).re = 0 := by
  have key : ∀ v : ℝ, 0 < v → v ∉ ({2, 4} : Set ℝ) → (b₂₄Radial v).re = 0 := by
    intro v hv hvS
    have hv2 : v ≠ 2 := fun h => hvS (by simp [h])
    have hv4 : v ≠ 4 := fun h => hvS (by simp [h])
    rw [b₂₄Radial_apply_of_nonneg hv.le, b₂₄Radial_eq_another_integral hv hv2 hv4,
      show (-4 : ℂ) = ((-4 : ℝ) : ℂ) by norm_num]
    refine re_mul_I_sin_sq_eq_zero (-4) (π * v / 2) ?_
    rw [Complex.add_im, im_setIntegral_eq_zero fun t (ht : 0 < t) => ?_]
    · rw [show ψITilde₂₄ v = ((2 / (π * (v - 4)) - 464 / (π * (v - 2)) + 172128 / (π * v) :
          ℝ) : ℂ) by simp only [ψITilde₂₄]; push_cast; ring, Complex.ofReal_im, zero_add]
    · have him := im_ψI₂₄'_I_mul ht
      have hψ : ψI₂₄' (I * t) = ((ψI₂₄' (I * t)).re : ℂ) := Complex.ext rfl (by simp [him])
      rw [hψ, show (((ψI₂₄' (I * t)).re : ℂ) - 2 * (Real.exp (4 * π * t) : ℂ) +
          464 * (Real.exp (2 * π * t) : ℂ) - 172128) * (Real.exp (-π * v * t) : ℂ) =
          ((((ψI₂₄' (I * t)).re - 2 * Real.exp (4 * π * t) + 464 * Real.exp (2 * π * t) -
            172128) * Real.exp (-π * v * t) : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_im]
  rw [← b₂₄Radial_apply_of_nonneg hu.le]
  exact re_eq_zero_of_pos_of_finite _ (SchwartzMap.continuous _) (by simp) key hu

end

end MathlibExt.Geometry.SpherePacking.Dim24
