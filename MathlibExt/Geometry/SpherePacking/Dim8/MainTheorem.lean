/-
Copyright (c) 2025 Bhavik Mehta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bhavik Mehta, Gareth Ma
-/
/-
Attribution and modification notice (Apache License 2.0, Section 4): this file is adapted
from
`SpherePacking/MainTheorem.lean`
in thefundamentaltheor3m/Sphere-Packing-Lean
(https://github.com/thefundamentaltheor3m/Sphere-Packing-Lean) at commit
5df95c5124ba691f0d377dbe8a54d6972276b0ef.
Changes made: ported to Lean 4.36 and Mathlib fc4f59e5; moved the namespaces `MagicFunction` and
`SpherePacking` into `MathlibExt.Geometry.SpherePacking` (the scaled magic function into
`MathlibExt.Geometry.SpherePacking.Dim8`); restated the main theorem with the packing densities
of `MathlibExt.Geometry.Spherical.EuclideanPackingDensity` and added the optimal density `Δ 8`;
computed the Fourier transform of the scaled function with
`MathlibExt.Fourier.fourier_comp_smulOfNeZero_apply` and applied the bound through
`MathlibExt.Geometry.PackingBounds.FullAdmissible`.
-/
module
public import MathlibExt.Geometry.SpherePacking.Comparison
public import MathlibExt.Geometry.SpherePacking.E8.Packing
public import MathlibExt.Geometry.SpherePacking.Dim8.UpperBound
public import MathlibExt.Geometry.SpherePacking.PoissonLattice
public import MathlibExt.Geometry.SpherePacking.MagicFunction.Dim8.a.Eigenfunction
public import MathlibExt.Geometry.SpherePacking.MagicFunction.Dim8.b.Eigenfunction

/-!
# Optimal sphere packing in dimension 8

We define `scaledMagic`, obtained from Viazovska's magic function `g` by precomposing with
scaling by `√2`, transfer the Cohn–Elkies conditions from `g` to `scaledMagic`, and combine the
Cohn–Elkies linear programming bound with the density of the `E₈` lattice packing.

## Main statements

* `MathlibExt.Geometry.SpherePacking.euclideanPackingDensity_eight`: the sphere-packing constant
  in dimension 8 is `π⁴ / 384`; the lower bound is the density of the `E₈` lattice packing
  (`MathlibExt.Geometry.SpherePacking.upperDensity_E8Packing`).
* `MathlibExt.Geometry.SpherePacking.optimalDensity_eight`: the optimal density `Δ 8` of
  packings of unit balls in `ℝ⁸` is `π⁴ / 384`.
* `g_real` / `g_real_fourier`: `g` and `𝓕 g` are real-valued.
-/

open MathlibExt.Quasimodular MathlibExt.Geometry.SpherePacking.MagicFunction

namespace MathlibExt.Geometry.SpherePacking.MagicFunction.g.CohnElkies

open scoped FourierTransform SchwartzMap
open Real Complex FourierEigenfunctions
open MeasureTheory

local notation "ℝ⁸" => EuclideanSpace ℝ (Fin 8)
local notation "FT" => FourierTransform.fourierCLE ℂ (SchwartzMap ℝ⁸ ℂ)

namespace PureImaginary

private lemma setIntegral_im_ofReal (f : ℝ → ℝ) :
    (∫ t in Set.Ioi (0 : ℝ), ((f t : ℝ) : ℂ)).im = 0 := by
  simpa using congrArg Complex.im
    (integral_ofReal (μ := (volume : Measure ℝ).restrict (Set.Ioi (0 : ℝ))) (𝕜 := ℂ) (f := f))

lemma a'_re_eq_zero_of_pos_ne_two {u : ℝ} (hu : 0 < u) (hu2 : u ≠ 2) : (a' u).re = 0 := by
  have hEq := IntegralReps.aRadial_eq_another_integral_main (u := u) hu hu2
  set Iterm : ℂ :=
      ∫ t in Set.Ioi (0 : ℝ),
        ((((t ^ (2 : ℕ) : ℝ) : ℂ) * φ₀'' ((Complex.I : ℂ) / (t : ℂ)) -
                ((36 / (π ^ (2 : ℕ)) : ℝ) : ℂ) * Real.exp (2 * π * t) +
                ((8640 / π : ℝ) : ℂ) * t -
                ((18144 / (π ^ (2 : ℕ)) : ℝ) : ℂ)) *
            Real.exp (-π * u * t))
  set E : ℂ := (36 : ℂ) / (π ^ (3 : ℕ) * (u - 2)) -
    (8640 : ℂ) / (π ^ (3 : ℕ) * u ^ (2 : ℕ)) + (18144 : ℂ) / (π ^ (3 : ℕ) * u) + Iterm
  have hEq' : a' u = (4 * (Complex.I : ℂ)) * (Real.sin (π * u / 2)) ^ (2 : ℕ) * E := by
    simpa [E, Iterm, IntegralReps.aAnotherIntegrand, mul_assoc] using hEq
  have hIterm : Iterm.im = 0 := by
    let innerR : ℝ → ℝ := fun t => (t ^ (2 : ℕ)) * (φ₀'' ((Complex.I : ℂ) / (t : ℂ))).re -
      (36 / (π ^ (2 : ℕ)) : ℝ) * Real.exp (2 * π * t) +
      (8640 / π : ℝ) * t - (18144 / (π ^ (2 : ℕ)) : ℝ)
    rw [show Iterm = ∫ t in Set.Ioi (0 : ℝ), ((innerR t * Real.exp (-π * u * t) : ℝ) : ℂ) from
      MeasureTheory.setIntegral_congr_fun (μ := (volume : Measure ℝ)) (s := Set.Ioi (0 : ℝ))
        measurableSet_Ioi fun t (ht : 0 < t) => by
          rw [show φ₀'' ((Complex.I : ℂ) / (t : ℂ)) =
            ((φ₀'' ((Complex.I : ℂ) / (t : ℂ))).re : ℂ) from by
              apply Complex.ext <;> simp [φ₀''_imag_axis_div_im t ht]]
          push_cast [innerR]; ring]
    exact setIntegral_im_ofReal (f := fun t => innerR t * Real.exp (-π * u * t))
  have hEim : E.im = 0 := by
    simp [E, Complex.add_im, Complex.sub_im, hIterm, Complex.div_im, Complex.mul_im,
      Discriminant.im_pow_eq_zero_of_im_eq_zero (show ((π : ℂ)).im = 0 by simp) 3,
      Discriminant.im_pow_eq_zero_of_im_eq_zero (show ((u : ℂ)).im = 0 by simp) 2]
  rw [hEq', show ((Real.sin (π * u / 2) : ℂ) ^ (2 : ℕ)) =
      (((Real.sin (π * u / 2)) ^ (2 : ℕ) : ℝ) : ℂ) by simp [Complex.ofReal_pow]]
  have : (((Real.sin (π * u / 2)) ^ (2 : ℕ) : ℝ) : ℂ).im = 0 := Complex.ofReal_im _
  simp_all

lemma b'_re_eq_zero_of_pos_ne_two {u : ℝ} (hu : 0 < u) (hu2 : u ≠ 2) : (b' u).re = 0 := by
  have hEq := IntegralReps.bRadial_eq_another_integral_main (u := u) hu hu2
  set Iterm : ℂ :=
      ∫ t in Set.Ioi (0 : ℝ),
        (b.ψI' ((Complex.I : ℂ) * (t : ℂ)) - (144 : ℂ) - Real.exp (2 * π * t)) *
          Real.exp (-π * u * t)
  set E : ℂ := (144 : ℂ) / (π * u) + (1 : ℂ) / (π * (u - 2)) + Iterm
  have hEq' : b' u = (-4 * (Complex.I : ℂ)) * (Real.sin (π * u / 2)) ^ (2 : ℕ) * E := by
    simpa [E, Iterm, IntegralReps.bAnotherIntegrand, mul_assoc] using hEq
  have hIterm : Iterm.im = 0 := by
    let innerR : ℝ → ℝ := fun t =>
      (b.ψI' ((Complex.I : ℂ) * (t : ℂ))).re - (144 : ℝ) - Real.exp (2 * π * t)
    rw [show Iterm = ∫ t in Set.Ioi (0 : ℝ), ((innerR t * Real.exp (-π * u * t) : ℝ) : ℂ) from
      MeasureTheory.setIntegral_congr_fun (μ := (volume : Measure ℝ)) (s := Set.Ioi (0 : ℝ))
        measurableSet_Ioi fun t (ht : 0 < t) => by
          rw [show b.ψI' ((Complex.I : ℂ) * (t : ℂ)) =
            ((b.ψI' ((Complex.I : ℂ) * (t : ℂ))).re : ℂ) from by
              apply Complex.ext <;> simp [ψI'_imag_axis_im t ht]]
          push_cast [innerR]; ring]
    exact setIntegral_im_ofReal (f := fun t => innerR t * Real.exp (-π * u * t))
  have hEim : E.im = 0 := by
    simp [E, Complex.add_im, hIterm, Complex.div_im, Complex.mul_im]
  rw [hEq', show ((Real.sin (π * u / 2) : ℂ) ^ (2 : ℕ)) =
      (((Real.sin (π * u / 2)) ^ (2 : ℕ) : ℝ) : ℂ) by simp [Complex.ofReal_pow]]
  have : (((Real.sin (π * u / 2)) ^ (2 : ℕ) : ℝ) : ℂ).im = 0 := Complex.ofReal_im _
  simp_all

/-- Extend `re = 0` from `(0,∞) \ {2}` to all of `(0,∞)` using continuity. -/
private lemma re_eq_zero_of_pos_from_ne_two (f : ℝ → ℂ) (hcont : Continuous f)
    (h : ∀ {u : ℝ}, 0 < u → u ≠ 2 → (f u).re = 0) {u : ℝ} (hu : 0 < u) : (f u).re = 0 := by
  by_cases hu2 : u = 2
  · subst hu2
    refine (IsClosed.closure_subset_iff
        (isClosed_eq (Complex.continuous_re.comp hcont) continuous_const)).2
      (fun r (hr : r ∈ Set.Ioi (0 : ℝ) \ ({2} : Set ℝ)) =>
        h hr.1 fun h' => hr.2 (by simp [h']))
      (Metric.mem_closure_iff.2 fun ε hε => ⟨2 + ε / 2,
        ⟨show (0 : ℝ) < 2 + ε / 2 by positivity,
          fun h => by linarith [show (2 + ε / 2 : ℝ) = 2 by simpa using h]⟩, ?_⟩)
    rw [Real.dist_eq, show (2 : ℝ) - (2 + ε / 2) = -(ε/2) by ring, abs_neg,
      abs_of_pos (by linarith : (0:ℝ) < ε / 2)]; linarith
  · exact h hu hu2

end PureImaginary

/-- For every $x \in \mathbb{R}^8$, the value $a(x)$ of the $+1$ Fourier eigenfunction `a` is
purely imaginary: $\operatorname{Re} a(x) = 0$. -/
public theorem a_pureImag (x : ℝ⁸) : (a x).re = 0 := by
  by_cases hx : x = 0
  · subst hx; simp [MagicFunction.a.SpecialValues.a_zero]
  · simpa [FourierEigenfunctions.a, RadialSchwartz.schwartzMap_multidimensional_of_schwartzMap_real,
      SchwartzMap.compCLM_apply] using PureImaginary.re_eq_zero_of_pos_from_ne_two a'
        (SchwartzMap.continuous a') PureImaginary.a'_re_eq_zero_of_pos_ne_two
        (u := ‖x‖ ^ 2) (by simpa using pow_pos (norm_pos_iff.2 hx) 2)

/-- For every $x \in \mathbb{R}^8$, the value $b(x)$ of the $-1$ Fourier eigenfunction `b` is
purely imaginary: $\operatorname{Re} b(x) = 0$. -/
public theorem b_pureImag (x : ℝ⁸) : (b x).re = 0 := by
  by_cases hx : x = 0
  · subst hx; simp [MagicFunction.b.SpecialValues.b_zero]
  · simpa [FourierEigenfunctions.b, RadialSchwartz.schwartzMap_multidimensional_of_schwartzMap_real,
      SchwartzMap.compCLM_apply] using PureImaginary.re_eq_zero_of_pos_from_ne_two b'
        (SchwartzMap.continuous b') PureImaginary.b'_re_eq_zero_of_pos_ne_two
        (u := ‖x‖ ^ 2) (by simpa using pow_pos (norm_pos_iff.2 hx) 2)

/-- For every $x \in \mathbb{R}^8$, Viazovska's magic function $g$ (`g`) takes a real value at
$x$: $g(x) = \operatorname{Re} g(x)$. -/
public theorem g_real (x : ℝ⁸) : (↑(g x).re : ℂ) = g x :=
  Complex.ext (by simp) (by
    simp [g, smul_eq_mul, Complex.sub_im,
      Complex.mul_im, a_pureImag (x := x), b_pureImag (x := x), div_eq_mul_inv, Complex.mul_re])

/-- For every $x \in \mathbb{R}^8$, the Fourier transform $\hat g$ of Viazovska's magic function
`g` takes a real value at $x$: $\hat g(x) = \operatorname{Re} \hat g(x)$. -/
public theorem g_real_fourier (x : ℝ⁸) : (↑((𝓕 g x).re : ℂ)) = (𝓕 g x) := by
  refine Complex.ext (by simp) ?_
  have hFg : FT g = ((↑π * I) / 8640) • a + (I / (240 * (↑π))) • b := by
    simp [g, map_sub, map_smul, MagicFunction.a.Fourier.eig_a, MagicFunction.b.Fourier.eig_b,
      -FourierTransform.fourierCLE_apply]
  change (0 : ℝ) = ((𝓕 g) x).im
  rw [show (𝓕 g) = FT g from by simp, hFg]
  simp [smul_eq_mul, Complex.add_im, Complex.mul_im,
    a_pureImag (x := x), b_pureImag (x := x), div_eq_mul_inv, Complex.mul_re]

end MathlibExt.Geometry.SpherePacking.MagicFunction.g.CohnElkies

namespace MathlibExt.Geometry.SpherePacking.Dim8

open scoped FourierTransform ENNReal SchwartzMap
open SchwartzMap MeasureTheory Real Metric
open MathlibExt.Geometry.SpherePacking.MagicFunction.g.CohnElkies

local notation "ℝ⁸" => EuclideanSpace ℝ (Fin 8)
local notation "FT" => FourierTransform.fourierCLE ℂ (SchwartzMap ℝ⁸ ℂ)

/-- The rescaled magic function $x \mapsto g(\sqrt{2}\,x)$ on $\mathbb{R}^8$, as a Schwartz
function, where $g$ is Viazovska's magic function `g`. -/
@[expose] public noncomputable def scaledMagic : 𝓢(ℝ⁸, ℂ) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    (LinearEquiv.smulOfNeZero (K := ℝ) (M := ℝ⁸) (Real.sqrt 2)
      (Real.sqrt_ne_zero'.2 (by positivity))).toContinuousLinearEquiv g

/-- For $x \in \mathbb{R}^8$, `scaledMagic` takes the value $g(\sqrt{2}\,x)$ at $x$, where $g$ is
Viazovska's magic function `g`. -/
public lemma scaledMagic_apply (x : ℝ⁸) : scaledMagic x = g ((Real.sqrt 2) • x) := by
  simp [scaledMagic]

/-- The rescaled magic function `scaledMagic` takes the value $1$ at the origin. -/
public theorem scaledMagic_zero : scaledMagic 0 = 1 := by
  simp [scaledMagic_apply, g_zero]

/-- `|√2| ^ 8 = 16`. -/
private lemma abs_sqrt_two_pow_eight : |Real.sqrt 2| ^ 8 = (16 : ℝ) := by
  rw [abs_of_nonneg (Real.sqrt_nonneg _), show (8 : ℕ) = 2 * 4 from rfl, pow_mul,
    Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2)]
  norm_num

/-- For $x \in \mathbb{R}^8$, the Fourier transform $\hat h$ of the rescaled magic function
$h$ = `scaledMagic` is $\hat h(x) = \tfrac{1}{16}\,\hat g(x/\sqrt{2})$, where $\hat g$ is the
Fourier transform of Viazovska's magic function `g`. -/
public theorem fourier_scaledMagic_apply (x : ℝ⁸) :
    𝓕 scaledMagic x = (16 : ℝ)⁻¹ • 𝓕 g ((Real.sqrt 2)⁻¹ • x) := by
  rw [scaledMagic, MathlibExt.Fourier.fourier_comp_smulOfNeZero_apply, abs_sqrt_two_pow_eight]

/-- The Fourier transform of the rescaled magic function `scaledMagic` takes the value $1/16$
at the origin. -/
public theorem fourier_scaledMagic_zero : 𝓕 scaledMagic 0 = (1 / 16 : ℂ) := by
  have hg0 : 𝓕 g 0 = 1 := by
    simpa [FourierTransform.fourierCLE_apply] using (fourier_g_zero : FT g 0 = 1)
  rw [fourier_scaledMagic_apply, smul_zero, hg0, Complex.real_smul, mul_one]
  norm_num

/-- For every $x \in \mathbb{R}^8$, the rescaled magic function $h$ = `scaledMagic` takes a real
value at $x$: $h(x) = \operatorname{Re} h(x)$. -/
public theorem scaledMagic_real : ∀ x : ℝ⁸, (↑(scaledMagic x).re : ℂ) = scaledMagic x :=
  fun x => by simpa [scaledMagic_apply] using g_real (x := (Real.sqrt 2) • x)

/-- For every $x \in \mathbb{R}^8$, the Fourier transform $\hat h$ of the rescaled magic function
$h$ = `scaledMagic` takes a real value at $x$: $\hat h(x) = \operatorname{Re} \hat h(x)$. -/
public theorem scaledMagic_real_fourier :
    ∀ x : ℝ⁸, (↑((𝓕 scaledMagic x).re : ℂ)) = (𝓕 scaledMagic x) := fun x => by
  have him := congrArg Complex.im (g_real_fourier ((Real.sqrt 2)⁻¹ • x))
  rw [Complex.ofReal_im] at him
  refine Complex.ext (by simp) ?_
  rw [Complex.ofReal_im, fourier_scaledMagic_apply, Complex.smul_im, ← him, smul_zero]

/-- Cohn–Elkies sign condition for the rescaled magic function $h$ = `scaledMagic`:
$\operatorname{Re} h(x) \le 0$ for every $x \in \mathbb{R}^8$ with $\lVert x\rVert \ge 1$. -/
public theorem scaledMagic_cohnElkies₁ :
    ∀ x : ℝ⁸, ‖x‖ ≥ 1 → (scaledMagic x).re ≤ 0 := fun x hx => by
  have h2 : (2 : ℝ) ≤ ‖(Real.sqrt 2) • x‖ ^ (2 : ℕ) := by
    rw [norm_smul, mul_pow, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2)]
    nlinarith [mul_le_mul hx hx (by positivity) (norm_nonneg x), sq_nonneg ‖x‖]
  simpa [scaledMagic_apply] using g_nonpos_of_norm_sq_ge_two (x := (Real.sqrt 2) • x) h2

/-- Cohn–Elkies sign condition for the rescaled magic function $h$ = `scaledMagic`:
$\operatorname{Re} \hat h(x) \ge 0$ for every $x \in \mathbb{R}^8$, where $\hat h$ is the Fourier
transform of $h$. -/
public theorem scaledMagic_cohnElkies₂ : ∀ x : ℝ⁸, (𝓕 scaledMagic x).re ≥ 0 := fun x => by
  rw [fourier_scaledMagic_apply, Complex.smul_re]
  exact smul_nonneg (by norm_num) (by simpa using fourier_g_nonneg (x := (Real.sqrt 2)⁻¹ • x))

/-- `scaledMagic` as an admissible function of the full Cohn–Elkies linear program in `ℝ⁸`. -/
private noncomputable def scaledMagicAdmissible : PackingBounds.FullAdmissible 8 where
  function := scaledMagic
  real x := by simpa using (congrArg Complex.im (scaledMagic_real x)).symm
  fourier_real x := by simpa using (congrArg Complex.im (scaledMagic_real_fourier x)).symm
  fourier_nonneg := scaledMagic_cohnElkies₂
  fourier_zero_pos := by rw [fourier_scaledMagic_zero]; norm_num
  outside_nonpos := scaledMagic_cohnElkies₁

/-- The Cohn–Elkies quantity of the rescaled magic function $h$ = `scaledMagic`:

$$\frac{\operatorname{Re} h(0)}{\operatorname{Re} \hat h(0)} \cdot \operatorname{vol} B(0, 1/2)
  = \frac{\pi^4}{384},$$

where $\hat h$ is the Fourier transform of $h$ and $B(0, 1/2)$ is the open ball of radius $1/2$
about the origin of $\mathbb{R}^8$. -/
public lemma scaledMagic_cohnElkies_value :
    (scaledMagic 0).re / (𝓕 scaledMagic 0).re * volume.real (ball (0 : ℝ⁸) (1 / 2)) =
      π ^ 4 / 384 := by
  have hvol : volume.real (ball (0 : ℝ⁸) (1 / 2)) = (1 / 2 : ℝ) ^ 8 * (π ^ 4 / 24) := by
    rw [measureReal_def, InnerProductSpace.volume_ball_of_dim_even (k := 4) (by simp),
      finrank_euclideanSpace, Fintype.card_fin, ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal (by positivity)]
    norm_num [Nat.factorial]
  rw [scaledMagic_zero, fourier_scaledMagic_zero, hvol]
  norm_num
  ring

/-- **The linear programming bound in dimension 8.** The sphere-packing constant $\Delta_8$ of
$\mathbb{R}^8$, the supremum in $[0, \infty]$ of the upper densities of all sphere packings in
$\mathbb{R}^8$ (`MathlibExt.Geometry.euclideanPackingDensity`), is at most $\pi^4/384$. -/
public theorem euclideanPackingDensity_eight_le :
    euclideanPackingDensity 8 ≤ ENNReal.ofReal (π ^ 4 / 384) := by
  have h := euclideanPackingDensity_le_ofReal_of_linearProgramming (by norm_num)
    scaledMagicAdmissible
  have hq : PackingBounds.fullQuotient scaledMagicAdmissible *
      volume.real (ball (0 : ℝ⁸) (1 / 2)) = π ^ 4 / 384 := by
    rw [PackingBounds.fullQuotient]
    exact scaledMagic_cohnElkies_value
  rwa [hq] at h

end MathlibExt.Geometry.SpherePacking.Dim8

namespace MathlibExt.Geometry.SpherePacking

open KeplerPackingComparison (Δ)

/-- **Viazovska's theorem (dimension 8).** The sphere-packing constant $\Delta_8$ of
$\mathbb{R}^8$, the supremum in $[0, \infty]$ of the upper densities of all sphere packings in
$\mathbb{R}^8$ (`MathlibExt.Geometry.euclideanPackingDensity`), equals $\pi^4/384$
(M. S. Viazovska, Ann. of Math. 185 (2017)). -/
public theorem euclideanPackingDensity_eight :
    euclideanPackingDensity 8 = ENNReal.ofReal (Real.pi ^ 4 / 384) :=
  euclideanPackingDensity_eq_of_le_upperDensity E8Packing.toEuclideanPacking
    Dim8.euclideanPackingDensity_eight_le upperDensity_E8Packing.ge

/-- **Viazovska's theorem (dimension 8), optimal density form.** The optimal density
$\Delta(8)$ (`MathlibExt.Geometry.KeplerPackingComparison.Δ`), the supremum of the densities of
the packings of open unit balls in $\mathbb{R}^8$, equals $\pi^4/384$ (M. S. Viazovska, Ann. of
Math. 185 (2017)). -/
public theorem optimalDensity_eight : Δ 8 = Real.pi ^ 4 / 384 :=
  optimalDensity_eq_of_upperDensity_eq E8Packing.toEuclideanPacking (by positivity)
    upperDensity_E8Packing Dim8.euclideanPackingDensity_eight_le

end MathlibExt.Geometry.SpherePacking
