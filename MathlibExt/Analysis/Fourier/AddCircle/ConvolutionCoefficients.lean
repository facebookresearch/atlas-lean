/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-!
# Fourier coefficients of convolution on the additive circle

Modulation by a character commutes with convolution. Integrating the resulting identity
factors each coefficient into the corresponding coefficients of the two inputs.
-/

public section

namespace AddCircle

open MeasureTheory ContinuousLinearMap
open scoped Convolution

variable {T : ℝ} [Fact (0 < T)]

/-- **Convolution of two integrable circle functions.** On the circle $\mathbb R/T\mathbb Z$
of period $T>0$ with Haar probability $m$, let $f,g$ be complex-valued integrable functions.
For almost all $x$, the function $y\mapsto f(y)g(x-y)$ is integrable. Its integral in $y$
defines an integrable convolution, taking value zero when the integrand is not integrable,
and $\|f*g\|_1\le\|f\|_1\|g\|_1$.

Source: Sheldon Axler, *Measure, Integration & Real Analysis*, GTM 282, result 11.37, §11B,
p. 357, https://measure.axler.net/. The book uses the multiplicative unit circle; the
arbitrary-period additive formulation and the zero convention are used here. -/
theorem integrable_convolution_circle_bound {f g : AddCircle T → ℂ}
    (hf : Integrable f haarAddCircle) (hg : Integrable g haarAddCircle) :
    (∀ᵐ x ∂haarAddCircle, Integrable (fun y ↦ f y * g (x - y)) haarAddCircle) ∧
    Integrable (f ⋆[mul ℂ ℂ, haarAddCircle] g) haarAddCircle ∧
    lpNorm (f ⋆[mul ℂ ℂ, haarAddCircle] g) 1 haarAddCircle ≤
      lpNorm f 1 haarAddCircle * lpNorm g 1 haarAddCircle := by
  have hfg := hf.integrable_convolution (mul ℂ ℂ) hg
  refine ⟨hf.ae_convolution_exists (mul ℂ ℂ) hg, hfg, ?_⟩
  rw [lpNorm_one_eq_integral_norm hfg.aestronglyMeasurable,
    lpNorm_one_eq_integral_norm hf.aestronglyMeasurable,
    lpNorm_one_eq_integral_norm hg.aestronglyMeasurable]
  let F := fun x ↦ ‖f x‖
  let G := fun x ↦ ‖g x‖
  calc
    _ ≤ ∫ x, (F ⋆[mul ℝ ℝ, haarAddCircle] G) x ∂haarAddCircle := by
      apply integral_mono hfg.norm (hf.norm.integrable_convolution (mul ℝ ℝ) hg.norm)
      intro x
      simpa only [convolution_def, mul_apply', norm_mul, F, G] using
        norm_integral_le_integral_norm (μ := haarAddCircle) (fun y ↦ f y * g (x - y))
    _ = _ := integral_convolution (mul ℝ ℝ) hf.norm hg.norm

/-- **Character modulation commutes with circle convolution.** Write $e_k(x)=e^{2\pi i kx/T}$
on the circle of period $T>0$. For any complex functions $f,g$ on this circle and $k\in\mathbb Z$,
$e_k(f*g)=(e_k f)*(e_k g)$, using Haar probability for convolution. The convolutions use the
integral of $f(y)g(x-y)$ and its modulated counterpart, each interpreted as zero if the
integrand is not integrable.

Source: Sheldon Axler, *Measure, Integration & Real Analysis*, GTM 282, proof of result 11.44,
§11B, p. 360, https://measure.axler.net/. The pointwise modulation identity for arbitrary
functions in additive coordinates is derived here. -/
theorem fourier_mul_convolution (f g : AddCircle T → ℂ) (k : ℤ) :
    (fun x ↦ fourier k x * (f ⋆[mul ℂ ℂ, haarAddCircle] g) x) =
      (fun x ↦ fourier k x * f x) ⋆[mul ℂ ℂ, haarAddCircle] (fun x ↦ fourier k x * g x) := by
  funext x
  simp only [convolution_def, mul_apply', ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  have hχ : (fourier k x : ℂ) = fourier k y * fourier k (x - y) := by
    simp only [fourier_apply, ← Circle.coe_mul, ← toCircle_add, ← smul_add, add_sub_cancel]
  rw [hχ]; ring

/-- **The Fourier coefficient of a convolution.** Let $f,g$ be integrable complex functions
on $\mathbb R/T\mathbb Z$, where $T>0$, with Haar probability $m$. Set
$\widehat f(n)=\int e^{-2\pi i nx/T} f(x)\,dm(x)$ and use the convolution
$(f*g)(x)=\int f(y)g(x-y)\,dm(y)$, taken as zero wherever the integrand is not integrable.
For every integer $n$, $\widehat{f*g}(n)=\widehat f(n)\widehat g(n)$.

Source: Sheldon Axler, *Measure, Integration & Real Analysis*, GTM 282, result 11.44, §11B,
p. 360, https://measure.axler.net/. This is the additive-coordinate version for any period. -/
theorem fourierCoeff_convolution {f g : AddCircle T → ℂ}
    (hf : Integrable f haarAddCircle) (hg : Integrable g haarAddCircle) (n : ℤ) :
    fourierCoeff (f ⋆[mul ℂ ℂ, haarAddCircle] g) n = fourierCoeff f n * fourierCoeff g n := by
  simp only [fourierCoeff, smul_eq_mul]
  rw [fourier_mul_convolution]
  exact integral_convolution (mul ℂ ℂ) (hf.fourier_smul (-n)) (hg.fourier_smul (-n))

end AddCircle
