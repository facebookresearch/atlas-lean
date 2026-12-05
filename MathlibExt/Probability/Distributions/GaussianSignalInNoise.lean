/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Distributions.GaussianConditioning
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# A Gaussian signal observed in Gaussian noise

Let `X ~ N(m, v)` and `Z ~ N(0, w)` be independent real random variables with `w > 0`, and let
`Y = c + g X + Z` for real `c` and `g`. Then `E[X | Y] = m + g v / (g² v + w) (Y - c - g m)`
almost surely: the conditional mean is the best linear predictor, with the signal-to-noise gain
`g v / (g² v + w)`.

Main results:

* `MetaMathlibExt.map_toLp_const_gaussianReal`: the real Gaussian `N(m, v)` sent to the
  one-dimensional Euclidean space `ℝ^Unit` is the multivariate Gaussian with mean `(m)` and
  covariance `[v]`.
* `MetaMathlibExt.condExp_ae_eq_of_affine_add_gaussianReal`: **the conditional mean of a
  Gaussian signal observed in Gaussian noise**, the scalar case of Bayes' theorem for a
  linear-Gaussian observation (`MetaMathlibExt.condDistrib_linear_add_of_indepFun`).
-/

@[expose] public section

set_option autoImplicit false

namespace MetaMathlibExt

open MeasureTheory ProbabilityTheory Matrix WithLp
open scoped NNReal RealInnerProductSpace

/-- **The real Gaussian as a one-dimensional multivariate Gaussian.** Write $N(a, \Sigma)$ for the
multivariate Gaussian distribution with mean $a$ and covariance matrix $\Sigma$. For every
$m \in \mathbb{R}$ and $v \ge 0$, the image of the real Gaussian distribution with mean $m$ and
variance $v$ under the map $r \mapsto (r)$ from $\mathbb{R}$ to the one-dimensional Euclidean
space $\mathbb{R}^{\{*\}}$ is $N((m), (v))$, with the $1 \times 1$ covariance matrix $(v)$.

Source: derived here. -/
theorem map_toLp_const_gaussianReal (m : ℝ) (v : ℝ≥0) :
    (gaussianReal m v).map (fun r : ℝ => toLp 2 (fun _ : Unit => r)) =
      multivariateGaussian (toLp 2 fun _ : Unit => m) (diagonal fun _ : Unit => (v : ℝ)) := by
  have hS : (diagonal fun _ : Unit => (v : ℝ)).PosSemidef :=
    PosSemidef.diagonal fun _ => v.2
  have hmeas : Measurable fun r : ℝ => toLp 2 (fun _ : Unit => r) :=
    (PiLp.continuous_toLp 2 _).measurable.comp (continuous_pi fun _ => continuous_id).measurable
  refine Measure.ext_of_charFun (funext fun t => ?_)
  rw [charFun_apply, integral_map hmeas.aemeasurable (by fun_prop),
    charFun_multivariateGaussian hS]
  have h1 : ∀ r : ℝ, ((⟪toLp 2 (fun _ : Unit => r), t⟫ : ℝ) : ℂ) = (t () : ℂ) * r := fun r => by
    simp [PiLp.inner_apply, mul_comm]
  simp_rw [h1]
  rw [← charFun_apply_real, charFun_gaussianReal]
  congr 1
  simp [PiLp.inner_apply, dotProduct, mulVec, diagonal, mul_comm]
  ring

/-- **The conditional mean of a Gaussian signal observed in Gaussian noise.** Let $X$ and $Z$ be
independent measurable real random variables on a probability space, where $X$ is normal with
mean $m$ and variance $v \ge 0$ and $Z$ is normal with mean $0$ and variance $w > 0$, and let
$c, g \in \mathbb{R}$. Write $Y = c + g X + Z$. Then, almost surely,
$$E[X \mid Y] = m + \frac{g v}{g^2 v + w} \, (Y - c - g m).$$

Source: derived here, as the one-dimensional case of Bayes' theorem for a linear-Gaussian
observation (C. M. Bishop, *Pattern Recognition and Machine Learning*, Springer, 2006,
Section 2.3.3). -/
theorem condExp_ae_eq_of_affine_add_gaussianReal {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {X Z : Ω → ℝ} (hX : Measurable X)
    (hZ : Measurable Z) (hind : IndepFun X Z P) {m : ℝ} {v w : ℝ≥0} (hw : w ≠ 0)
    (hXl : P.map X = gaussianReal m v) (hZl : P.map Z = gaussianReal 0 w) (c g : ℝ) :
    P[X | MeasurableSpace.comap (fun ω => c + g * X ω + Z ω) inferInstance] =ᵐ[P]
      fun ω => m + g * v / (g ^ 2 * v + w) * (c + g * X ω + Z ω - c - g * m) := by
  classical
  set s : ℝ → EuclideanSpace ℝ Unit := fun r => toLp 2 (fun _ : Unit => r) with hs
  have hsm : Measurable s :=
    (PiLp.continuous_toLp 2 _).measurable.comp (continuous_pi fun _ => continuous_id).measurable
  have hdiag : ∀ (d : ℝ) (u : EuclideanSpace ℝ Unit),
      toEuclideanLin (diagonal fun _ : Unit => d) u = toLp 2 (fun _ : Unit => d * u ()) :=
    fun d u => by
      apply WithLp.ofLp_injective
      funext i
      change (diagonal (fun _ : Unit => d) *ᵥ ofLp u) i = d * u ()
      rw [mulVec_diagonal]
  set S : Matrix Unit Unit ℝ := diagonal fun _ => (v : ℝ) with hSdef
  set R : Matrix Unit Unit ℝ := diagonal fun _ => (w : ℝ) with hRdef
  set H : Matrix Unit Unit ℝ := diagonal fun _ => g with hHdef
  have hS : S.PosSemidef := PosSemidef.diagonal fun _ => v.2
  have hR : R.PosSemidef := PosSemidef.diagonal fun _ => w.2
  have hxl : P.map (fun ω => s (X ω)) = multivariateGaussian (s m) S := by
    rw [show (fun ω => s (X ω)) = s ∘ X from rfl, ← Measure.map_map hsm hX, hXl,
      map_toLp_const_gaussianReal]
  have hnl : P.map (fun ω => s (Z ω)) = multivariateGaussian 0 R := by
    rw [show (fun ω => s (Z ω)) = s ∘ Z from rfl, ← Measure.map_map hsm hZ, hZl,
      map_toLp_const_gaussianReal]
    rfl
  have hind' : IndepFun (fun ω => s (X ω)) (fun ω => s (Z ω)) P := hind.comp hsm hsm
  have hwpos : (0 : ℝ) < w := lt_of_le_of_ne w.2 (by exact_mod_cast hw.symm)
  have hden : (0 : ℝ) < g ^ 2 * v + w := by positivity
  have hM : H * S * Hᵀ + R = diagonal fun _ => g ^ 2 * v + w := by
    rw [hHdef, hSdef, hRdef, diagonal_transpose, diagonal_mul_diagonal, diagonal_mul_diagonal,
      diagonal_add]
    congr 1
    funext _
    ring
  have hinv : IsUnit (H * S * Hᵀ + R).det := by
    rw [hM, det_diagonal]
    simpa using hden.ne'
  have hK : S * Hᵀ * (H * S * Hᵀ + R)⁻¹ = diagonal fun _ => g * v / (g ^ 2 * v + w) := by
    have hMinv : (H * S * Hᵀ + R)⁻¹ = diagonal fun _ => (g ^ 2 * v + w)⁻¹ := by
      rw [hM]
      refine inv_eq_left_inv ?_
      rw [diagonal_mul_diagonal, ← diagonal_one]
      congr 1
      funext _
      exact inv_mul_cancel₀ hden.ne'
    rw [hMinv, hHdef, hSdef, diagonal_transpose, diagonal_mul_diagonal, diagonal_mul_diagonal]
    congr 1
    funext _
    ring
  have hcd := condDistrib_linear_add_of_indepFun (x := fun ω => s (X ω)) (v := fun ω => s (Z ω))
    (hsm.comp hX) (hsm.comp hZ) hind' hS hR hxl hnl H hinv
  set Yv : Ω → EuclideanSpace ℝ Unit := fun ω => toEuclideanLin H (s (X ω)) + s (Z ω) with hYv
  have hYv_eq : ∀ ω, Yv ω = s (g * X ω + Z ω) := fun ω => by
    simp only [hYv, hHdef]
    rw [hdiag]
    apply WithLp.ofLp_injective
    funext _
    simp [hs]
  have hYvm : Measurable Yv := by
    rw [show Yv = fun ω => s (g * X ω + Z ω) from funext hYv_eq]
    exact hsm.comp ((hX.const_mul g).add hZ)
  -- the conditional expectation of the coordinate given the vector observation
  have hXint : Integrable X P := by
    have : Integrable id (P.map X) := by
      rw [hXl]
      exact IsGaussian.integrable_id
    exact (integrable_map_measure aestronglyMeasurable_id hX.aemeasurable).mp this
  have hce : P[X | MeasurableSpace.comap Yv inferInstance] =ᵐ[P]
      fun ω => ∫ y, y () ∂condDistrib (fun ω => s (X ω)) Yv P (Yv ω) :=
    condExp_ae_eq_integral_condDistrib (μ := P) hYvm (hsm.comp hX).aemeasurable
      (f := fun z : EuclideanSpace ℝ Unit => z ())
      ((EuclideanSpace.proj (𝕜 := ℝ) ()).continuous.stronglyMeasurable) hXint
  -- the vector observation and `Y` generate the same σ-algebra
  have hcomap : MeasurableSpace.comap Yv inferInstance =
      MeasurableSpace.comap (fun ω => c + g * X ω + Z ω) inferInstance := by
    have h1 : Yv = (fun r => s (r - c)) ∘ fun ω => c + g * X ω + Z ω := by
      funext ω
      rw [hYv_eq, Function.comp_apply]
      congr 1
      ring
    have h2 : (fun ω => c + g * X ω + Z ω) = (fun z : EuclideanSpace ℝ Unit => c + z ()) ∘ Yv := by
      funext ω
      rw [Function.comp_apply, hYv_eq]
      change c + g * X ω + Z ω = c + (g * X ω + Z ω)
      ring
    refine le_antisymm ?_ ?_
    · conv_lhs => rw [h1]
      rw [← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono (hsm.comp (measurable_id.sub_const c)).comap_le
    · conv_lhs => rw [h2]
      rw [← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono
        (measurable_const.add (EuclideanSpace.proj (𝕜 := ℝ) ()).continuous.measurable).comap_le
  rw [← hcomap]
  filter_upwards [hce, ae_of_ae_map hYvm.aemeasurable hcd] with ω h1 h2
  rw [h1, h2]
  have hmean : ∀ (μ : EuclideanSpace ℝ Unit) (T : Matrix Unit Unit ℝ),
      ∫ y, y () ∂multivariateGaussian μ T = μ () := fun μ T => by
    have := (EuclideanSpace.proj (𝕜 := ℝ) ()).integral_comp_comm
      (IsGaussian.integrable_id (μ := multivariateGaussian μ T))
    simpa using this
  rw [hmean, hK, hdiag, hYv_eq]
  simp only [hs, hHdef, hdiag, WithLp.ofLp_add, WithLp.ofLp_sub, Pi.add_apply, Pi.sub_apply]
  ring

end MetaMathlibExt
