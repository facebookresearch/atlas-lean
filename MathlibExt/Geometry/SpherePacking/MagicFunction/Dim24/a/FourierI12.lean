/-
Copyright (c) 2025 Sphere Packing in Lean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sphere Packing in Lean contributors
-/
/-
Attribution and modification notice (Apache License 2.0, Section 4): this file is adapted
from
`SpherePacking/MagicFunction/a/Eigenfunction.lean`
in thefundamentaltheor3m/Sphere-Packing-Lean
(https://github.com/thefundamentaltheor3m/Sphere-Packing-Lean) at commit
5df95c5124ba691f0d377dbe8a54d6972276b0ef.
Changes made: ported to Lean 4.36 and Mathlib fc4f59e5; moved the namespaces `MagicFunction` and
`SpherePacking` into `MathlibExt.Geometry.SpherePacking` and `SpherePacking.ForMathlib` into
`MathlibExt`; adapted to dimension 24 and weight -8 (the kernel `φ` of Cohn,
Kumar, Miller, Radchenko and Viazovska in place of Viazovska's `φ₀`); split the source file into
three files; adapted the proofs to the current Mathlib API and replaced helpers by Mathlib or ATLAS
declarations.
-/

module

public import MathlibExt.Geometry.SpherePacking.MagicFunction.Dim24.a.FourierI5
public import MathlibExt.Geometry.SpherePacking.MagicFunction.Dim8.a.Eigenfunction
public import MathlibExt.Geometry.SpherePacking.MagicFunction.WedgeSetContour
import MathlibExt.Geometry.SpherePacking.MagicFunction.Dim24.GaussianFourier
import MathlibExt.Analysis.SpecialFunctions.Gaussian.EvenDimFourier

/-!
# The Fourier transforms of the pieces `I₁` and `I₂` of the 24-dimensional eigenfunction

The Fourier transform on `ℝ²⁴` maps the Gaussian `x ↦ e^{πi‖x‖²z}` to
`w ↦ (i/z)¹² e^{πi‖w‖²(-1/z)} = z⁻¹² e^{πi‖w‖²(-1/z)}`. We write the pieces `I₁`, `I₂`, `I₃ + I₄`
as curve integrals, define the Fourier-side integrand `Φ₁_fourier` and show that it is the
pull-back of `Φ₃'` under `z ↦ -1/z`, which uses only the periodicity of `φ` [CKMRV, proof of
Lemma 2.1], and compute the inner Gaussian integrals of the kernels of `𝓕 I₁` and `𝓕 I₂`.

## Main statements

* `a.Fourier.Φ₁_fourier_eq_deriv_mobiusInv_mul_Φ₃'`: the pull-back identity.
* `a.Fourier.integral_permI1Kernel_x`, `a.Fourier.integral_permI2Kernel_x`: the Gaussian
  integrals.
* `a.Fourier.integrable_perm_I₁_kernel`: integrability of the kernel of `𝓕 I₁`.

## References

* [CKMRV] H. Cohn, A. Kumar, S. D. Miller, D. Radchenko, M. Viazovska, *The sphere packing
  problem in dimension 24*, Ann. of Math. 185 (2017), arXiv:1603.06518, Section 2.
-/

open MathlibExt.Gaussian

namespace MathlibExt.Geometry.SpherePacking.Dim24

namespace a.Fourier

noncomputable section

open scoped FourierTransform RealInnerProductSpace Topology Interval
open a.SchwartzIntegrals SchwartzMap Filter
open MeasureTheory Set Complex Real MathlibExt.RadialSchwartz
    SpherePacking.Integration
  SpherePacking.Contour a.ComplexIntegrands
open MathlibExt.Geometry.SpherePacking.MagicFunction.Parametrisations
open MathlibExt.Geometry.SpherePacking.MagicFunction (scalarOneForm scalarOneForm_apply)
open SchwartzMap (fourierCLE_fourierCLE_of_even)

local notation "ℝ²⁴" => EuclideanSpace ℝ (Fin 24)

/-- For $r \in \mathbb{R}$, the contour piece $I_1'(r)$ (`I₂₄₁'`) equals the curve integral of
$\Phi_1'(r, z)\,dz$ along the segment from $-1$ to $-1 + i$, where
$\Phi_1'(r, z) = \varphi(-1/(z+1))\,(z+1)^{10}\,e^{\pi i r z}$ (`Φ₁'`) and $\varphi$ is the kernel
`φ₂₄` extended by $0$ outside $\mathbb{H}$ (`φ₂₄''`). -/
public lemma I₂₄₁'_eq_curveIntegral_segment (r : ℝ) :
    I₂₄₁' r = (∫ᶜ z in Path.segment (-1 : ℂ) (-1 + Complex.I), scalarOneForm (Φ₁' r) z) := by
  rw [show (∫ᶜ z in Path.segment (-1 : ℂ) (-1 + Complex.I), scalarOneForm (Φ₁' r) z) =
      ∫ t in (0 : ℝ)..1, (scalarOneForm (Φ₁' r) (AffineMap.lineMap (-1 : ℂ) (-1 + Complex.I) t))
        ((-1 + Complex.I) - (-1 : ℂ)) from curveIntegral_segment _ _ _]
  exact intervalIntegral.integral_congr fun t ht => by
    rw [show ((AffineMap.lineMap (-1 : ℂ) (-1 + Complex.I)) t) = z₁line t from lineMap_z₁line t,
      ← z₁'_eq_z₁line t (by rwa [Set.uIcc_of_le zero_le_one] at ht)]
    simp [a.RealIntegrands.Φ₁_def, scalarOneForm_apply]

/-- For $r \in \mathbb{R}$, the contour piece $I_2'(r)$ (`I₂₄₂'`) equals the curve integral of
$\Phi_1'(r, z)\,dz$ along the segment from $-1 + i$ to $i$, where
$\Phi_1'(r, z) = \varphi(-1/(z+1))\,(z+1)^{10}\,e^{\pi i r z}$ (`Φ₁'`) and $\varphi$ is the kernel
`φ₂₄` extended by $0$ outside $\mathbb{H}$ (`φ₂₄''`). -/
public lemma I₂₄₂'_eq_curveIntegral_segment (r : ℝ) :
    I₂₄₂' r = (∫ᶜ z in Path.segment ((-1 : ℂ) + Complex.I) Complex.I, scalarOneForm (Φ₁' r) z) := by
  rw [show (∫ᶜ z in Path.segment ((-1 : ℂ) + Complex.I) Complex.I, scalarOneForm (Φ₁' r) z) =
      ∫ t in (0 : ℝ)..1,
        (scalarOneForm (Φ₁' r) (AffineMap.lineMap ((-1 : ℂ) + Complex.I) Complex.I t))
          (Complex.I - ((-1 : ℂ) + Complex.I)) from curveIntegral_segment _ _ _]
  exact intervalIntegral.integral_congr fun t ht => by
    rw [show ((AffineMap.lineMap ((-1 : ℂ) + Complex.I) Complex.I) t) = z₂line t from
      lineMap_z₂line t, ← z₂'_eq_z₂line t (by rwa [Set.uIcc_of_le zero_le_one] at ht)]
    simp [a.RealIntegrands.Φ₂_def, scalarOneForm_apply, Φ₂']

/-- For $r \in \mathbb{R}$, the sum $I_3'(r) + I_4'(r)$ of the contour pieces `I₂₄₃'` and `I₂₄₄'`
equals the sum of the curve integrals of $\Phi_3'(r, z)\,dz$ along the segments from $1$ to $1 + i$
and from $1 + i$ to $i$, where $\Phi_3'(r, z) = \varphi(-1/(z-1))\,(z-1)^{10}\,e^{\pi i r z}$
(`Φ₃'`) and $\varphi$ is the kernel `φ₂₄` extended by $0$ outside $\mathbb{H}$ (`φ₂₄''`). -/
public lemma I₂₄₃'_add_I₂₄₄'_eq_curveIntegral_segments (r : ℝ) :
    I₂₄₃' r + I₂₄₄' r =
      (∫ᶜ z in Path.segment (1 : ℂ) ((1 : ℂ) + Complex.I), scalarOneForm (Φ₃' r) z) +
        ∫ᶜ z in Path.segment ((1 : ℂ) + Complex.I) Complex.I, scalarOneForm (Φ₃' r) z := by
  rw [show (∫ᶜ z in Path.segment (1 : ℂ) ((1 : ℂ) + Complex.I), scalarOneForm (Φ₃' r) z) =
      ∫ t in (0 : ℝ)..1,
        (scalarOneForm (Φ₃' r) (AffineMap.lineMap (1 : ℂ) ((1 : ℂ) + Complex.I) t))
          ((1 + Complex.I) - (1 : ℂ)) from curveIntegral_segment _ _ _,
    show (∫ᶜ z in Path.segment ((1 : ℂ) + Complex.I) Complex.I, scalarOneForm (Φ₃' r) z) =
      ∫ t in (0 : ℝ)..1,
        (scalarOneForm (Φ₃' r) (AffineMap.lineMap ((1 : ℂ) + Complex.I) Complex.I t))
          (Complex.I - ((1 : ℂ) + Complex.I)) from curveIntegral_segment _ _ _]
  refine congr_arg₂ _ (intervalIntegral.integral_congr fun t ht => ?_)
    (intervalIntegral.integral_congr fun t ht => ?_)
  · rw [show ((AffineMap.lineMap (1 : ℂ) (1 + Complex.I)) t) = z₃' t from
      lineMap_z₃_eq_z₃' t (by rwa [Set.uIcc_of_le zero_le_one] at ht)]
    simp [a.RealIntegrands.Φ₃_def, scalarOneForm_apply]
  · rw [show ((AffineMap.lineMap ((1 : ℂ) + Complex.I) Complex.I) t) = z₄' t from
      lineMap_z₄_eq_z₄' t (by rwa [Set.uIcc_of_le zero_le_one] at ht)]
    simp [a.RealIntegrands.Φ₄_def, scalarOneForm_apply, Φ₄']

/-- The Fourier-side integrand of $I_1$ and $I_2$: for $r \in \mathbb{R}$ and $z \in \mathbb{C}$,

$$\Phi_1^{\mathcal{F}}(r, z) = \varphi(-1/(z+1))\,(z+1)^{10}\,(i/z)^{12}\,e^{-\pi i r/z},$$

where $\varphi$ is the kernel `φ₂₄` extended by $0$ outside $\mathbb{H}$ (`φ₂₄''`) and division by
$0$ gives $0$. It is the integrand
$\Phi_1'(r, z) = \varphi(-1/(z+1))\,(z+1)^{10}\,e^{\pi i r z}$ (`Φ₁'`) with the Gaussian
$x \mapsto e^{\pi i \lVert x\rVert^2 z}$ on $\mathbb{R}^{24}$ replaced by its Fourier transform
$w \mapsto (i/z)^{12} e^{-\pi i \lVert w\rVert^2/z}$ (for $\operatorname{Im} z > 0$), at
$r = \lVert w\rVert^2$. -/
@[expose] public def Φ₁_fourier (r : ℝ) (z : ℂ) : ℂ :=
  φ₂₄'' (-1 / (z + 1)) * (z + 1) ^ 10 * (((Complex.I : ℂ) / z) ^ (12 : ℕ)) *
    cexp ((Real.pi : ℂ) * Complex.I * (r : ℂ) * (-1 / z))

/-- For $r \in \mathbb{R}$ and $z \in \mathbb{C}$ with $\operatorname{Im} z > 0$,
$\Phi_1^{\mathcal{F}}(r, z) = m'(z)\,\Phi_3'(r, m(z))$, where $m(z) = -1/z$
(`SpherePacking.mobiusInv`): the integrand `Φ₁_fourier` is the pull-back of
$\Phi_3'(r, z) = \varphi(-1/(z-1))\,(z-1)^{10}\,e^{\pi i r z}$ (`Φ₃'`) under $z \mapsto -1/z$. Here
$\Phi_1^{\mathcal{F}}(r, z) = \varphi(-1/(z+1))\,(z+1)^{10}\,(i/z)^{12}\,e^{-\pi i r/z}$ and
$\varphi$ is the kernel `φ₂₄` extended by $0$ outside $\mathbb{H}$. -/
public lemma Φ₁_fourier_eq_deriv_mobiusInv_mul_Φ₃' (r : ℝ) (z : ℂ) (hz : 0 < z.im) :
    Φ₁_fourier r z = (deriv SpherePacking.mobiusInv z) * Φ₃' r (SpherePacking.mobiusInv z) := by
  have hz0 : z ≠ 0 := fun h => absurd (show z.im = 0 by simp [h]) hz.ne'
  have hz1 : z + 1 ≠ 0 := fun h => absurd (show (z + 1).im = 0 by simp [h]) (by simpa using hz.ne')
  have hpos : 0 < (-1 / (z + 1)).im := by
    rw [neg_div, one_div, ← inv_neg]
    exact UpperHalfPlane.im_inv_neg_coe_pos ⟨z + 1, by simpa using hz⟩
  have e : (-1 / z - 1 : ℂ) = -(z + 1) / z := by field_simp; ring
  have harg : (-1 / (-1 / z - 1) : ℂ) = -1 / (z + 1) + 1 := by
    rw [e]; field_simp; ring
  have hI12 : (I : ℂ) ^ 12 = 1 := by
    rw [show (12 : ℕ) = 4 * 3 from rfl, pow_mul, Complex.I_pow_four, one_pow]
  have h₁ : Φ₁_fourier r z = (1 / z ^ (2 : ℕ)) * Φ₃' r (-1 / z) := by
    rw [Φ₁_fourier, Φ₃', show (-1 / z - 1 : ℂ) = -1 / z - 1 from rfl, harg,
      φ₂₄''_add_one _ hpos, e, div_pow I z 12, hI12, div_pow, neg_pow,
      show ((-1 : ℂ) ^ 10) = 1 by norm_num]
    field_simp
  simpa [SpherePacking.mobiusInv, SpherePacking.deriv_mobiusInv (z := z), div_eq_mul_inv, mul_assoc,
    mul_left_comm, mul_comm] using h₁

/-- For $w \in \mathbb{R}^{24}$, the kernel of the Fourier transform of `I₁` at $w$ in the
variables $x \in \mathbb{R}^{24}$ and the segment parameter $t$: the function on
$\mathbb{R}^{24} \times \mathbb{R}$

$$(x, t) \mapsto e^{-2\pi i \langle x, w\rangle}\, i\, \Phi_1'(\lVert x\rVert^2, -1 + i t),$$

where $\Phi_1'(r, z) = \varphi(-1/(z+1))\,(z+1)^{10}\,e^{\pi i r z}$ (`Φ₁'`) and $\varphi$ is the
kernel `φ₂₄` extended by $0$ outside $\mathbb{H}$. -/
@[expose] public def permI1Kernel (w : ℝ²⁴) : ℝ²⁴ × ℝ → ℂ := fun p =>
  cexp (↑(-2 * (π * ⟪p.1, w⟫)) * I) * ((I : ℂ) * Φ₁' (‖p.1‖ ^ 2) (z₁line p.2))

/-- For $w \in \mathbb{R}^{24}$, the kernel of the Fourier transform of `I₂` at $w$ in the
variables $x \in \mathbb{R}^{24}$ and the segment parameter $t$: the function on
$\mathbb{R}^{24} \times \mathbb{R}$

$$(x, t) \mapsto e^{-2\pi i \langle x, w\rangle}\, \Phi_1'(\lVert x\rVert^2, -1 + t + i),$$

where $\Phi_1'(r, z) = \varphi(-1/(z+1))\,(z+1)^{10}\,e^{\pi i r z}$ (`Φ₁'`) and $\varphi$ is the
kernel `φ₂₄` extended by $0$ outside $\mathbb{H}$. -/
@[expose] public def permI2Kernel (w : ℝ²⁴) : ℝ²⁴ × ℝ → ℂ := fun p =>
  cexp (↑(-2 * (π * ⟪p.1, w⟫)) * I) * Φ₁' (‖p.1‖ ^ 2) (z₂line p.2)

private lemma continuousAt_Φ₁'_comp {z : ℝ → ℂ} (hz : Continuous z) {p : ℝ²⁴ × ℝ}
    (hpos : 0 < (z p.2 + 1).im) :
    ContinuousAt (fun q : ℝ²⁴ × ℝ => Φ₁' (‖q.1‖ ^ 2) (z q.2)) p := by
  have hφterm : ContinuousAt (fun q : ℝ²⁴ × ℝ => φ₂₄'' ((-1 : ℂ) / (z q.2 + 1))) p := by
    have hcont : ContinuousAt (fun s : ℝ => φ₂₄'' ((-1 : ℂ) / (z s + 1))) p.2 := by
      have hden : z p.2 + 1 ≠ 0 := fun h => hpos.ne' (by simp [h])
      have hmem : (-1 : ℂ) / (z p.2 + 1) ∈ UpperHalfPlane.upperHalfPlaneSet := by
        simpa [UpperHalfPlane.upperHalfPlaneSet] using
          (show 0 < ((-1 : ℂ) / (z p.2 + 1)).im by
            rw [neg_div, one_div, ← inv_neg]; exact UpperHalfPlane.im_inv_neg_coe_pos ⟨_, hpos⟩)
      have hφ : ContinuousAt (fun w : ℂ => φ₂₄'' w) ((-1 : ℂ) / (z p.2 + 1)) :=
        (φ₂₄''_holo.differentiableAt
          (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds hmem)).continuousAt
      exact ContinuousAt.comp (f := fun s : ℝ => (-1 : ℂ) / (z s + 1)) hφ
        (continuousAt_const.div ((hz.continuousAt).add continuousAt_const) (by simpa using hden))
    simpa [Function.comp_def] using hcont.comp continuousAt_snd
  have hz_pt : ContinuousAt (fun q : ℝ²⁴ × ℝ => z q.2) p := hz.continuousAt.comp continuousAt_snd
  have hpow : ContinuousAt (fun q : ℝ²⁴ × ℝ => (z q.2 + 1) ^ (10 : ℕ)) p := by fun_prop
  have hexp : ContinuousAt
      (fun q : ℝ²⁴ × ℝ => cexp ((π : ℂ) * I * ((‖q.1‖ ^ 2 : ℝ) : ℂ) * z q.2)) p := by fun_prop
  dsimp [Φ₁']
  exact (hφterm.mul hpow).mul hexp

private lemma aestronglyMeasurable_of_continuousOn_univ_prod_Ioc01 {f : ℝ²⁴ × ℝ → ℂ}
    (hcont : ContinuousOn f (univ ×ˢ Ioc (0 : ℝ) 1)) :
    AEStronglyMeasurable f ((volume : Measure ℝ²⁴).prod μIoc01) := by
  have hμ : ((volume : Measure ℝ²⁴).prod μIoc01) =
      (((volume : Measure ℝ²⁴).prod (volume : Measure ℝ)).restrict (univ ×ˢ Ioc (0 : ℝ) 1)) := by
    simpa using prod_muIoc01_eq_restrict (μ := (volume : Measure ℝ²⁴))
  simpa [hμ] using hcont.aestronglyMeasurable (MeasurableSet.univ.prod measurableSet_Ioc)

/-- For $w \in \mathbb{R}^{24}$, the kernel `permI1Kernel w`,
$(x, t) \mapsto e^{-2\pi i \langle x, w\rangle}\, i\, \Phi_1'(\lVert x\rVert^2, -1 + i t)$, is
almost everywhere strongly measurable for the product of Lebesgue measure on $\mathbb{R}^{24}$ and
Lebesgue measure on $\mathbb{R}$ restricted to $(0, 1]$ (`μIoc01`). Here
$\Phi_1'(r, z) = \varphi(-1/(z+1))\,(z+1)^{10}\,e^{\pi i r z}$ (`Φ₁'`), where $\varphi$ is the
kernel `φ₂₄` extended by $0$ outside $\mathbb{H}$. -/
public lemma permI1Kernel_measurable (w : ℝ²⁴) :
    AEStronglyMeasurable (permI1Kernel w) ((volume : Measure ℝ²⁴).prod μIoc01) := by
  refine aestronglyMeasurable_of_continuousOn_univ_prod_Ioc01 fun p hp => ?_
  have hpos : 0 < (z₁line p.2 + 1).im := by simpa using ((Set.mem_prod.mp hp).2).1
  have hphase : ContinuousAt (fun q : ℝ²⁴ × ℝ => cexp (↑(-2 * (π * ⟪q.1, w⟫)) * I)) p := by
    fun_prop
  exact (hphase.mul (continuousAt_const.mul
    (continuousAt_Φ₁'_comp continuous_z₁line hpos))).continuousWithinAt

/-- For $w \in \mathbb{R}^{24}$, the kernel `permI2Kernel w`,
$(x, t) \mapsto e^{-2\pi i \langle x, w\rangle}\, \Phi_1'(\lVert x\rVert^2, -1 + t + i)$, is almost
everywhere strongly measurable for the product of Lebesgue measure on $\mathbb{R}^{24}$ and Lebesgue
measure on $\mathbb{R}$ restricted to $(0, 1]$ (`μIoc01`). Here
$\Phi_1'(r, z) = \varphi(-1/(z+1))\,(z+1)^{10}\,e^{\pi i r z}$ (`Φ₁'`), where $\varphi$ is the
kernel `φ₂₄` extended by $0$ outside $\mathbb{H}$. -/
public lemma permI2Kernel_measurable (w : ℝ²⁴) :
    AEStronglyMeasurable (permI2Kernel w) ((volume : Measure ℝ²⁴).prod μIoc01) := by
  refine aestronglyMeasurable_of_continuousOn_univ_prod_Ioc01 fun p _ => ?_
  have hphase : ContinuousAt (fun q : ℝ²⁴ × ℝ => cexp (↑(-2 * (π * ⟪q.1, w⟫)) * I)) p := by
    fun_prop
  exact (hphase.mul (continuousAt_Φ₁'_comp continuous_z₂line (by simp))).continuousWithinAt

/-- For $w \in \mathbb{R}^{24}$ and almost every $t \in (0, 1]$, the slice
$x \mapsto e^{-2\pi i \langle x, w\rangle}\, \Phi_1'(\lVert x\rVert^2, -1 + t + i)$ of
`permI2Kernel w` is Lebesgue integrable on $\mathbb{R}^{24}$. Here
$\Phi_1'(r, z) = \varphi(-1/(z+1))\,(z+1)^{10}\,e^{\pi i r z}$ (`Φ₁'`), where $\varphi$ is the
kernel `φ₂₄` extended by $0$ outside $\mathbb{H}$. -/
public lemma ae_integrable_permI2Kernel_slice (w : ℝ²⁴) :
    (∀ᵐ t : ℝ ∂μIoc01, Integrable (fun x : ℝ²⁴ ↦ permI2Kernel w (x, t)) (volume : Measure ℝ²⁴)) :=
  (ae_restrict_iff' measurableSet_Ioc).2 <| .of_forall fun t _ => by
    have hz : 0 < (z₂line t).im := by simp
    have hg : Integrable (fun x : ℝ²⁴ ↦ Φ₁' (‖x‖ ^ 2) (z₂line t)) (volume : Measure ℝ²⁴) := by
      simpa [Φ₁'] using (integrable_gaussian_cexp_pi_mul_I_mul (V := ℝ²⁴) (z := z₂line t)
        hz).const_mul (φ₂₄'' (-1 / (z₂line t + 1)) * (z₂line t + 1) ^ 10)
    simpa [permI2Kernel, mul_assoc] using hg.bdd_mul (c := (1 : ℝ))
      (by fun_prop : AEStronglyMeasurable (fun x : ℝ²⁴ ↦ cexp (↑(-2 * (π * ⟪x, w⟫)) * I)) volume)
      (.of_forall fun x ↦ (Complex.norm_exp_ofReal_mul_I (-2 * (π * ⟪x, w⟫))).le)

lemma integral_norm_permI1Kernel_bound (w : ℝ²⁴) (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) 1) :
    (∫ x : ℝ²⁴, ‖permI1Kernel w (x, t)‖) ≤ ‖φ₂₄'' ((I : ℂ) / t)‖ * (1 / t ^ 2) := by
  have ht0 : 0 < t := ht.1
  have harg : (-1 / (z₁line t + 1) : ℂ) = (I : ℂ) / t := by
    simpa [z₁line_add_one] using show (-1 / ((I : ℂ) * (t : ℂ)) : ℂ) = (I : ℂ) / t by
      field_simp [ht0.ne']; simp [Complex.I_sq]
  have hexp (x : ℝ²⁴) : ‖cexp (Real.pi * I * (‖x‖ ^ 2) * (z₁line t : ℂ))‖ =
      rexp (-(Real.pi * (t * (‖x‖ ^ 2)))) := by
    rw [show ‖cexp (Real.pi * I * (‖x‖ ^ 2) * (z₁line t : ℂ))‖ =
        rexp (-Real.pi * (‖x‖ ^ 2) * t) from by
      simpa [z₁line_im, mul_assoc, mul_left_comm, mul_comm] using
        norm_cexp_pi_mul_I_mul_sq (z := z₁line t) (x := x)]; ring_nf
  have hnorm (x : ℝ²⁴) :
      ‖permI1Kernel w (x, t)‖ =
        ‖φ₂₄'' ((I : ℂ) / t)‖ * t ^ 10 * rexp (-(Real.pi * (t * (‖x‖ ^ 2)))) := calc
    ‖permI1Kernel w (x, t)‖
        = ‖cexp (↑(-2 * (π * ⟪x, w⟫)) * I)‖ *
            ‖(I : ℂ) * Φ₁' (‖x‖ ^ 2) (z₁line t)‖ := by simp [permI1Kernel, mul_assoc]
      _ = ‖Φ₁' (‖x‖ ^ 2) (z₁line t)‖ := by simp [show ‖cexp (-(2 * (↑π * ↑⟪x, w⟫) * I))‖ = (1 : ℝ)
            from by simpa [mul_assoc, mul_left_comm, mul_comm] using
              Complex.norm_exp_ofReal_mul_I (-2 * (π * ⟪x, w⟫))]
      _ = ‖φ₂₄'' (-1 / (z₁line t + 1))‖ * ‖(z₁line t + 1) ^ 10‖ *
            ‖cexp (Real.pi * I * (‖x‖ ^ 2) * (z₁line t : ℂ))‖ := by simp [Φ₁', mul_assoc]
      _ = ‖φ₂₄'' ((I : ℂ) / t)‖ * t ^ 10 * rexp (-(Real.pi * (t * (‖x‖ ^ 2)))) := by
            rw [harg, show ‖(z₁line t + 1) ^ 10‖ = t ^ 10 by simp [abs_of_pos ht0], hexp x]
  refine le_of_eq ?_
  rw [show (fun x : ℝ²⁴ => ‖permI1Kernel w (x, t)‖) =
        fun x : ℝ²⁴ => ‖φ₂₄'' ((I : ℂ) / t)‖ * t ^ 10 * rexp (-(Real.pi * (t * (‖x‖ ^ 2)))) from
      funext hnorm, integral_const_mul,
    show (∫ x : ℝ²⁴, rexp (-(Real.pi * (t * (‖x‖ ^ 2))))) = (1 / t) ^ (12 : ℕ) from by
      simpa [mul_assoc, mul_left_comm, mul_comm] using
        integral_rexp_neg_pi_mul_sq_norm₂₄ t ht0]
  field_simp

lemma integrable_integral_norm_permI1Kernel (w : ℝ²⁴) :
    Integrable (fun t : ℝ ↦ ∫ x : ℝ²⁴, ‖permI1Kernel w (x, t)‖) μIoc01 := by
  obtain ⟨C₀, _, hC₀⟩ := exists_pos_norm_φ₂₄''_le
  have hmajor :
      Integrable (fun t : ℝ ↦ (C₀ : ℝ) * (1 / t ^ 2) * rexp (-(2 * π) / t)) μIoc01 := by
    simpa [μIoc01, IntegrableOn, mul_assoc, mul_left_comm, mul_comm] using
      ((show IntegrableOn (fun t : ℝ ↦ (1 / t ^ 2) * rexp (-(2 * π) / t)) (Ioc (0 : ℝ) 1) volume by
        simpa [div_eq_mul_inv] using
          integrableOn_one_div_sq_mul_exp_neg_div (c := (2 * π)) (by positivity)).const_mul C₀)
  refine Integrable.mono' hmajor (by
    simpa using ((permI1Kernel_measurable w).norm.prod_swap.integral_prod_right'
      (μ := μIoc01) (ν := (volume : Measure ℝ²⁴)))) ?_
  refine (ae_restrict_iff' measurableSet_Ioc).2 <| .of_forall fun t ht => ?_
  have ht0 : 0 < t := ht.1
  have him : ((I : ℂ) / t).im = t⁻¹ := by simp
  have hφ_bound : ‖φ₂₄'' ((I : ℂ) / t)‖ ≤ (C₀ : ℝ) * rexp (-(2 * π) / t) := by
    have h1 : (1 : ℝ) ≤ t⁻¹ := one_le_inv_iff₀.2 ⟨ht0, ht.2⟩
    have h2 : 1 / 2 < ((I : ℂ) / t).im := by rw [him]; linarith
    refine (hC₀ _ h2).trans (le_of_eq ?_)
    rw [him]; congr 1; ring_nf
  rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  simpa [mul_assoc, mul_left_comm, mul_comm] using
    (integral_norm_permI1Kernel_bound (w := w) (t := t) ht).trans
      (mul_le_mul_of_nonneg_right hφ_bound (by positivity))

/-- For $w \in \mathbb{R}^{24}$, the kernel `permI1Kernel w`,
$(x, t) \mapsto e^{-2\pi i \langle x, w\rangle}\, i\, \Phi_1'(\lVert x\rVert^2, -1 + i t)$, is
integrable for the product of Lebesgue measure on $\mathbb{R}^{24}$ and Lebesgue measure on
$\mathbb{R}$ restricted to $(0, 1]$ (`μIoc01`). Here
$\Phi_1'(r, z) = \varphi(-1/(z+1))\,(z+1)^{10}\,e^{\pi i r z}$ (`Φ₁'`), where $\varphi$ is the
kernel `φ₂₄` extended by $0$ outside $\mathbb{H}$. -/
public lemma integrable_perm_I₁_kernel (w : ℝ²⁴) :
    Integrable (permI1Kernel w) ((volume : Measure ℝ²⁴).prod μIoc01) :=
  (integrable_prod_iff' (μ := (volume : Measure ℝ²⁴)) (ν := μIoc01) (permI1Kernel_measurable w)).2
    ⟨(ae_restrict_iff' measurableSet_Ioc).2 <| .of_forall fun t ht => by
      have hz : 0 < (z₁line t).im := by simpa using z₁line_im_pos_Ioc (t := t) ht
      have hg : Integrable (fun x : ℝ²⁴ ↦ (I : ℂ) * Φ₁' (‖x‖ ^ 2) (z₁line t))
          (volume : Measure ℝ²⁴) := by
        refine ((integrable_gaussian_cexp_pi_mul_I_mul (V := ℝ²⁴) (z := z₁line t) hz).const_mul
          ((I : ℂ) * (φ₂₄'' (-1 / (z₁line t + 1)) * (z₁line t + 1) ^ 10))).congr
          (ae_of_all _ fun x => ?_)
        simp only [Φ₁']; ring
      simpa [permI1Kernel, mul_assoc] using hg.bdd_mul (c := (1 : ℝ))
        (by fun_prop : AEStronglyMeasurable (fun x : ℝ²⁴ ↦ cexp (↑(-2 * (π * ⟪x, w⟫)) * I)) volume)
        (.of_forall fun x ↦ (Complex.norm_exp_ofReal_mul_I (-2 * (π * ⟪x, w⟫))).le),
      integrable_integral_norm_permI1Kernel w⟩

/-- For $w \in \mathbb{R}^{24}$ and $t \in (0, 1]$, the integral over $x \in \mathbb{R}^{24}$ of
`permI1Kernel w (x, t)`
$= e^{-2\pi i \langle x, w\rangle}\, i\, \Phi_1'(\lVert x\rVert^2, -1 + i t)$ equals
$i\,\Phi_1^{\mathcal{F}}(\lVert w\rVert^2, -1 + i t)$, where
$\Phi_1^{\mathcal{F}}(r, z) = \varphi(-1/(z+1))\,(z+1)^{10}\,(i/z)^{12}\,e^{-\pi i r/z}$
(`Φ₁_fourier`) and $\varphi$ is the kernel `φ₂₄` extended by $0$ outside $\mathbb{H}$. -/
public lemma integral_permI1Kernel_x (w : ℝ²⁴) (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) 1) :
    (∫ x : ℝ²⁴, permI1Kernel w (x, t)) = (I : ℂ) * Φ₁_fourier (‖w‖ ^ 2) (z₁line t) := by
  let c : ℂ := (I : ℂ) * (φ₂₄'' (-1 / (z₁line t + 1)) * (z₁line t + 1) ^ 10)
  have hfactor : (fun x : ℝ²⁴ => permI1Kernel w (x, t)) = fun x : ℝ²⁴ =>
      c * (cexp (↑(-2 * (π * ⟪x, w⟫)) * I) *
        cexp ((π : ℂ) * I * ((‖x‖ ^ 2 : ℝ) : ℂ) * z₁line t)) := by
    funext x; dsimp [permI1Kernel, Φ₁', c]; ac_rfl
  calc
    (∫ x : ℝ²⁴, permI1Kernel w (x, t)) =
        c * ((((I : ℂ) / (z₁line t)) ^ (12 : ℕ)) *
          cexp ((π : ℂ) * I * (‖w‖ ^ 2 : ℝ) * (-1 / z₁line t))) := by
      simpa [hfactor] using
        (MeasureTheory.integral_const_mul c _).trans (congrArg (c * ·)
          (integral_phase_gaussian_pi_mul_I_mul_even (k := 12)
            (w := w) (z := z₁line t) (z₁line_im_pos_Ioc ht)))
    _ = (I : ℂ) * Φ₁_fourier (‖w‖ ^ 2) (z₁line t) := by
      simp only [c, Φ₁_fourier]; ring

/-- For $w \in \mathbb{R}^{24}$ and every real $t$, the integral over $x \in \mathbb{R}^{24}$ of
`permI2Kernel w (x, t)` $= e^{-2\pi i \langle x, w\rangle}\, \Phi_1'(\lVert x\rVert^2, -1 + t + i)$
equals $\Phi_1^{\mathcal{F}}(\lVert w\rVert^2, -1 + t + i)$, where
$\Phi_1^{\mathcal{F}}(r, z) = \varphi(-1/(z+1))\,(z+1)^{10}\,(i/z)^{12}\,e^{-\pi i r/z}$
(`Φ₁_fourier`) and $\varphi$ is the kernel `φ₂₄` extended by $0$ outside $\mathbb{H}$. -/
public lemma integral_permI2Kernel_x (w : ℝ²⁴) (t : ℝ) :
    (∫ x : ℝ²⁴, permI2Kernel w (x, t)) = Φ₁_fourier (‖w‖ ^ 2) (z₂line t) := by
  have hz : 0 < (z₂line t).im := by simp
  let c : ℂ := φ₂₄'' (-1 / (z₂line t + 1)) * (z₂line t + 1) ^ 10
  have hfactor : (fun x : ℝ²⁴ => permI2Kernel w (x, t)) = fun x : ℝ²⁴ =>
      c * (cexp (↑(-2 * (π * ⟪x, w⟫)) * I) *
        cexp ((π : ℂ) * I * ((‖x‖ ^ 2 : ℝ) : ℂ) * z₂line t)) := by
    funext x; dsimp [permI2Kernel, Φ₁', c]; ac_rfl
  calc
    (∫ x : ℝ²⁴, permI2Kernel w (x, t)) =
        c * ((((I : ℂ) / (z₂line t)) ^ (12 : ℕ)) *
          cexp ((π : ℂ) * I * (‖w‖ ^ 2 : ℝ) * (-1 / z₂line t))) := by
      simpa [hfactor] using
        (MeasureTheory.integral_const_mul c _).trans (congrArg (c * ·)
          (integral_phase_gaussian_pi_mul_I_mul_even (k := 12) (w := w) (z := z₂line t) hz))
    _ = Φ₁_fourier (‖w‖ ^ 2) (z₂line t) := by
      simp only [c, Φ₁_fourier]; ring

end

end a.Fourier

end MathlibExt.Geometry.SpherePacking.Dim24
