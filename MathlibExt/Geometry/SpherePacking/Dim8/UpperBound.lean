/-
Copyright (c) the Sphere-Packing-Lean contributors. The source file carries no
copyright line of its own; the project is licensed under the Apache License,
Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
-/
/-
Attribution and modification notice (Apache License 2.0, Section 4): this file is adapted
from
`SpherePacking/UpperBound.lean`
in thefundamentaltheor3m/Sphere-Packing-Lean
(https://github.com/thefundamentaltheor3m/Sphere-Packing-Lean) at commit
5df95c5124ba691f0d377dbe8a54d6972276b0ef.
Changes made: ported to Lean 4.36 and Mathlib fc4f59e5; moved the namespaces `MagicFunction` and
`SpherePacking` into `MathlibExt.Geometry.SpherePacking`; adapted the proofs to
the current Mathlib API and replaced helpers by Mathlib or ATLAS declarations;
then renamed, privatized and deduplicated declarations and cited the published sources by
statement number.
-/
module
public import MathlibExt.Geometry.SpherePacking.Periodic
public import MathlibExt.Geometry.SpherePacking.MagicFunction.Dim8.b.Schwartz
public import MathlibExt.Geometry.SpherePacking.MagicFunction.Dim8.a.SpecialValues
public import MathlibExt.Geometry.SpherePacking.MagicFunction.Dim8.g.IntegralLemmas
public import MathlibExt.Geometry.SpherePacking.ModularForms.Dim8.Basic
public import MathlibExt.NumberTheory.ModularForms.Quasimodular.Eisenstein
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import MathlibExt.NumberTheory.ModularForms.SlashGenerators.Generators
import MathlibExt.Analysis.Distribution.RadialSchwartzCutoff
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import MathlibExt.Geometry.SpherePacking.LinearProgrammingBound
import MathlibExt.Geometry.SpherePacking.MagicFunction.Dim8.a.Eigenfunction
import MathlibExt.Geometry.SpherePacking.MagicFunction.Dim8.b.Eigenfunction
import MathlibExt.Geometry.SpherePacking.MagicFunction.Measure
import MathlibExt.NumberTheory.ModularForms.Discriminant.Basic
import MathlibExt.Geometry.SpherePacking.MagicFunction.Dim8.b.PsiBounds
public import MathlibExt.Geometry.SpherePacking.MagicFunction.Dim8.g.Cancellation
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.ExpDecay
import MathlibExt.Geometry.SpherePacking.ModularForms.Dim8.Inequalities
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Cohn-Elkies sign conditions for the magic function `g`

Develops the integral representations of Viazovska's magic function `g` and its Fourier
transform, and establishes the Cohn-Elkies sign conditions
`g_nonpos_of_norm_sq_ge_two` and `fourier_g_nonneg`.

The scaled function `scaledMagic`, the real-valuedness lemmas `g_real` / `g_real_fourier`
and the main theorem itself live in
`MathlibExt.Geometry.SpherePacking.Dim8.MainTheorem`.

## Main statements

* `bRadial_eq_laplace_psiI_main`: [Via, Proposition 6].
* `aRadial_eq_another_integral_main`, `bRadial_eq_another_integral_main`: the representations of
  [Via, Propositions 3 and 7].
* `gRadial_eq_integral_A`, `fourier_g_eq_integral_B`: [Via, (62), (70)].
* `g_nonpos_of_norm_sq_ge_two`, `fourier_g_nonneg`: [Via, Theorem 3, (3) and (4)].

## References

* [Via] M. S. Viazovska, *The sphere packing problem in dimension 8*, Ann. of Math. (2) 185 (2017),
  no. 3, 991–1015, arXiv:1603.04246; equations and propositions are numbered as in the
  Annals version.
-/

open MathlibExt.ThetaConstants MathlibExt.Discriminant MathlibExt.SlashGenerators
  MathlibExt.ImaginaryAxis MathlibExt.QSeries MathlibExt.Quasimodular
  MathlibExt.SerreDerivative MathlibExt.RadialSchwartz
open MathlibExt.Geometry.SpherePacking.MagicFunction.b MathlibExt.Geometry.SpherePacking.Dim8
  Complex MathlibExt.RadialSchwartz

open EisensteinSeries (E2)
open ModularForm (E₄ E₆)

namespace MathlibExt.Geometry.SpherePacking.MagicFunction.g.CohnElkies

/--
For `u ≥ 0`, the radial profile `b'` from `MagicFunction.FourierEigenfunctions` agrees with the
real-integral definition `MagicFunction.b.RealIntegrals.b'`.

The prime `'` is part of the standard notation for this radial profile (it is not a derivative).
-/
private lemma b'_eq_realIntegrals_b' {u : ℝ} (hu : 0 ≤ u) :
    (MagicFunction.FourierEigenfunctions.b' : ℝ → ℂ) u = MagicFunction.b.RealIntegrals.b' u := by
  simp [MagicFunction.FourierEigenfunctions.b', MagicFunction.b.RealIntegrals.b',
    MagicFunction.b.SchwartzIntegrals.J₁'_apply_of_nonneg,
    MagicFunction.b.SchwartzIntegrals.J₂'_apply_of_nonneg,
    MagicFunction.b.SchwartzIntegrals.J₃'_apply_of_nonneg,
    MagicFunction.b.SchwartzIntegrals.J₄'_apply_of_nonneg,
    MagicFunction.b.SchwartzIntegrals.J₅'_apply_of_nonneg,
    MagicFunction.b.SchwartzIntegrals.J₆'_apply_of_nonneg, hu]

end MathlibExt.Geometry.SpherePacking.MagicFunction.g.CohnElkies

namespace MathlibExt.Geometry.SpherePacking.MagicFunction.g.CohnElkies.IntegralReps

noncomputable section

open scoped BigOperators Topology UpperHalfPlane intervalIntegral
open MeasureTheory Real Complex Filter
open MathlibExt.Geometry.SpherePacking.MagicFunction.FourierEigenfunctions
  MathlibExt.Geometry.SpherePacking.MagicFunction.Parametrisations
  MathlibExt.Geometry.SpherePacking.MagicFunction.g.CohnElkies.Trig
open MathlibExt.Geometry.SpherePacking.MagicFunction.b.Fourier (Ψ₁' differentiableOn_Ψ₁'_upper)

/-- The Laplace integrand appearing in the representation of the radial profile `b'`. -/
private def bLaplaceIntegrand (u t : ℝ) : ℂ :=
  ψI' ((Complex.I : ℂ) * (t : ℂ)) * Real.exp (-π * u * t)

lemma ψI_apply_eq_factor (z : ℍ) :
    ψI z = (1 / 2 : ℂ) * (H₄ z ^ (3 : ℕ) *
      (2 * H₄ z ^ (2 : ℕ) + 5 * H₄ z * H₂ z + 5 * H₂ z ^ (2 : ℕ))) / (Δ z) := by
  refine eq_div_of_mul_eq (ModularForm.discriminant_ne_zero z) ?_
  rw [show ψI z = (128 : ℂ) * ((H₃ z + H₄ z) / (H₂ z) ^ (2 : ℕ)) +
        (128 : ℂ) * ((H₄ z - H₂ z) / (H₃ z) ^ (2 : ℕ)) by
      simpa [Pi.smul_apply, nsmul_eq_mul] using congrArg (fun f : ℍ → ℂ => f z) ψI_eq,
    show (Δ z : ℂ) = ((H₂ z) * (H₃ z) * (H₄ z)) ^ 2 / (256 : ℂ) by
      simpa using discriminant_eq_H₂_H₃_H₄ z]
  field_simp [H₂_ne_zero z, H₃_ne_zero z, H₄_ne_zero z]
  simp [show H₃ z = H₂ z + H₄ z by
    simpa using congrArg (fun f : ℍ → ℂ => f z) jacobi_identity.symm]; ring

/-- Exponential growth bound for `ψI` on vertical rays in the upper half-plane. -/
private lemma exists_ψI_bound_exp :
    ∃ C A : ℝ, 0 < C ∧ ∀ z : ℍ, A ≤ z.im → ‖ψI z‖ ≤ C * Real.exp (2 * π * z.im) := by
  let num : ℍ → ℂ := fun z : ℍ =>
    (1 / 2 : ℂ) * (H₄ z ^ (3 : ℕ) *
      (2 * H₄ z ^ (2 : ℕ) + 5 * H₄ z * H₂ z + 5 * H₂ z ^ (2 : ℕ)))
  have hH2 : Tendsto H₂ UpperHalfPlane.atImInfty (𝓝 (0 : ℂ)) := H₂_tendsto_atImInfty
  have hH4 : Tendsto H₄ UpperHalfPlane.atImInfty (𝓝 (1 : ℂ)) := H₄_tendsto_atImInfty
  have hnum : Tendsto num UpperHalfPlane.atImInfty (𝓝 (1 : ℂ)) := by
    simpa [num, show ((1 / 2 : ℂ) * ((1 : ℂ) ^ (3 : ℕ) * (2 : ℂ))) = (1 : ℂ) from by norm_num] using
      (tendsto_const_nhds (x := (1 / 2 : ℂ)) (f := UpperHalfPlane.atImInfty)).mul (show Tendsto
            (fun z : ℍ => H₄ z ^ (3 : ℕ) *
              (2 * H₄ z ^ (2 : ℕ) + 5 * H₄ z * H₂ z + 5 * H₂ z ^ (2 : ℕ)))
            UpperHalfPlane.atImInfty (𝓝 ((1 : ℂ) ^ (3 : ℕ) * (2 : ℂ))) by
        simpa [mul_add, add_assoc, add_left_comm, add_comm, mul_assoc, mul_left_comm, mul_comm]
          using (hH4.pow 3).mul (show Tendsto
              (fun z : ℍ => (2 : ℂ) * H₄ z ^ (2 : ℕ) + (5 : ℂ) * (H₄ z * H₂ z) +
                (5 : ℂ) * H₂ z ^ (2 : ℕ)) UpperHalfPlane.atImInfty (𝓝 (2 : ℂ)) by
            simpa [mul_add, add_assoc, add_left_comm, add_comm] using
              (tendsto_const_nhds.mul (hH4.pow 2)).add
                ((tendsto_const_nhds.mul (hH4.mul hH2)).add (tendsto_const_nhds.mul (hH2.pow 2)))))
  have hEvNum : ∀ᶠ z in UpperHalfPlane.atImInfty, ‖num z‖ ≤ (2 : ℝ) := by
    filter_upwards [hnum.eventually (Metric.ball_mem_nhds (1 : ℂ) (by norm_num : (0 : ℝ) < 1))]
      with z hz
    nlinarith [show ‖(1 : ℂ)‖ = (1 : ℝ) by simp,
      (by simpa [Metric.mem_ball, dist_eq_norm] using hz : ‖num z - (1 : ℂ)‖ < 1),
      (by simpa [sub_add_cancel] using norm_add_le (num z - (1 : ℂ)) (1 : ℂ) :
        ‖num z‖ ≤ ‖num z - (1 : ℂ)‖ + ‖(1 : ℂ)‖)]
  rcases (UpperHalfPlane.atImInfty_mem _).1 (Filter.eventually_iff.1 hEvNum) with ⟨A0, hA0⟩
  rcases exists_inv_Delta_bound_exp with ⟨CΔ, AΔ, hCΔ, hΔ⟩
  refine ⟨2 * CΔ, max A0 AΔ, by positivity, fun z hz => ?_⟩
  calc ‖ψI z‖ = ‖num z‖ * ‖(Δ z)⁻¹‖ := by simp [num, ψI_apply_eq_factor, div_eq_mul_inv]
    _ ≤ (2 * CΔ) * Real.exp (2 * π * z.im) := by
        have := mul_le_mul (hA0 z (le_trans (le_max_left _ _) hz))
          (hΔ z (le_trans (le_max_right _ _) hz)) (by positivity) (by positivity); linarith

/-- Continuity of the Laplace integrand `bLaplaceIntegrand u` on `(0, ∞)`. -/
private lemma continuousOn_bLaplaceIntegrand (u : ℝ) :
    ContinuousOn (fun t : ℝ => bLaplaceIntegrand u t) (Set.Ioi (0 : ℝ)) := fun t ht0 => by
  have hψIcomp :
      ContinuousAt (fun s : ℝ => ψI (UpperHalfPlane.ofComplex ((Complex.I : ℂ) * (s : ℂ)))) t :=
    ContinuousAt.comp MagicFunction.b.PsiBounds.continuous_ψI.continuousAt
      (ContinuousAt.comp (UpperHalfPlane.contMDiffAt_ofComplex (n := ⊤) (by simpa using ht0 :
        0 < (((Complex.I : ℂ) * (t : ℂ) : ℂ)).im)).continuousAt
        (by fun_prop : ContinuousAt (fun s : ℝ => (Complex.I : ℂ) * (s : ℂ)) t))
  refine ((show ContinuousAt
      (fun s : ℝ => (ψI (UpperHalfPlane.ofComplex ((Complex.I : ℂ) * (s : ℂ)))) *
          (Real.exp (-π * u * s) : ℂ)) t by
    simpa [mul_assoc] using hψIcomp.fun_mul (by fun_prop :
      ContinuousAt (fun s : ℝ => (Real.exp (-π * u * s) : ℂ)) t)).congr_of_eventuallyEq ?_
    ).continuousWithinAt
  filter_upwards [lt_mem_nhds ht0] with s hs
  have hsIm : 0 < (((Complex.I : ℂ) * (s : ℂ) : ℂ)).im := by simpa using hs
  simp [bLaplaceIntegrand, ψI', UpperHalfPlane.ofComplex_apply_of_im_pos hsIm, hs]

/-- Integrability of `bLaplaceIntegrand u` on `(0, 1]` for `u ≥ 0`. Uses the `S`-slash-action of
`ψS` to reduce the bound near `0` to the exponential decay of `ψS` at infinity. -/
private lemma bLaplaceIntegrand_integrable_Ioc_zero_one {u : ℝ} (hu0 : 0 ≤ u) :
    IntegrableOn (fun t : ℝ => bLaplaceIntegrand u t) (Set.Ioc (0 : ℝ) 1) := by
  obtain ⟨Cψ, hCψ⟩ :=
    MagicFunction.b.PsiBounds.PsiExpBounds.exists_bound_norm_ψS_resToImagAxis_exp_Ici_one
  let Cψ0 : ℝ := max Cψ 0
  have hψS_bound (s : ℝ) (hs : 1 ≤ s) :
      ‖ψS.resToImagAxis s‖ ≤ Cψ0 * Real.exp (-π * s) :=
    (hCψ s hs).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  refine IntegrableOn.of_bound measure_Ioc_lt_top
    (((continuousOn_bLaplaceIntegrand u).mono Set.Ioc_subset_Ioi_self).aestronglyMeasurable
      measurableSet_Ioc) Cψ0 ?_
  refine ae_restrict_of_forall_mem measurableSet_Ioc fun t ht => ?_
  have ht0 : 0 < t := ht.1
  have ht' : 1 ≤ (1 / t : ℝ) := by simpa [one_div] using (one_le_div ht0).2 ht.2
  have hψS' : ‖ψS.resToImagAxis (1 / t : ℝ)‖ ≤ Cψ0 := by
    simpa using (hψS_bound (1 / t : ℝ) ht').trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_one_iff.2 (by nlinarith [Real.pi_pos, le_of_lt (one_div_pos.2 ht0)])
        : Real.exp (-π * (1 / t : ℝ)) ≤ 1) (le_max_right _ _))
  have hψI : ‖ψI' ((Complex.I : ℂ) * (t : ℂ))‖ ≤ Cψ0 := by
    rw [show ψI' ((Complex.I : ℂ) * (t : ℂ)) = ψI.resToImagAxis t by
          simp [ψI', Function.resToImagAxis, ht0],
        show ψI.resToImagAxis t = (-(t ^ (2 : ℕ)) : ℂ) * ψS.resToImagAxis (1 / t) by
          simpa [zpow_two, pow_two, ψS_slash_S] using
            ImaginaryAxis.resToImagAxis_slash_S (F := ψS) (k := (-2 : ℤ)) (t := t) ht0]
    calc ‖(-(t ^ (2 : ℕ)) : ℂ) * ψS.resToImagAxis (1 / t)‖
          = (t ^ (2 : ℕ)) * ‖ψS.resToImagAxis (1 / t)‖ := by simp
      _ ≤ 1 * Cψ0 := mul_le_mul (by simpa using pow_le_one₀ (n := 2) ht0.le ht.2) hψS'
        (norm_nonneg _) zero_le_one
      _ = Cψ0 := one_mul _
  calc ‖bLaplaceIntegrand u t‖
        = ‖ψI' ((Complex.I : ℂ) * (t : ℂ))‖ * ‖(Real.exp (-π * u * t) : ℂ)‖ := by
          simp [bLaplaceIntegrand]
    _ ≤ ‖ψI' ((Complex.I : ℂ) * (t : ℂ))‖ * 1 := mul_le_mul_of_nonneg_left (by
          rw [show ‖(Real.exp (-π * u * t) : ℂ)‖ = Real.exp (-π * u * t) by
            simpa [Complex.ofReal_exp] using Complex.norm_exp_ofReal (-π * u * t)]
          exact Real.exp_le_one_iff.2 (by nlinarith [Real.pi_pos, mul_nonneg hu0 ht0.le]))
          (norm_nonneg _)
    _ ≤ Cψ0 := by simpa using hψI

/-- Integrability of `bLaplaceIntegrand u` on `(A, ∞)` whenever `AI ≤ A` and `ψI` enjoys the
exponential growth bound `‖ψI z‖ ≤ CI * exp(2π z.im)` for `z.im ≥ AI`. -/
private lemma bLaplaceIntegrand_integrable_Ioi_of_ψI_bound {u : ℝ} (hu : 2 < u)
    {CI AI A : ℝ} (hCI : 0 < CI)
    (hI : ∀ z : ℍ, AI ≤ z.im → ‖ψI z‖ ≤ CI * Real.exp (2 * π * z.im))
    (hA0 : 0 < A) (hAAI : AI ≤ A) :
    IntegrableOn (fun t : ℝ => bLaplaceIntegrand u t) (Set.Ioi A) := by
  have hmeas : AEStronglyMeasurable (fun t : ℝ => bLaplaceIntegrand u t)
        (volume.restrict (Set.Ioi A)) :=
    ((continuousOn_bLaplaceIntegrand u).mono fun t ht =>
      lt_trans hA0 ht).aestronglyMeasurable measurableSet_Ioi
  have hdom :
      ∀ᵐ t ∂(volume.restrict (Set.Ioi A)),
        ‖bLaplaceIntegrand u t‖ ≤ ‖(CI : ℂ) * (Real.exp (-(π * (u - 2)) * t) : ℂ)‖ := by
    refine ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_
    have ht0 : 0 < t := lt_trans hA0 ht
    have htIm : 0 < (((Complex.I : ℂ) * (t : ℂ) : ℂ)).im := by simpa using ht0
    calc ‖bLaplaceIntegrand u t‖
          = ‖ψI' ((Complex.I : ℂ) * (t : ℂ))‖ * ‖(Real.exp (-π * u * t) : ℂ)‖ := by
            simp [bLaplaceIntegrand]
      _ = ‖ψI' ((Complex.I : ℂ) * (t : ℂ))‖ * Real.exp (-π * u * t) := by
            rw [show ‖(Real.exp (-π * u * t) : ℂ)‖ = Real.exp (-π * u * t) by
              simpa [Complex.ofReal_exp] using Complex.norm_exp_ofReal (-π * u * t)]
      _ ≤ (CI * Real.exp (2 * π * t)) * Real.exp (-π * u * t) :=
            mul_le_mul_of_nonneg_right (by
              simpa [show ψI' ((Complex.I : ℂ) * (t : ℂ)) =
                  ψI (⟨(Complex.I : ℂ) * (t : ℂ), htIm⟩ : ℍ) from by simp [ψI', ht0],
                UpperHalfPlane.im] using
                hI (⟨(Complex.I : ℂ) * (t : ℂ), htIm⟩ : ℍ)
                  (by simpa [UpperHalfPlane.im] using hAAI.trans ht.le))
              (Real.exp_pos _).le
      _ = CI * Real.exp (-(π * (u - 2)) * t) := by
            simpa [mul_assoc] using congrArg (fun x : ℝ => CI * x)
              (MagicFunction.g.CohnElkies.exp_two_pi_mul_mul_exp_neg_pi_mul u t)
      _ = ‖(CI : ℂ) * (Real.exp (-(π * (u - 2)) * t) : ℂ)‖ := by
            rw [norm_mul, show ‖(CI : ℂ)‖ = CI from by simp [abs_of_nonneg hCI.le],
              show ‖(Real.exp (-(π * (u - 2)) * t) : ℂ)‖ = Real.exp (-(π * (u - 2)) * t) from by
                simpa [Complex.ofReal_exp] using Complex.norm_exp_ofReal (-(π * (u - 2)) * t)]
  exact MeasureTheory.Integrable.mono (μ := volume.restrict (Set.Ioi A))
    (by simpa [IntegrableOn] using
      (show IntegrableOn (fun t : ℝ => Real.exp (-(π * (u - 2)) * t)) (Set.Ioi A) by
        simpa [mul_assoc] using exp_neg_integrableOn_Ioi (a := A) (b := π * (u - 2))
          (mul_pos Real.pi_pos (sub_pos.2 hu))).ofReal.const_mul (CI : ℂ))
    hmeas hdom

/-- Convergence of the Laplace integral defining `b'` (integrability on `(0, ∞)` for `u > 2`). -/
private lemma bLaplaceIntegral_convergent {u : ℝ} (hu : 2 < u) :
    IntegrableOn (fun t : ℝ => bLaplaceIntegrand u t) (Set.Ioi (0 : ℝ)) := by
  obtain ⟨CI, AI, hCI, hI⟩ := exists_ψI_bound_exp
  set A : ℝ := max AI 1
  have hA1 : (1 : ℝ) ≤ A := le_max_right _ _
  have hint_mid : IntegrableOn (fun t : ℝ => bLaplaceIntegrand u t) (Set.Ioc (1 : ℝ) A) :=
    (((continuousOn_bLaplaceIntegrand u).mono fun t (ht : t ∈ Set.Icc 1 A) =>
      lt_of_lt_of_le zero_lt_one (Set.mem_Icc.1 ht).1).integrableOn_Icc).mono_set
        Set.Ioc_subset_Icc_self
  rw [show Set.Ioi (0 : ℝ) = Set.Ioc (0 : ℝ) 1 ∪ Set.Ioi (1 : ℝ) from by norm_num,
    show Set.Ioi (1 : ℝ) = Set.Ioc (1 : ℝ) A ∪ Set.Ioi A from (Set.Ioc_union_Ioi_eq_Ioi hA1).symm]
  exact (bLaplaceIntegrand_integrable_Ioc_zero_one (by linarith)).union (hint_mid.union
    (bLaplaceIntegrand_integrable_Ioi_of_ψI_bound (u := u) hu hCI hI
      (lt_of_lt_of_le zero_lt_one hA1) (le_max_left _ _)))

/-! ## Contour integrands -/

/-- Exponential weight `exp(π i u z)` used in the contour integrands for `b'`. -/
private def bContourWeight (u : ℝ) (z : ℂ) : ℂ :=
  cexp (π * (Complex.I : ℂ) * (u : ℂ) * z)

/-- Multiplicativity of `bContourWeight` with respect to addition. -/
private lemma bContourWeight_add (u : ℝ) (z w : ℂ) :
    bContourWeight u (z + w) = bContourWeight u z * bContourWeight u w := by
  simp [bContourWeight, mul_add, Complex.exp_add, mul_assoc]

/-- Contour integrand for the `ψI'` term (with a minus sign). -/
private def bContourIntegrandI (u : ℝ) (z : ℂ) : ℂ :=
  -(ψI' z * bContourWeight u z)

/-- Contour integrand for the `ψS'` term. -/
private def bContourIntegrandS (u : ℝ) (z : ℂ) : ℂ :=
  ψS' z * bContourWeight u z

/-- Evaluate `bContourWeight` on the imaginary axis: `bContourWeight u (I * t) = exp(-π u t)`. -/
private lemma bContourWeight_mul_I (u t : ℝ) :
    bContourWeight u ((Complex.I : ℂ) * (t : ℂ)) = (Real.exp (-π * u * t) : ℂ) := by
  simp [bContourWeight, show (π : ℂ) * (Complex.I : ℂ) * (u : ℂ) * ((Complex.I : ℂ) * (t : ℂ)) =
    (-(π : ℂ) * (u : ℂ) * (t : ℂ)) by ring_nf; simp [pow_two, Complex.I_mul_I]]

/-- Translate `ψT'` into `ψI'` by adding `1` in the upper half-plane. -/
private lemma ψT'_eq_ψI'_add_one (z : ℂ) (hz : 0 < z.im) :
    ψT' z = ψI' (z + (1 : ℂ)) := by
  simp [ψT', ψI', hz, ψT, modular_slash_T_apply,
    show ((1 : ℝ) +ᵥ ⟨z, hz⟩ : ℍ) = ⟨z + (1 : ℂ), by simpa using hz⟩ by ext1; simp; ring_nf]

/-- Specialize `ψT'_eq_ψI'_add_one` at `z = -1 + I * t`. -/
private lemma ψT'_neg_one_add_I_mul (t : ℝ) (ht : 0 < t) :
    ψT' ((-1 : ℂ) + (Complex.I : ℂ) * (t : ℂ)) = ψI' ((Complex.I : ℂ) * (t : ℂ)) := by
  simpa [add_assoc, mul_assoc] using
    (ψT'_eq_ψI'_add_one (z := (-1 : ℂ) + (Complex.I : ℂ) * (t : ℂ)) (by simpa [mul_assoc] using ht))

/-- Specialize `ψT'_eq_ψI'_add_one` at `z = 1 + I * t`. -/
private lemma ψT'_one_add_I_mul (t : ℝ) (ht : 0 < t) :
    ψT' ((1 : ℂ) + (Complex.I : ℂ) * (t : ℂ)) = ψI' ((Complex.I : ℂ) * (t : ℂ)) := by
  have hz0 : 0 < (((Complex.I : ℂ) * (t : ℂ)) : ℂ).im := by simpa using ht
  have hz1 : 0 < (((1 : ℂ) + (Complex.I : ℂ) * (t : ℂ)) : ℂ).im := by simpa [mul_assoc] using ht
  have htrans :
      ((1 : ℝ) +ᵥ ⟨(Complex.I : ℂ) * (t : ℂ), hz0⟩ : ℍ) =
        ⟨(1 : ℂ) + (Complex.I : ℂ) * (t : ℂ), hz1⟩ := by ext1; simp
  simpa [ψT', ψI', ht, modular_slash_T_apply, htrans] using
    congrArg (fun F : ℍ → ℂ => F ⟨(Complex.I : ℂ) * (t : ℂ), hz0⟩) ψT_slash_T

/-- The integrand `Ψ₁' u z = ψT' z * exp (π i u z)` of `J₁'` and `J₂'`, written with
`bContourWeight`. -/
private lemma Ψ₁'_eq_mul_bContourWeight (u : ℝ) (z : ℂ) : Ψ₁' u z = ψT' z * bContourWeight u z :=
  rfl

private lemma continuousOn_Ψ₁' (u : ℝ) : ContinuousOn (Ψ₁' u) {z : ℂ | 0 < z.im} :=
  (differentiableOn_Ψ₁'_upper u).continuousOn

/-! ## Laplace representation -/

private lemma setIntegral_Ioi0_eq_add_Ioc_Ioi {f : ℝ → ℂ}
    (hf : IntegrableOn f (Set.Ioi (0 : ℝ)) (μ := (volume : Measure ℝ))) :
    (∫ t in Set.Ioi (0 : ℝ), f t) =
      (∫ t in Set.Ioc (0 : ℝ) 1, f t) + (∫ t in Set.Ioi (1 : ℝ), f t) := by
  simpa [Set.Ioc_union_Ioi_eq_Ioi zero_le_one] using MeasureTheory.setIntegral_union
    (μ := (volume : Measure ℝ)) (f := f) Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
    (hf.mono_set fun _ ht ↦ ht.1) (hf.mono_set (Set.Ioi_subset_Ioi zero_le_one))

/-- The closed strip `[0,1] × [1, ∞)` lies in the open upper half-plane. -/
private lemma laplacePsiI_strip0_subset :
    (Set.uIcc (0 : ℝ) 1 ×ℂ Set.Ici (1 : ℝ)) ⊆ {z : ℂ | 0 < z.im} :=
  fun _ hz => lt_of_lt_of_le zero_lt_one (by simpa using hz.2)

/-- Integrability of `bContourIntegrandI` on `(0, ∞)` along the imaginary axis. -/
private lemma laplacePsiI_intI {u : ℝ} (hu : 2 < u) :
    IntegrableOn (fun t : ℝ => bContourIntegrandI u (I * (t : ℂ))) (Set.Ioi (0 : ℝ)) := by
  have hneg : IntegrableOn (fun t : ℝ => -bLaplaceIntegrand u t) (Set.Ioi (0 : ℝ)) :=
    (bLaplaceIntegral_convergent (u := u) hu).neg
  simpa [bContourIntegrandI, bContourWeight_mul_I, bLaplaceIntegrand, mul_assoc] using hneg

/-- Integrability of `Ψ₁'` on `(1, ∞)` along the imaginary axis. -/
private lemma laplacePsiI_intT_center {u : ℝ} (hu : 2 < u) :
    IntegrableOn (fun t : ℝ => Ψ₁' u (I * (t : ℂ))) (Set.Ioi (1 : ℝ)) := by
  rcases exists_ψI_bound_exp with ⟨Cψ, Aψ, _, hψbd⟩
  let A : ℝ := max 1 Aψ; let f : ℝ → ℂ := fun t : ℝ => Ψ₁' u (I * (t : ℂ))
  have hmaps_Ioi (S : Set ℝ) (hS : ∀ t ∈ S, 0 < t) :
      Set.MapsTo (fun t : ℝ => I * (t : ℂ)) S {z : ℂ | 0 < z.im} :=
    fun t ht => by simpa using hS t ht
  have hdom : ∀ t : ℝ, t ∈ Set.Ioi A →
      ‖f t‖ ≤ Cψ * Real.exp (-(π * (u - 2)) * t) := fun t ht => by
    have ht0 : 0 < t := lt_of_lt_of_le (by norm_num) ((le_max_left 1 Aψ).trans ht.le)
    have hzI : 0 < ((I * (t : ℂ) + (1 : ℂ)).im) := by simpa [add_assoc, mul_assoc] using ht0
    rw [show ‖f t‖ = ‖ψT' (I * (t : ℂ))‖ * Real.exp (-π * u * t) by
          simp [f, Ψ₁'_eq_mul_bContourWeight, bContourWeight_mul_I, mul_assoc,
            -Complex.ofReal_exp, Complex.norm_real, abs_of_nonneg (Real.exp_pos _).le],
      ← MagicFunction.g.CohnElkies.exp_two_pi_mul_mul_exp_neg_pi_mul, ← mul_assoc,
      show ψT' (I * (t : ℂ)) = ψI ⟨I * (t : ℂ) + (1 : ℂ), hzI⟩ by
        rw [show ψT' ((Complex.I : ℂ) * (t : ℂ)) =
            ψI' (((Complex.I : ℂ) * (t : ℂ)) + (1 : ℂ)) by
          simpa [add_assoc] using
            (ψT'_eq_ψI'_add_one (z := (Complex.I : ℂ) * (t : ℂ)) (by simpa using ht0))]
        simp [ψI', ht0]]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    simpa [UpperHalfPlane.im, add_assoc, mul_assoc] using hψbd _ (by
      simpa [UpperHalfPlane.im, add_assoc, mul_assoc] using
        (le_max_right 1 Aψ).trans ht.le :
      Aψ ≤ UpperHalfPlane.im ⟨I * (t : ℂ) + (1 : ℂ), hzI⟩)
  rw [show Set.Ioi (1 : ℝ) = Set.Ioc (1 : ℝ) A ∪ Set.Ioi A from
    (Set.Ioc_union_Ioi_eq_Ioi (a := (1 : ℝ)) (b := A) (le_max_left 1 Aψ)).symm]
  refine (((continuousOn_Ψ₁' u).comp (by fun_prop)
      (hmaps_Ioi (Set.Icc 1 A) fun _ ht =>
        lt_of_lt_of_le (by norm_num) (Set.mem_Icc.1 ht).1)).integrableOn_compact
        isCompact_Icc |>.mono_set Set.Ioc_subset_Icc_self).union (by
    simpa [MeasureTheory.IntegrableOn] using
      (show Integrable (fun t : ℝ => Cψ * Real.exp (-(π * (u - 2)) * t))
        (volume.restrict (Set.Ioi A)) by
        simpa [MeasureTheory.IntegrableOn, mul_assoc] using
          (exp_neg_integrableOn_Ioi (a := A) (b := π * (u - 2))
            (mul_pos Real.pi_pos (sub_pos.2 hu))).const_mul Cψ).mono'
        (((continuousOn_Ψ₁' u).comp (by fun_prop)
          (hmaps_Ioi (Set.Ioi A) fun _ ht =>
            lt_of_lt_of_le (by positivity) (Set.mem_Ioi.1 ht).le)).aestronglyMeasurable
          measurableSet_Ioi)
        (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => by simpa using hdom t ht))

/-- Integrability of `Ψ₁'` along the shifted ray `a + I·t` on `(1, ∞)`. -/
private lemma laplacePsiI_intT_shift {u : ℝ} (hu : 2 < u) (a : ℂ)
    (hψ : ∀ t : ℝ, 0 < t → ψT' (a + I * (t : ℂ)) = ψI' (I * (t : ℂ))) :
    IntegrableOn (fun t : ℝ => Ψ₁' u (a + I * (t : ℂ))) (Set.Ioi (1 : ℝ)) := by
  refine (show IntegrableOn (fun t : ℝ =>
      (-bContourIntegrandI u (I * (t : ℂ))) * bContourWeight u a) (Set.Ioi (1 : ℝ)) by
    simpa [mul_assoc, IntegrableOn] using
      (((laplacePsiI_intI hu).mono_set (Set.Ioi_subset_Ioi zero_le_one)).neg.mul_const
        (bContourWeight u a))).congr_fun (fun t ht => ?_) measurableSet_Ioi
  simp [Ψ₁'_eq_mul_bContourWeight, bContourIntegrandI, hψ t (lt_trans (by norm_num) ht),
    bContourWeight_add, mul_comm, mul_left_comm]

/-- Decay of `‖Ψ₁' u z‖` to zero as `Im z → ∞`. -/
private lemma laplacePsiI_tendstoT {u : ℝ} (hu : 2 < u) :
    ∀ ε > 0, ∃ M : ℝ, ∀ z : ℂ, M ≤ z.im → ‖Ψ₁' u z‖ < ε := by
  rcases exists_ψI_bound_exp with ⟨Cψ, Aψ, _, hψbd⟩
  intro ε hε
  have htend : Tendsto (fun y : ℝ => Cψ * Real.exp (-((π * (u - 2)) * y))) atTop (𝓝 (0 : ℝ)) := by
    simpa [mul_assoc] using tendsto_const_nhds.mul
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (by simpa [mul_assoc, mul_comm, mul_left_comm] using
          tendsto_id.const_mul_atTop (mul_pos Real.pi_pos (sub_pos.2 hu))))
  rcases Filter.eventually_atTop.1 (htend.eventually (Iio_mem_nhds hε)) with ⟨Mε, hMε⟩
  refine ⟨max (max 1 Aψ) Mε, fun z hzM => ?_⟩
  have hzpos : 0 < z.im := lt_of_lt_of_le zero_lt_one
    (((le_max_left 1 Aψ).trans (le_max_left _ _) : (1 : ℝ) ≤ _).trans hzM)
  have hzI : 0 < (z + (1 : ℂ)).im := by simpa using hzpos
  rw [show ‖Ψ₁' u z‖ = ‖ψT' z‖ * ‖bContourWeight u z‖ by
        simp [Ψ₁'_eq_mul_bContourWeight], ψT'_eq_ψI'_add_one z hzpos,
      show ψI' (z + (1 : ℂ)) = ψI ⟨z + (1 : ℂ), hzI⟩ by simp [ψI', hzpos],
      show ‖bContourWeight u z‖ = Real.exp (-π * u * z.im) by
        simp [bContourWeight, Complex.norm_exp]]
  refine lt_of_le_of_lt ?_ (hMε z.im ((le_max_right _ _).trans hzM))
  refine (mul_le_mul_of_nonneg_right (show
    ‖ψI (⟨z + (1 : ℂ), hzI⟩ : ℍ)‖ ≤ Cψ * Real.exp (2 * π * z.im) by
    simpa [UpperHalfPlane.im, add_assoc] using hψbd _ (by
      simpa [UpperHalfPlane.im, add_assoc] using
        (((le_max_right 1 Aψ).trans (le_max_left _ _)).trans hzM : Aψ ≤ z.im) :
      Aψ ≤ UpperHalfPlane.im (⟨z + (1 : ℂ), hzI⟩ : ℍ))) (Real.exp_pos _).le).trans
    (le_of_eq (by rw [mul_assoc, ← Real.exp_add]; ring_nf))

/-- The left rectangle contour integral vanishes: the boundary integral of `Ψ₁'`
on the rectangle with left side `x = -1`. -/
private lemma laplacePsiI_rectLeft {u : ℝ} (hu : 2 < u) :
    (∫ (x : ℝ) in (0 : ℝ)..1,
          Ψ₁' u ((x : ℂ) + (1 : ℂ) * Complex.I - 1)) +
        (I • ∫ (t : ℝ) in Set.Ioi (1 : ℝ), Ψ₁' u (I * (t : ℂ))) -
      (I • ∫ (t : ℝ) in Set.Ioi (1 : ℝ),
            Ψ₁' u ((-1 : ℂ) + I * (t : ℂ))) = 0 := by
  let f : ℂ → ℂ := fun z : ℂ => Ψ₁' u (z - 1)
  simpa [min_eq_left zero_le_one, max_eq_right zero_le_one, f, sub_eq_add_neg, add_assoc,
    add_left_comm, add_comm, mul_assoc, mul_comm, mul_left_comm] using
    integral_boundary_open_rect_eq_zero_of_differentiable_on_off_countable_of_integrable_on
      (y := (1 : ℝ)) (f := f) (x₁ := (0 : ℝ)) (x₂ := (1 : ℝ))
      ((continuousOn_Ψ₁' u).comp
        (continuousOn_id.sub continuousOn_const) fun z hz => by
          simpa [sub_eq_add_neg] using laplacePsiI_strip0_subset
            (by simpa [Set.uIcc_of_le zero_le_one] using hz))
      (s := (∅ : Set ℂ)) (by simp) (fun z hz => by
        have hzpos' : 0 < (z - 1).im := by
          simpa [sub_eq_add_neg] using lt_trans zero_lt_one ((Set.mem_Ioi).1 hz.1.2)
        simpa [f, Function.comp_def] using ((differentiableOn_Ψ₁'_upper u (z - 1)
          hzpos').differentiableAt (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds hzpos')).comp
          z (by fun_prop : DifferentiableAt ℂ (fun z : ℂ => z - 1) z))
      (by simpa [f, sub_eq_add_neg, add_assoc, add_left_comm, add_comm, mul_assoc, mul_comm,
          mul_left_comm] using laplacePsiI_intT_shift hu (-1 : ℂ) fun t ht0 ↦
            by simpa [add_assoc] using ψT'_neg_one_add_I_mul (t := t) ht0)
      (by simpa [f, sub_eq_add_neg, add_assoc, add_left_comm, add_comm, mul_assoc, mul_comm,
          mul_left_comm] using laplacePsiI_intT_center hu)
      (fun ε hε => let ⟨M, hM⟩ := laplacePsiI_tendstoT hu ε hε
        ⟨M, fun z hz => by simpa [f] using hM (z - 1) (by simpa [sub_eq_add_neg] using hz)⟩)

/-- The right rectangle contour integral vanishes: the boundary integral of `Ψ₁'`
on the rectangle with right side `x = 1`. -/
private lemma laplacePsiI_rectRight {u : ℝ} (hu : 2 < u) :
    (∫ (x : ℝ) in (1 : ℝ)..0, Ψ₁' u ((x : ℂ) + (1 : ℂ) * Complex.I)) +
        (I • ∫ (t : ℝ) in Set.Ioi (1 : ℝ), Ψ₁' u (I * (t : ℂ))) -
          (I • ∫ (t : ℝ) in Set.Ioi (1 : ℝ),
            Ψ₁' u ((1 : ℂ) + I * (t : ℂ))) = 0 := by
  simpa [min_eq_right zero_le_one, max_eq_left zero_le_one, mul_assoc, mul_comm, mul_left_comm,
    add_assoc, add_left_comm, add_comm] using
    integral_boundary_open_rect_eq_zero_of_differentiable_on_off_countable_of_integrable_on
      (y := (1 : ℝ)) (f := Ψ₁' u) (x₁ := (1 : ℝ)) (x₂ := (0 : ℝ))
      (by simpa [Set.uIcc_comm] using
        (continuousOn_Ψ₁' u).mono laplacePsiI_strip0_subset)
      (s := (∅ : Set ℂ)) (by simp)
      (fun z hz ↦ have hzpos : 0 < z.im := lt_trans zero_lt_one (by
        simpa [min_eq_right zero_le_one, max_eq_left zero_le_one, Set.mem_Ioi] using hz.1.2)
        (differentiableOn_Ψ₁'_upper u z hzpos).differentiableAt
          (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds hzpos))
      (by simpa [mul_comm, mul_left_comm, mul_assoc, add_assoc, add_left_comm, add_comm] using
        laplacePsiI_intT_shift hu (1 : ℂ) fun t ht0 ↦
          by simpa [add_assoc] using ψT'_one_add_I_mul (t := t) ht0)
      (by simpa [mul_comm, mul_left_comm, mul_assoc, add_assoc, add_left_comm, add_comm]
        using laplacePsiI_intT_center hu) (laplacePsiI_tendstoT hu)

/-- Pointwise identity `Ψ₁' + bContourIntegrandS = -bContourIntegrandI`
on the open upper half-plane (from `ψI = ψT + ψS`). -/
private lemma laplacePsiI_ITS {u : ℝ} (z : ℂ) (hz : 0 < z.im) :
    Ψ₁' u z + bContourIntegrandS u z = -bContourIntegrandI u z := by
  simp [bContourIntegrandI, Ψ₁'_eq_mul_bContourWeight, bContourIntegrandS, add_mul,
    show ψI' z = ψT' z + ψS' z by
      simpa [ψI', ψT', ψS', hz] using congrArg (fun F : ℍ → ℂ ↦ F ⟨z, hz⟩) ψI_eq_add_ψT_ψS]

/-- Splitting of `∫ bContourIntegrandS` on `(1, ∞)` using `ψI = ψT + ψS`. -/
private lemma laplacePsiI_center_split {u : ℝ} (hu : 2 < u) :
    (∫ t in Set.Ioi (1 : ℝ), bContourIntegrandS u (I * (t : ℂ))) =
      -(∫ t in Set.Ioi (1 : ℝ), bContourIntegrandI u (I * (t : ℂ))) -
        (∫ t in Set.Ioi (1 : ℝ), Ψ₁' u (I * (t : ℂ))) := by
  rw [show (∫ t in Set.Ioi (1 : ℝ), bContourIntegrandS u ((Complex.I : ℂ) * (t : ℂ))) =
      ∫ t in Set.Ioi (1 : ℝ),
        ((-bContourIntegrandI u ((Complex.I : ℂ) * (t : ℂ))) -
          Ψ₁' u ((Complex.I : ℂ) * (t : ℂ))) from
    MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t ht => by
      have hz : 0 < (((Complex.I : ℂ) * (t : ℂ) : ℂ)).im := by
        simpa using lt_trans zero_lt_one ht
      with_reducible exact eq_sub_iff_add_eq'.mpr (laplacePsiI_ITS (u := u) (I * ↑t) hz)]
  simpa [MeasureTheory.integral_neg, sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using
    MeasureTheory.integral_sub (μ := volume.restrict (Set.Ioi (1 : ℝ)))
      ((laplacePsiI_intI hu).mono_set (Set.Ioi_subset_Ioi zero_le_one)).neg
      (laplacePsiI_intT_center hu)

open MathlibExt.Geometry.SpherePacking.MagicFunction.b.RealIntegrals in
/-- Rewriting `J₂'` as an integral of `Ψ₁'` on `[0, 1]`. -/
private lemma laplacePsiI_J2_top {u : ℝ} : J₂' u =
    ∫ (x : ℝ) in (0 : ℝ)..1,
      Ψ₁' u ((x : ℂ) + (1 : ℂ) * Complex.I - 1) := by
  refine intervalIntegral.integral_congr fun x hx ↦ ?_
  have hmem : x ∈ Set.Icc (0 : ℝ) 1 := by simpa [Set.uIcc_of_le zero_le_one] using hx
  simp [Ψ₁'_eq_mul_bContourWeight, bContourWeight, sub_eq_add_neg, mul_assoc,
    show z₂' x = (x : ℂ) + (1 : ℂ) * Complex.I - 1 by
      have h := z₂'_eq_of_mem (t := x) hmem; linear_combination h]

open MathlibExt.Geometry.SpherePacking.MagicFunction.b.RealIntegrals in
/-- Rewriting `J₄'` as an integral of `Ψ₁'` on `[1, 0]`. -/
private lemma laplacePsiI_J4_top {u : ℝ} : J₄' u =
    ∫ (x : ℝ) in (1 : ℝ)..0,
      Ψ₁' u ((x : ℂ) + (1 : ℂ) * Complex.I) := by
  dsimp [J₄']
  let g : ℝ → ℂ := fun x : ℝ => Ψ₁' u ((x : ℂ) + (1 : ℂ) * Complex.I)
  rw [intervalIntegral.integral_congr fun t ht => show _ = (-1 : ℂ) * g (1 - t) by
      have hmem : t ∈ Set.Icc (0 : ℝ) 1 := by simpa [Set.uIcc_of_le zero_le_one] using ht
      simp [g, Ψ₁'_eq_mul_bContourWeight, bContourWeight, sub_eq_add_neg, mul_assoc,
        show z₄' t = ((1 - t : ℝ) : ℂ) + (1 : ℂ) * Complex.I by
          have h := z₄'_eq_of_mem (t := t) hmem; push_cast at h ⊢; linear_combination h],
    show (∫ t in (0 : ℝ)..1, (-1 : ℂ) * g (1 - t)) = ∫ t in (1 : ℝ)..0, g t by
      simp [show (∫ t in (0 : ℝ)..1, g (1 - t)) = ∫ t in (0 : ℝ)..1, g t by norm_num,
        (intervalIntegral.integral_symm (a := (0 : ℝ)) (b := (1 : ℝ)) (f := g)).symm]]

/-- Auxiliary identity rewriting a vertical-segment integral using `Ψ₁'`. -/
private lemma laplacePsiI_J_vert_aux {u : ℝ} (a : ℂ) (zp : ℝ → ℂ)
    (hzp : ∀ {t : ℝ}, t ∈ Set.Icc (0 : ℝ) 1 → zp t = a + I * (t : ℂ)) :
    (∫ t in (0 : ℝ)..1, (I : ℂ) * ψT' (zp t) * cexp (π * (I : ℂ) * (u : ℂ) * zp t)) =
      (I : ℂ) * (∫ t in Set.Ioc (0 : ℝ) 1, Ψ₁' u (a + I * (t : ℂ))) := by
  rw [intervalIntegral.integral_congr fun t ht =>
      show _ = (I : ℂ) * Ψ₁' u (a + I * (t : ℂ)) by
        have hmem : t ∈ Set.Icc (0 : ℝ) 1 := by simpa [Set.uIcc_of_le zero_le_one] using ht
        simp [Ψ₁'_eq_mul_bContourWeight, bContourWeight, hzp hmem, mul_assoc]]
  rw [show (∫ x in (0 : ℝ)..1, (I : ℂ) * Ψ₁' u (a + I * (x : ℂ))) =
      (I : ℂ) * ∫ x in (0 : ℝ)..1, Ψ₁' u (a + I * (x : ℂ)) from
    intervalIntegral.integral_const_mul _ _,
    intervalIntegral.integral_of_le zero_le_one]

/-- Shifted-integrand identity: along the contour `a + I·t`, `Ψ₁'` factors as
`bContourIntegrandI · (-bContourWeight a)`. -/
private lemma laplacePsiI_shift_point {u : ℝ} (a : ℂ)
    (hψa : ∀ t : ℝ, 0 < t → ψT' (a + I * (t : ℂ)) = ψI' (I * (t : ℂ)))
    (t : ℝ) (ht : 0 < t) : Ψ₁' u (a + I * (t : ℂ)) =
      bContourIntegrandI u (I * (t : ℂ)) * (-bContourWeight u a) := by
  simp [Ψ₁'_eq_mul_bContourWeight, bContourIntegrandI, hψa t ht, mul_assoc,
    show bContourWeight u (a + I * (t : ℂ)) =
      bContourWeight u (I * (t : ℂ)) * bContourWeight u a by
      simpa [add_assoc, add_left_comm, add_comm] using
        bContourWeight_add (u := u) (I * (t : ℂ)) a]

open MathlibExt.Geometry.SpherePacking.MagicFunction.b.RealIntegrals in
/-- Reassembled sum identity: the six `J`-integrals add up to
`I · ((2 - bContourWeight 1 - bContourWeight (-1)) · VI)` where `VI` is the central
imaginary-axis integral of `bContourIntegrandI`. -/
private lemma laplacePsiI_hsum {u : ℝ} (hu : 2 < u) :
    J₁' u + J₂' u + J₃' u + J₄' u + J₅' u + J₆' u =
      (Complex.I : ℂ) *
        (((2 : ℂ) - bContourWeight u (1 : ℂ) - bContourWeight u (-1 : ℂ)) *
          (∫ t in Set.Ioi (0 : ℝ), bContourIntegrandI u ((Complex.I : ℂ) * (t : ℂ)))) := by
  set VI : ℂ := ∫ t in Set.Ioi (0 : ℝ), bContourIntegrandI u ((Complex.I : ℂ) * (t : ℂ))
  have hintI := laplacePsiI_intI hu
  have hRectLeft := laplacePsiI_rectLeft hu
  have hRectRight := laplacePsiI_rectRight hu
  have hCenter_split := laplacePsiI_center_split hu
  have hJ2_top := laplacePsiI_J2_top (u := u)
  have hJ4_top := laplacePsiI_J4_top (u := u)
  have hmem_Icc : ∀ {x : ℝ}, x ∈ Set.uIcc (0 : ℝ) 1 → x ∈ Set.Icc (0 : ℝ) 1 :=
    fun hx => by simpa [Set.uIcc_of_le zero_le_one] using hx
  have hJ2_ray : J₂' u =
      (I • ∫ (t : ℝ) in Set.Ioi (1 : ℝ), Ψ₁' u ((-1 : ℂ) + I * (t : ℂ))) -
        (I • ∫ (t : ℝ) in Set.Ioi (1 : ℝ), Ψ₁' u (I * (t : ℂ))) := by
    simpa [hJ2_top] using eq_sub_of_add_eq (sub_eq_zero.mp hRectLeft)
  have hJ4_ray : J₄' u =
      (I • ∫ (t : ℝ) in Set.Ioi (1 : ℝ), Ψ₁' u ((1 : ℂ) + I * (t : ℂ))) -
        (I • ∫ (t : ℝ) in Set.Ioi (1 : ℝ), Ψ₁' u (I * (t : ℂ))) := by
    simpa [hJ4_top] using eq_sub_of_add_eq (sub_eq_zero.mp hRectRight)
  have hJ1_set : J₁' u =
      (I : ℂ) * (∫ t in Set.Ioc (0 : ℝ) 1, Ψ₁' u ((-1 : ℂ) + I * (t : ℂ))) :=
    laplacePsiI_J_vert_aux (u := u) (-1 : ℂ) z₁' fun ht => by simpa using z₁'_eq_of_mem ht
  have hJ3_set : J₃' u =
      (I : ℂ) * (∫ t in Set.Ioc (0 : ℝ) 1, Ψ₁' u ((1 : ℂ) + I * (t : ℂ))) :=
    laplacePsiI_J_vert_aux (u := u) (1 : ℂ) z₃' fun ht => by simpa using z₃'_eq_of_mem ht
  have hJ5_set : J₅' u =
      (2 : ℂ) * (I : ℂ) *
        (∫ t in Set.Ioc (0 : ℝ) 1, bContourIntegrandI u (I * (t : ℂ))) := by
    dsimp [J₅']
    rw [intervalIntegral.integral_congr fun t ht =>
        show _ = -(I : ℂ) * bContourIntegrandI u (I * (t : ℂ)) by
          simp [bContourIntegrandI, bContourWeight, mul_left_comm, mul_comm,
            show z₅' t = I * (t : ℂ) by simpa using z₅'_eq_of_mem (t := t) (hmem_Icc ht)]]
    rw [show (∫ x in (0 : ℝ)..1, -(I : ℂ) * bContourIntegrandI u (I * (x : ℂ))) =
        -(I : ℂ) * ∫ x in (0 : ℝ)..1, bContourIntegrandI u (I * (x : ℂ)) from
      intervalIntegral.integral_const_mul _ _,
      intervalIntegral.integral_of_le zero_le_one]; ring
  have hJ6_set : J₆' u =
      (-2 : ℂ) * (I : ℂ) *
        (∫ t in Set.Ioi (1 : ℝ), bContourIntegrandS u (I * (t : ℂ))) := by
    dsimp [J₆']
    rw [MeasureTheory.setIntegral_congr_fun (s := Set.Ici (1 : ℝ)) measurableSet_Ici
        fun t ht => show _ = (I : ℂ) * bContourIntegrandS u (I * (t : ℂ)) by
          simp [bContourIntegrandS, bContourWeight, mul_left_comm, mul_comm,
            show z₆' t = I * (t : ℂ) by simpa using z₆'_eq_of_mem (t := t) ht],
      MeasureTheory.integral_Ici_eq_integral_Ioi,
      show (∫ t in Set.Ioi (1 : ℝ), (I : ℂ) * bContourIntegrandS u (I * (t : ℂ))) =
        (I : ℂ) * ∫ t in Set.Ioi (1 : ℝ), bContourIntegrandS u (I * (t : ℂ)) from
        MeasureTheory.integral_const_mul (μ := MeasureTheory.volume.restrict (Set.Ioi 1))
          (I : ℂ) _, mul_assoc]
  rw [hJ2_ray, hJ4_ray, hJ1_set, hJ3_set, hJ5_set, hJ6_set]
  have hfull (a : ℂ) (hpt : ∀ t : ℝ, 0 < t →
      Ψ₁' u (a + I * (t : ℂ)) =
        bContourIntegrandI u (I * (t : ℂ)) * (-bContourWeight u a)) :
      (∫ t in Set.Ioc (0 : ℝ) 1, Ψ₁' u (a + I * (t : ℂ))) +
          (∫ t in Set.Ioi (1 : ℝ), Ψ₁' u (a + I * (t : ℂ))) =
        (-VI) * bContourWeight u a := by
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun t ht => hpt t ht.1,
      MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t ht =>
        hpt t (lt_trans (by norm_num) ht)]
    simpa [mul_assoc, mul_left_comm, mul_comm, VI] using
      (Eq.symm (setIntegral_Ioi0_eq_add_Ioc_Ioi
        (by simpa [mul_assoc, IntegrableOn] using hintI.mul_const (-bContourWeight u a)))).trans
        (MeasureTheory.integral_mul_const (μ := volume.restrict (Set.Ioi (0 : ℝ)))
          (r := -bContourWeight u a) (f := fun t : ℝ => bContourIntegrandI u (I * (t : ℂ))))
  have hLeft_full := hfull (-1 : ℂ)
    (laplacePsiI_shift_point (u := u) (-1 : ℂ) ψT'_neg_one_add_I_mul)
  have hRight_full := hfull (1 : ℂ)
    (laplacePsiI_shift_point (u := u) (1 : ℂ) ψT'_one_add_I_mul)
  have hCenterVI := (setIntegral_Ioi0_eq_add_Ioc_Ioi (f := fun t : ℝ =>
    bContourIntegrandI u (I * (t : ℂ))) hintI).symm
  simp only [smul_eq_mul, neg_mul]; grind only

/-- For real $u > 2$,

$$b'(u) = -4i \sin^2(\pi u/2) \int_0^\infty \psi_I(it)\, e^{-\pi u t}\,dt,$$

where $b'$ is the radial profile `b'` of the $-1$ Fourier eigenfunction `b` (so that
$b(x) = b'(\lVert x\rVert^2)$) and $\psi_I$ is `ψI'`, extended by $0$ off the upper half-plane.
This is [Via, Proposition 6], formula (53) with $r^2 = u$. -/
public theorem bRadial_eq_laplace_psiI_main {u : ℝ} (hu : 2 < u) :
    b' u =
      (-4 * (Complex.I : ℂ)) *
        (Real.sin (π * u / 2)) ^ (2 : ℕ) *
          (∫ t in Set.Ioi (0 : ℝ),
              ψI' ((Complex.I : ℂ) * (t : ℂ)) *
                Real.exp (-π * u * t)) := by
  open MathlibExt.Geometry.SpherePacking.MagicFunction.b.RealIntegrals in
  rw [MagicFunction.g.CohnElkies.b'_eq_realIntegrals_b' (u := u) (by linarith : 0 ≤ u)]
  set VI : ℂ := ∫ t in Set.Ioi (0 : ℝ), bContourIntegrandI u ((Complex.I : ℂ) * (t : ℂ))
  rw [MagicFunction.b.RealIntegrals.b', show (-4 * (Complex.I : ℂ)) *
        (Real.sin (π * u / 2)) ^ (2 : ℕ) * (∫ t in Set.Ioi (0 : ℝ),
          ψI' ((Complex.I : ℂ) * (t : ℂ)) * Real.exp (-π * u * t)) =
      (Complex.I : ℂ) * (((2 : ℂ) - Complex.exp (((π * u : ℝ) : ℂ) * Complex.I) -
        Complex.exp (-(((π * u : ℝ) : ℂ) * Complex.I))) * VI) by
      rw [show (∫ t in Set.Ioi (0 : ℝ),
            ψI' ((Complex.I : ℂ) * (t : ℂ)) * Real.exp (-π * u * t)) = -VI by
        rw [← MeasureTheory.integral_neg]
        exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun _ _ => by
          simp [bContourIntegrandI, bContourWeight_mul_I, mul_assoc],
        show (2 : ℂ) - Complex.exp (((π * u : ℝ) : ℂ) * Complex.I) -
            Complex.exp (-(((π * u : ℝ) : ℂ) * Complex.I)) =
            ((4 * (Real.sin (π * u / 2)) ^ (2 : ℕ) : ℝ) : ℂ) by
        simpa using (two_sub_exp_pi_mul_I_sub_exp_neg_pi_mul_I u).trans
          (congrArg (fun r : ℝ => (r : ℂ))
            (Real.two_sub_two_cos_eq_four_sin_sq_half (π * u)))]
      simp [mul_assoc, mul_comm]]
  simpa [bContourWeight, sub_eq_add_neg, add_left_comm, add_comm, mul_assoc, mul_left_comm,
    mul_comm] using laplacePsiI_hsum hu

end

open scoped BigOperators Interval Topology
open MeasureTheory Real Complex Filter Set
open MathlibExt.Geometry.SpherePacking.Integration (μIciOne)
open MathlibExt.Geometry.SpherePacking intervalIntegral

noncomputable section BPrimeExtension

open MathlibExt.Geometry.SpherePacking.MagicFunction.b.RealIntegrals
  MathlibExt.Geometry.SpherePacking.MagicFunction.Parametrisations

/-- Complexifications `J₁'C` … `J₆'C` of the real integrals `J₁'` … `J₆'`. -/
def J₁'C (u : ℂ) : ℂ := ∫ t in (0 : ℝ)..1,
  (Complex.I : ℂ) * ψT' (z₁' t) * Complex.exp (π * (Complex.I : ℂ) * u * (z₁' t))

def J₂'C (u : ℂ) : ℂ := ∫ t in (0 : ℝ)..1,
  ψT' (z₂' t) * Complex.exp (π * (Complex.I : ℂ) * u * (z₂' t))

def J₃'C (u : ℂ) : ℂ := ∫ t in (0 : ℝ)..1,
  (Complex.I : ℂ) * ψT' (z₃' t) * Complex.exp (π * (Complex.I : ℂ) * u * (z₃' t))

def J₄'C (u : ℂ) : ℂ := ∫ t in (0 : ℝ)..1,
  (-1 : ℂ) * ψT' (z₄' t) * Complex.exp (π * (Complex.I : ℂ) * u * (z₄' t))

def J₅'C (u : ℂ) : ℂ := -2 * ∫ t in (0 : ℝ)..1,
  (Complex.I : ℂ) * ψI' (z₅' t) * Complex.exp (π * (Complex.I : ℂ) * u * (z₅' t))

def J₆'C (u : ℂ) : ℂ := -2 * ∫ t in Set.Ici (1 : ℝ),
  (Complex.I : ℂ) * ψS' (z₆' t) * Complex.exp (π * (Complex.I : ℂ) * u * (z₆' t))

/-- Analytic extension of `b'` defined as the sum `J₁'C + … + J₆'C`. -/
private def bPrimeC (u : ℂ) : ℂ :=
  J₁'C u + J₂'C u + J₃'C u + J₄'C u + J₅'C u + J₆'C u

/-- On real parameters, `bPrimeC` agrees with the real function `b'`. -/
private lemma bPrimeC_ofReal (u : ℝ) : bPrimeC (u : ℂ) = MagicFunction.b.RealIntegrals.b' u := by
  simp [bPrimeC, MagicFunction.b.RealIntegrals.b', J₁'C, J₂'C, J₃'C, J₄'C, J₅'C, J₆'C,
    J₁', J₂', J₃', J₄', J₅', J₆']

open ModularForm ModularGroup UpperHalfPlane

lemma mem_Ioc_of_mem_uIoc {t : ℝ} (ht : t ∈ Ι (0 : ℝ) 1) : t ∈ Ioc (0 : ℝ) 1 := by simpa using ht

private lemma continuousOn_ψT'_comp (z : ℝ → ℂ) (hz : Continuous z)
    (hIm : ∀ t ∈ Ι (0 : ℝ) 1, 0 < (z t).im) :
    ContinuousOn (fun t : ℝ => ψT' (z t)) (Ι (0 : ℝ) 1) :=
  continuousOn_iff_continuous_domRestrict.2 <| by
    have h := SpherePacking.Integration.continuous_comp_upperHalfPlane_mk
      (α := Ι (0 : ℝ) 1) (ψT := ψT) (ψT' := ψT') MagicFunction.b.PsiBounds.continuous_ψT
      (z := fun t : Ι (0 : ℝ) 1 => z (t : ℝ)) (hz.comp continuous_subtype_val)
      (fun t => hIm (t : ℝ) t.2) (fun t => by simp [ψT', hIm (t : ℝ) t.2])
    exact (by simpa using h : Continuous fun t : Ι (0 : ℝ) 1 => ψT' (z t))

private lemma exists_bound_norm_ψT'_comp_of_im_pos_all (z : ℝ → ℂ) (hz : Continuous z)
    (hIm : ∀ t : ℝ, 0 < (z t).im) :
    ∃ M, ∀ t ∈ Ι (0 : ℝ) 1, ‖ψT' (z t)‖ ≤ M :=
  Integration.exists_bound_norm_uIoc_zero_one_of_continuous (fun t => ψT' (z t))
    (SpherePacking.Integration.continuous_comp_upperHalfPlane_mk (ψT := ψT) (ψT' := ψT')
      MagicFunction.b.PsiBounds.continuous_ψT (z := z) hz hIm fun t => by simp [ψT', hIm t])

lemma exists_bound_norm_ψI'_z₅' :
    ∃ M, ∀ t ∈ Ι (0 : ℝ) 1, ‖ψI' (z₅' t)‖ ≤ M := by
  obtain ⟨M, hM⟩ := MagicFunction.b.PsiBounds.exists_bound_norm_ψS_resToImagAxis_Ici_one
  refine ⟨M, fun t ht => ?_⟩
  have htIoc : t ∈ Ioc (0 : ℝ) 1 := mem_Ioc_of_mem_uIoc ht
  refine (norm_modular_rewrite_Ioc_bound 2 ψS ψI' z₅' b.Schwartz.J5Smooth.ψI'_z₅'_eq htIoc
    (hM (1 / t) (by simpa using (one_le_div htIoc.1).2 htIoc.2))).trans ?_
  simpa [mul_one] using mul_le_mul_of_nonneg_left
    (by simpa using pow_le_pow_left₀ htIoc.1.le htIoc.2 2 : t ^ 2 ≤ (1 : ℝ))
    ((norm_nonneg (ψS.resToImagAxis 1)).trans (hM 1 (by norm_num)))

lemma norm_z₃'_le (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ‖z₃' t‖ ≤ 2 := by
  have hz : z₃' t = (1 : ℂ) + (Complex.I : ℂ) * (t : ℂ) := by simp [z₃'_eq_of_mem (t := t) ht]
  have h := norm_add_le (1 : ℂ) ((Complex.I : ℂ) * (t : ℂ))
  rw [hz]; simp [Complex.norm_real, abs_of_nonneg ht.1] at h; linarith [ht.2]

private lemma norm_add_I_le_three (a : ℂ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (ha : ‖a‖ ≤ 1 + t) : ‖a + (Complex.I : ℂ)‖ ≤ 3 := by
  have h := norm_add_le a (Complex.I : ℂ); simp at h; linarith [ht.2]

/-- Shared differentiability wrapper for `J₁'C`–`J₅'C`. -/
private lemma integral_ψ_exp_differentiable
    {ψ : ℂ → ℂ} {z : ℝ → ℂ} {Mψ Cz : ℝ}
    (hψz_cont : ContinuousOn (fun t : ℝ => ψ (z t)) (Ι (0 : ℝ) 1))
    (hz_cont : Continuous z)
    (hψz_bound : ∀ t ∈ Ι (0 : ℝ) 1, ‖ψ (z t)‖ ≤ Mψ)
    (hz_bound : ∀ t ∈ Ι (0 : ℝ) 1, ‖z t‖ ≤ Cz) :
    Differentiable ℂ
      (fun u : ℂ => ∫ t in (0 : ℝ)..1,
        ψ (z t) * Complex.exp ((π : ℂ) * (Complex.I : ℂ) * u * z t)) := fun u0 => by
  have hEq : (fun u : ℂ => ∫ t in (0 : ℝ)..1,
        ψ (z t) * Complex.exp (u * ((π : ℂ) * (Complex.I : ℂ) * z t))) =
      fun u : ℂ => ∫ t in (0 : ℝ)..1,
        ψ (z t) * Complex.exp ((π : ℂ) * (Complex.I : ℂ) * u * z t) := by
    funext u; congr 1; funext t; congr 2; ring
  exact hEq ▸ differentiableAt_intervalIntegral_mul_exp (u0 := u0) (Cbase := Mψ) (K := Cz * π)
    hψz_cont (continuous_const.mul hz_cont).continuousOn hψz_bound
    (fun t ht => by
      rw [norm_mul, show ‖(π : ℂ) * (Complex.I : ℂ)‖ = (π : ℝ) by
        simp [Complex.norm_real, abs_of_nonneg Real.pi_pos.le], mul_comm]
      gcongr; exact hz_bound t ht)

lemma J₁'C_differentiable : Differentiable ℂ J₁'C :=
  let ⟨_, hMψ⟩ : ∃ M, ∀ t ∈ Ι (0 : ℝ) 1, ‖ψT' (z₁' t)‖ ≤ M :=
    exists_bound_norm_ψI'_z₅'.imp fun _ hM t ht => by
      simpa [MagicFunction.b.PsiParamRelations.ψT'_z₁'_eq_ψI'_z₅' (t := t)
        (mem_Icc_of_Ioc (mem_Ioc_of_mem_uIoc ht))] using hM t ht
  (show J₁'C = fun u : ℂ => (Complex.I : ℂ) * ∫ t in (0 : ℝ)..1,
      ψT' (z₁' t) * Complex.exp ((π : ℂ) * (Complex.I : ℂ) * u * z₁' t) from
    funext fun u => by
      simp only [J₁'C, mul_assoc]
      exact intervalIntegral.integral_const_mul (Complex.I : ℂ) _) ▸
    (differentiable_const (Complex.I : ℂ)).mul (integral_ψ_exp_differentiable (Cz := 2)
      (continuousOn_ψT'_comp z₁' continuous_z₁' fun t ht => im_z₁'_pos (mem_Ioc_of_mem_uIoc ht))
      continuous_z₁' hMψ (fun t _ => norm_z₁'_le_two t))

lemma J₂'C_differentiable : Differentiable ℂ J₂'C :=
  let ⟨_, hMψ⟩ := exists_bound_norm_ψT'_comp_of_im_pos_all z₂' continuous_z₂' im_z₂'_pos_all
  integral_ψ_exp_differentiable (Cz := 3)
    (continuousOn_ψT'_comp z₂' continuous_z₂'
      fun _ ht => im_z₂'_pos (mem_Icc_of_Ioc (mem_Ioc_of_mem_uIoc ht)))
    continuous_z₂' hMψ (fun t ht => by
      have htic := mem_Icc_of_Ioc (mem_Ioc_of_mem_uIoc ht)
      exact (show z₂' t = ((-1 : ℂ) + (t : ℂ)) + (Complex.I : ℂ) by
          simp [z₂'_eq_of_mem (t := t) htic, add_comm]) ▸ norm_add_I_le_three _ htic
            (by simpa [Complex.norm_real, abs_of_nonneg htic.1] using norm_add_le (-1 : ℂ) (t : ℂ)))

lemma J₃'C_differentiable : Differentiable ℂ J₃'C :=
  let ⟨_, hMψ⟩ : ∃ M, ∀ t ∈ Ι (0 : ℝ) 1, ‖ψT' (z₃' t)‖ ≤ M :=
    exists_bound_norm_ψI'_z₅'.imp fun _ hM t ht => by
      simpa [MagicFunction.b.PsiParamRelations.ψT'_z₃'_eq_ψI'_z₅' (t := t)
        (mem_Icc_of_Ioc (mem_Ioc_of_mem_uIoc ht))] using hM t ht
  (show J₃'C = fun u : ℂ => (Complex.I : ℂ) * ∫ t in (0 : ℝ)..1,
      ψT' (z₃' t) * Complex.exp ((π : ℂ) * (Complex.I : ℂ) * u * z₃' t) from
    funext fun u => by
      simp only [J₃'C, mul_assoc]
      exact intervalIntegral.integral_const_mul (Complex.I : ℂ) _) ▸
    (differentiable_const (Complex.I : ℂ)).mul (integral_ψ_exp_differentiable (Cz := 2)
      (continuousOn_ψT'_comp z₃' continuous_z₃' fun t ht => im_z₃'_pos (mem_Ioc_of_mem_uIoc ht))
      continuous_z₃' hMψ (fun t ht => norm_z₃'_le t (mem_Icc_of_Ioc (mem_Ioc_of_mem_uIoc ht))))

lemma J₄'C_differentiable : Differentiable ℂ J₄'C :=
  let ⟨_, hMψ⟩ := exists_bound_norm_ψT'_comp_of_im_pos_all z₄' continuous_z₄' im_z₄'_pos_all
  (show J₄'C = fun u : ℂ => (-1 : ℂ) * ∫ t in (0 : ℝ)..1,
      ψT' (z₄' t) * Complex.exp ((π : ℂ) * (Complex.I : ℂ) * u * z₄' t) from
    funext fun u => by simp [J₄'C, ← intervalIntegral.integral_const_mul, mul_assoc]) ▸
    (differentiable_const (-1 : ℂ)).mul (integral_ψ_exp_differentiable (Cz := 3)
      (continuousOn_ψT'_comp z₄' continuous_z₄'
        fun t ht => im_z₄'_pos (mem_Icc_of_Ioc (mem_Ioc_of_mem_uIoc ht)))
      continuous_z₄' hMψ (fun t ht => by
        have htic := mem_Icc_of_Ioc (mem_Ioc_of_mem_uIoc ht)
        exact (show z₄' t = ((1 : ℂ) + (-(t : ℂ))) + (Complex.I : ℂ) by
            simp [z₄'_eq_of_mem (t := t) htic, sub_eq_add_neg, add_comm]) ▸
          norm_add_I_le_three _ htic
            ((norm_add_le _ _).trans (by simp [Complex.norm_real, abs_of_nonneg htic.1]))))

private lemma continuousOn_ψI'_z₅' :
    ContinuousOn (fun t : ℝ => ψI' (z₅' t)) (Ι (0 : ℝ) 1) := by
  have hcont : Continuous fun t : Ioc (0 : ℝ) 1 => ψI' (z₅' (t : ℝ)) := by
    let zH : Ioc (0 : ℝ) 1 → ℍ := fun t => ⟨z₅' (t : ℝ), im_z₅'_pos (t := (t : ℝ)) t.2⟩
    have hzH : Continuous zH := by
      simpa [zH] using Continuous.upperHalfPlaneMk
        (continuous_z₅'.comp continuous_subtype_val : Continuous fun t : Ioc (0:ℝ) 1 => z₅' (t:ℝ))
        (fun t => im_z₅'_pos (t := (t : ℝ)) t.2)
    have hEq : (fun t : Ioc (0 : ℝ) 1 => ψI' (z₅' (t : ℝ))) = fun t => ψI (zH t) := by
      funext t; simp [ψI', zH, im_z₅'_pos (t := (t : ℝ)) t.2]
    rw [hEq]; exact b.PsiBounds.continuous_ψI.comp hzH
  simpa using (continuousOn_iff_continuous_domRestrict).2 hcont

lemma J₅'C_differentiable : Differentiable ℂ J₅'C :=
  let ⟨_, hMψ⟩ := exists_bound_norm_ψI'_z₅'
  (show J₅'C = fun u : ℂ => (-2 * Complex.I : ℂ) * ∫ t in (0 : ℝ)..1,
      ψI' (z₅' t) * Complex.exp ((π : ℂ) * (Complex.I : ℂ) * u * z₅' t) from
    funext fun u => by
      rw [J₅'C, mul_assoc (-2 : ℂ) Complex.I, ← intervalIntegral.integral_const_mul Complex.I]
      congr 1; congr 1; funext t; ring) ▸
    (differentiable_const (-2 * Complex.I : ℂ)).mul (integral_ψ_exp_differentiable (Cz := 1)
      continuousOn_ψI'_z₅' continuous_z₅' hMψ
      (fun t ht => by
        have htic := mem_Icc_of_Ioc (mem_Ioc_of_mem_uIoc ht)
        simpa [z₅'_eq_of_mem (t := t) htic, Complex.norm_real, abs_of_nonneg htic.1] using htic.2))

/-- The `J₆'C` integrand reduces on `[1, ∞)` to a clean exponential form using `ψS.resToImagAxis`.

Packages `z₆' t = I * t`, `ψS' (I * t) = ψS.resToImagAxis t` and
`exp (π * I * u * (I * t)) = exp (u * (-π * t))` for `t ≥ 1`. -/
private lemma J₆'C_eq_integral_Ici_one (u : ℂ) :
    J₆'C u = -2 * ∫ t in Set.Ici (1 : ℝ),
      (Complex.I : ℂ) * ψS.resToImagAxis t * Complex.exp (u * (-(π : ℂ) * (t : ℂ))) := by
  refine congrArg ((-2 : ℂ) * ·) (MeasureTheory.integral_congr_ae <|
    (ae_restrict_iff' measurableSet_Ici).2 <| .of_forall fun t ht => ?_)
  have ht0 : 0 < t := lt_of_lt_of_le (by norm_num) ht
  have hz : z₆' t = (Complex.I : ℂ) * (t : ℂ) := by simpa using (z₆'_eq_of_mem (t := t) ht)
  have hψ' : ψS' ((Complex.I : ℂ) * (t : ℂ)) = ψS.resToImagAxis t := by
    simp [ψS', Function.resToImagAxis, ht0, mul_comm]
  have hIexp : u * ((Complex.I : ℂ) * (Complex.I * ((t : ℂ) * (π : ℂ)))) =
        u * (-((π : ℂ) * (t : ℂ))) := by ring_nf; simp [Complex.I_sq]
  simp [hz, hψ', hIexp, mul_left_comm, mul_comm]

/-- For `g` continuous and bounded on `[1, ∞)` and `0 < u₀.re`, the function
`t ↦ g t * exp (u₀ * (-π * t))` is integrable on `[1, ∞)`. -/
private lemma integrable_mul_exp_neg_pi_mul_Ici_one {g : ℝ → ℂ} {M : ℝ}
    (hg_cont : ContinuousOn g (Set.Ici (1 : ℝ))) (hg_bound : ∀ t : ℝ, 1 ≤ t → ‖g t‖ ≤ M)
    {u0 : ℂ} (hu0re : 0 < u0.re) :
    Integrable (fun t : ℝ => g t * Complex.exp (u0 * (-(π : ℂ) * (t : ℂ)))) μIciOne := by
  let k : ℝ → ℂ := fun t => (-(π : ℂ)) * (t : ℂ)
  let b : ℝ := Real.pi * u0.re
  have hk_cont : ContinuousOn k (Set.Ici (1 : ℝ)) := by fun_prop
  refine Integrable.mono' (by
      simpa [μIciOne, MeasureTheory.IntegrableOn, pow_zero, one_mul] using
        ((MathlibExt.RadialSchwartz.integrableOn_pow_mul_exp_neg_mul_Ici (n := 0) (b := b)
          (by positivity)) : IntegrableOn _ _ (volume : Measure ℝ)).const_mul M :
      Integrable (fun t : ℝ => M * Real.exp (-b * t)) μIciOne)
    ((hg_cont.fun_mul (ContinuousOn.cexp ((continuousOn_const (c := u0)).mul hk_cont))
      ).aestronglyMeasurable (μ := volume) measurableSet_Ici)
    ((ae_restrict_iff' measurableSet_Ici).2 <| .of_forall fun t ht => ?_)
  have hexp : ‖Complex.exp (u0 * k t)‖ = Real.exp (-b * t) := by
    simp [Complex.norm_exp, mul_re, show (k t).re = -Real.pi * t by simp [k],
      show (k t).im = 0 by simp [k], b, mul_left_comm, mul_comm]
  rw [show ‖g t * Complex.exp (u0 * (-(π : ℂ) * (t : ℂ)))‖ =
      ‖g t‖ * ‖Complex.exp (u0 * k t)‖ by simp [k], hexp]
  exact mul_le_mul_of_nonneg_right (hg_bound t ht) (Real.exp_pos _).le

/-- On `[1, ∞)`, for bounded `g` and `u₀.re / 2 ≤ u.re`, the `u`-derivative
`g t * (-π t) * exp (u * (-π t))` is bounded by `(M π) t exp (-(π u₀.re / 2) t)`. -/
private lemma norm_mul_neg_pi_mul_exp_le {g : ℝ → ℂ} {M : ℝ}
    (hg_bound : ∀ t : ℝ, 1 ≤ t → ‖g t‖ ≤ M) {u0 u : ℂ} (hu : u0.re / 2 ≤ u.re) {t : ℝ}
    (ht : 1 ≤ t) :
    ‖g t * (-(π : ℂ) * (t : ℂ)) * Complex.exp (u * (-(π : ℂ) * (t : ℂ)))‖ ≤
      (M * Real.pi) * t * Real.exp (-(Real.pi * (u0.re / 2)) * t) := by
  let k : ℝ → ℂ := fun t => (-(π : ℂ)) * (t : ℂ)
  have ht0 : 0 ≤ t := le_trans (by norm_num) ht
  have hexp_le : ‖Complex.exp (u * k t)‖ ≤ Real.exp (-(Real.pi * (u0.re / 2)) * t) := by
    simpa [Complex.norm_exp, mul_re, show (k t).re = -Real.pi * t by simp [k],
      show (k t).im = 0 by simp [k], mul_assoc, mul_left_comm, mul_comm] using
      Real.exp_le_exp.2 (show -Real.pi * u.re * t ≤ -Real.pi * (u0.re / 2) * t by
        simpa [mul_assoc, mul_left_comm, mul_comm] using
          mul_le_mul_of_nonpos_left hu
            (by nlinarith [mul_nonneg Real.pi_pos.le ht0] : (-Real.pi * t) ≤ 0))
  have hk_norm : ‖k t‖ = Real.pi * t := by
    simp [k, Complex.norm_real, abs_of_nonneg Real.pi_pos.le, abs_of_nonneg ht0, mul_comm]
  calc ‖g t * (-(π : ℂ) * (t : ℂ)) * Complex.exp (u * (-(π : ℂ) * (t : ℂ)))‖
      = ‖g t‖ * (‖k t‖ * ‖Complex.exp (u * k t)‖) := by simp [k, mul_assoc]
    _ ≤ M * ((Real.pi * t) * Real.exp (-(Real.pi * (u0.re / 2)) * t)) := by
        simpa [mul_assoc, mul_left_comm, mul_comm] using
          (mul_le_mul_of_nonneg_left (mul_le_mul (le_of_eq hk_norm) hexp_le (norm_nonneg _)
            (mul_nonneg Real.pi_pos.le ht0)) (norm_nonneg (g t))).trans
            (mul_le_mul_of_nonneg_right (hg_bound t ht) (by positivity))
    _ = (M * Real.pi) * t * Real.exp (-(Real.pi * (u0.re / 2)) * t) := by ring

/-- The parametric integral `u ↦ ∫ t in [1, ∞), g t * exp (u * (-π * t))` is differentiable
on the right half-plane whenever `g` is continuous on `[1, ∞)` and bounded there.

This is the core analytic content of `J₆'C_differentiableOn`: a differentiation-under-the-integral
argument dominated by `(M * π) * t * exp (-(π * ε) * t)` on a small ball around any `u₀` with
`0 < u₀.re`. -/
private lemma differentiableOn_integral_Ici_one_exp_neg_pi
    {g : ℝ → ℂ} {M : ℝ} (hg_cont : ContinuousOn g (Set.Ici (1 : ℝ)))
    (hg_bound : ∀ t : ℝ, 1 ≤ t → ‖g t‖ ≤ M) :
    DifferentiableOn ℂ
      (fun u => ∫ t in Set.Ici (1 : ℝ), g t * Complex.exp (u * (-(π : ℂ) * (t : ℂ))))
      rightHalfPlane := fun u0 hu0 => by
  have hu0re : 0 < u0.re := by simpa [rightHalfPlane] using hu0
  let μ : Measure ℝ := μIciOne
  let k : ℝ → ℂ := fun t => (-(π : ℂ)) * (t : ℂ)
  let F : ℂ → ℝ → ℂ := fun u t => g t * Complex.exp (u * k t)
  let F' : ℂ → ℝ → ℂ := fun u t => g t * k t * Complex.exp (u * k t)
  have hk_cont : ContinuousOn k (Set.Ici (1 : ℝ)) := by fun_prop
  have hExp : ∀ u : ℂ, ContinuousOn (fun t : ℝ => Complex.exp (u * k t)) (Set.Ici (1 : ℝ)) :=
    fun u => ContinuousOn.cexp (continuousOn_const.mul hk_cont)
  have hF_meas : ∀ᶠ u in 𝓝 u0, AEStronglyMeasurable (F u) μ := .of_forall fun u => by
    simpa [μ, μIciOne] using
      ((hg_cont.fun_mul (hExp u)).aestronglyMeasurable (μ := volume) measurableSet_Ici)
  have hF'_meas : AEStronglyMeasurable (F' u0) μ := by
    simpa [F', μ, μIciOne, mul_assoc] using ((hg_cont.fun_mul hk_cont).fun_mul
      (hExp u0)).aestronglyMeasurable (μ := volume) measurableSet_Ici
  have hF_int : Integrable (F u0) μ := integrable_mul_exp_neg_pi_mul_Ici_one hg_cont hg_bound hu0re
  let ε : ℝ := u0.re / 2
  have ε_pos : 0 < ε := div_pos hu0re (by norm_num)
  let b : ℝ := Real.pi * ε; let bound : ℝ → ℝ := fun t => (M * Real.pi) * t * Real.exp (-b * t)
  have bound_int : Integrable bound μ := by
    simpa [μ, μIciOne, MeasureTheory.IntegrableOn, bound, mul_assoc, mul_left_comm, mul_comm] using
      (by simpa [pow_one] using
          (MathlibExt.RadialSchwartz.integrableOn_pow_mul_exp_neg_mul_Ici (n := 1) (b := b)
            (by positivity)) :
        IntegrableOn (fun t : ℝ => t * Real.exp (-b * t)) (Set.Ici (1 : ℝ))
          (volume : Measure ℝ)).const_mul (M * Real.pi)
  have hre_lower : ∀ u : ℂ, u ∈ Metric.ball u0 ε → (u0.re / 2) ≤ u.re := fun u hu => by
    have hu' : ‖u - u0‖ < ε := by simpa [Metric.mem_ball, dist_eq_norm] using hu
    have hre : |u.re - u0.re| ≤ ‖u - u0‖ := by simpa using abs_re_le_norm (u - u0)
    grind only [= abs.eq_1, = max_def]
  have h_bound : ∀ᵐ t ∂μ, ∀ u ∈ Metric.ball u0 ε, ‖F' u t‖ ≤ bound t :=
    (ae_restrict_iff' measurableSet_Ici).2 <| .of_forall fun t ht u hu =>
      norm_mul_neg_pi_mul_exp_le hg_bound (hre_lower u hu) ht
  have h_diff : ∀ᵐ t ∂μ, ∀ u ∈ Metric.ball u0 ε,
      HasDerivAt (fun u : ℂ => F u t) (F' u t) u :=
    .of_forall fun t u _ => by simpa [F, F', mul_assoc, mul_left_comm, mul_comm] using
      (HasDerivAt.comp u (Complex.hasDerivAt_exp (u * k t))
        (hasDerivAt_mul_const (k t) (x := u))).const_mul (g t)
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := μ) (F := F) (x₀ := u0) (s := Metric.ball u0 ε) (hs := Metric.ball_mem_nhds u0 ε_pos)
    (bound := bound) (hF_meas := hF_meas) (hF_int := hF_int) (hF'_meas := hF'_meas)
    (h_bound := h_bound) (bound_integrable := bound_int) (h_diff := h_diff)
  have hμ : (fun u : ℂ => ∫ t, F u t ∂μ) =
      fun u => ∫ t in Set.Ici (1 : ℝ), g t * Complex.exp (u * (-(π : ℂ) * (t : ℂ))) :=
    funext fun u => by simp [F, k, μ, μIciOne]
  exact (hμ ▸ h.2.differentiableAt).differentiableWithinAt

lemma J₆'C_differentiableOn : DifferentiableOn ℂ J₆'C rightHalfPlane := by
  obtain ⟨Mψ, hMψ⟩ := MagicFunction.b.PsiBounds.exists_bound_norm_ψS_resToImagAxis_Ici_one
  have h := differentiableOn_integral_Ici_one_exp_neg_pi (M := Mψ)
    (g := fun t => (Complex.I : ℂ) * ψS.resToImagAxis t)
    ((continuousOn_const (c := (Complex.I : ℂ))).mul
      (Function.continuousOn_resToImagAxis_Ici_one_of (F := ψS)
        MagicFunction.b.PsiBounds.continuous_ψS))
    (fun t ht => by simpa [norm_mul] using
      mul_le_mul_of_nonneg_left (hMψ t ht) (norm_nonneg (Complex.I : ℂ)))
  exact (funext J₆'C_eq_integral_Ici_one : J₆'C = _) ▸ h.const_mul (-2 : ℂ)

/-- `bPrimeC` is analytic on the right half-plane. -/
private lemma bPrimeC_analyticOnNhd : AnalyticOnNhd ℂ bPrimeC rightHalfPlane := by
  exact ((((J₁'C_differentiable.fun_add J₂'C_differentiable).fun_add J₃'C_differentiable).fun_add
      J₄'C_differentiable).fun_add J₅'C_differentiable).differentiableOn.fun_add
      J₆'C_differentiableOn |>.analyticOnNhd isOpen_rightHalfPlane

end BPrimeExtension

/-! ## "Another integral" representation for `b'` -/

noncomputable section

open MathlibExt.Geometry.SpherePacking.MagicFunction.FourierEigenfunctions

/-- Complex-parameter integrand for the "another integral" representation of `b'`. -/
private def bAnotherIntegrandC (u : ℂ) (t : ℝ) : ℂ :=
  bAnotherBase t * Complex.exp (-(π : ℂ) * u * (t : ℂ))

/-- Complex-parameter "another integral" associated to `b'`. -/
private def bAnotherIntegralC (u : ℂ) : ℂ :=
  ∫ t in Set.Ioi (0 : ℝ), bAnotherIntegrandC u t

/-- Restriction of `bAnotherIntegralC` to real parameters. -/
private lemma bAnotherIntegralC_ofReal (u : ℝ) :
    bAnotherIntegralC (u : ℂ) =
      ∫ t in Set.Ioi (0 : ℝ), bAnotherBase t * (Real.exp (-π * u * t) : ℂ) :=
  MeasureTheory.setIntegral_congr_fun measurableSet_Ioi
    (fun t _ ↦ by simp [bAnotherIntegrandC, mul_assoc])

def bAnotherRHS (u : ℂ) : ℂ :=
  (-4 * (Complex.I : ℂ)) *
    (Complex.sin ((π : ℂ) * u / 2)) ^ (2 : ℕ) *
      ((144 : ℂ) / ((π : ℂ) * u) + (1 : ℂ) / ((π : ℂ) * (u - 2)) + bAnotherIntegralC u)

lemma bAnotherRHS_analyticOnNhd :
    AnalyticOnNhd ℂ bAnotherRHS ACDomain := by
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hterm1 :
      AnalyticOnNhd ℂ (fun u : ℂ => (144 : ℂ) / ((π : ℂ) * u)) ACDomain :=
    analyticOnNhd_const.div (analyticOnNhd_const.mul analyticOnNhd_id) fun u hu =>
      mul_ne_zero hπ fun h0 =>
        (ne_of_gt (by simpa [rightHalfPlane] using hu.1)) (by simp [h0])
  have hterm2 :
      AnalyticOnNhd ℂ (fun u : ℂ => (1 : ℂ) / ((π : ℂ) * (u - 2))) ACDomain :=
    analyticOnNhd_const.div (analyticOnNhd_const.mul (analyticOnNhd_id.sub analyticOnNhd_const))
      fun u hu => mul_ne_zero hπ (sub_ne_zero.2 (by simpa [Set.mem_singleton_iff] using hu.2))
  unfold bAnotherRHS
  exact analyticOnNhd_sinSq_prefactor_mul (sign := (-4 * (Complex.I : ℂ))) <| by
    exact
      (hterm1.fun_add hterm2).fun_add ((show AnalyticOnNhd ℂ bAnotherIntegralC rightHalfPlane by
        convert analyticOnNhd_integral_base_exp (base := bAnotherBase) continuousOn_bAnotherBase
          (fun u hu ↦ bAnotherBase_integrable_exp (u := u) hu) using 1; rfl).mono
            fun u hu => hu.1)

/--
Analytic-continuation step: extend the "another integral" identity for `b'` from `u > 2` to all
real `0 < u` with `u ≠ 2`.
-/
private theorem bRadial_eq_another_integral_analytic_continuation_of_gt2
    (h_gt2 :
      ∀ r : ℝ, 2 < r →
        b' r =
          (-4 * (Complex.I : ℂ)) *
            (Real.sin (π * r / 2)) ^ (2 : ℕ) *
              ((144 : ℂ) / (π * r) + (1 : ℂ) / (π * (r - 2)) +
                ∫ t in Set.Ioi (0 : ℝ),
                  bAnotherBase t * (Real.exp (-π * r * t) : ℂ)))
    {u : ℝ} (hu : 0 < u) (hu2 : u ≠ 2) :
    b' u =
      (-4 * (Complex.I : ℂ)) *
        (Real.sin (π * u / 2)) ^ (2 : ℕ) *
          ((144 : ℂ) / (π * u) + (1 : ℂ) / (π * (u - 2)) +
            ∫ t in Set.Ioi (0 : ℝ),
              bAnotherBase t * (Real.exp (-π * u * t) : ℂ)) :=
  analytic_continuation_of_gt2
    ⟨bPrimeC, bPrimeC_analyticOnNhd.mono (fun u hu => hu.1), fun u hu _ => by
      simpa [show MagicFunction.b.RealIntegrals.b' u = b' u by
        simpa using (MagicFunction.g.CohnElkies.b'_eq_realIntegrals_b' (u := u) hu.le).symm]
        using bPrimeC_ofReal u⟩
    bAnotherRHS_analyticOnNhd
    (fun u => by
      simp [bAnotherRHS, bAnotherIntegralC_ofReal, sub_eq_add_neg, add_assoc, add_comm,
        mul_assoc])
    h_gt2 hu hu2

/-- For real $u$ and $t$, the complex number
$\big(\psi_I(it) - 144 - e^{2\pi t}\big)\, e^{-\pi u t}$,
where $\psi_I$ is `ψI'`, extended by $0$ off the upper half-plane (so $\psi_I(it) = 0$ for
$t \le 0$); it is the integrand of the second integral representation of `b'`
(`bRadial_eq_another_integral_main`). -/
@[expose] public def bAnotherIntegrand (u t : ℝ) : ℂ :=
  bAnotherBase t * (Real.exp (-π * u * t) : ℂ)

/-- Integrability of the `b` correction integrand `(144 + exp(2πt)) * exp(-πut)`. -/
private lemma bCorr_integrableOn {u : ℝ} (hu : 2 < u) :
    IntegrableOn
      (fun t : ℝ => ((144 : ℂ) + ((Real.exp (2 * π * t) : ℝ) : ℂ)) * Real.exp (-π * u * t))
      (Set.Ioi (0 : ℝ)) :=
  (((integrableOn_exp_neg_pi_mul_Ioi_complex (lt_trans (by norm_num) hu)).const_mul
      (144 : ℂ)).add (integrableOn_exp_two_pi_mul_exp_neg_pi_mul_Ioi_complex hu)).congr <|
    MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ioi fun t _ => by
      simp [-Complex.ofReal_exp, add_mul, mul_assoc]

/-- Evaluation of the `b` correction integral: it equals `144/(πu) + 1/(π(u-2))`. -/
private lemma bCorr_integral_eval {u : ℝ} (hu : 2 < u) :
    (∫ t in Set.Ioi (0 : ℝ),
        ((144 : ℂ) + ((Real.exp (2 * π * t) : ℝ) : ℂ)) * Real.exp (-π * u * t)) =
      (144 : ℂ) / (π * u) + (1 : ℂ) / (π * (u - 2)) := by
  have hu0 : 0 < u := lt_trans (by norm_num) hu
  rw [show (fun t : ℝ => ((144 : ℂ) + ((Real.exp (2 * π * t) : ℝ) : ℂ)) * Real.exp (-π * u * t)) =
        fun t => (144 : ℂ) * (Real.exp (-π * u * t) : ℂ) +
          (Real.exp (2 * π * t) * Real.exp (-π * u * t) : ℂ) from
      funext fun t => by simp [-Complex.ofReal_exp, add_mul, mul_assoc],
    MeasureTheory.integral_add ((integrableOn_exp_neg_pi_mul_Ioi_complex hu0).const_mul (144 : ℂ))
      (integrableOn_exp_two_pi_mul_exp_neg_pi_mul_Ioi_complex hu),
    MeasureTheory.integral_const_mul (μ := (volume : Measure ℝ).restrict (Set.Ioi (0 : ℝ)))
      (144 : ℂ) (fun t : ℝ => (Real.exp (-π * u * t) : ℂ)),
    integral_exp_neg_pi_mul_Ioi_complex (u := u) hu0,
    integral_exp_two_pi_mul_exp_neg_pi_mul_Ioi_complex (u := u) hu]
  push_cast; ring

/-- Decomposition of the `b` Laplace integral into the "another integral" plus the correction
integral. -/
private lemma bLaplaceIntegral_decomp {u : ℝ} (hu : 2 < u) :
    (∫ t in Set.Ioi (0 : ℝ), bLaplaceIntegrand u t) =
      (∫ t in Set.Ioi (0 : ℝ), bAnotherIntegrand u t) + (∫ t in Set.Ioi (0 : ℝ),
        ((144 : ℂ) + ((Real.exp (2 * π * t) : ℝ) : ℂ)) * Real.exp (-π * u * t)) := by
  have hpoint (t : ℝ) : bLaplaceIntegrand u t = bAnotherIntegrand u t +
      ((144 : ℂ) + ((Real.exp (2 * π * t) : ℝ) : ℂ)) * Real.exp (-π * u * t) := by
    simp [bLaplaceIntegrand, bAnotherIntegrand, bAnotherBase, sub_eq_add_neg, add_assoc,
      add_left_comm, add_comm, mul_left_comm, mul_comm, mul_add]
  have hCorrInt := bCorr_integrableOn hu
  have hAnotherInt : IntegrableOn (fun t : ℝ => bAnotherIntegrand u t) (Set.Ioi (0 : ℝ)) := by
    simpa [show (fun t : ℝ => bAnotherIntegrand u t) =
        fun t : ℝ => bLaplaceIntegrand u t -
          ((144 : ℂ) + ((Real.exp (2 * π * t) : ℝ) : ℂ)) * Real.exp (-π * u * t) from
      funext fun t => by simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using
        (eq_sub_of_add_eq (hpoint t).symm)] using
      (bLaplaceIntegral_convergent (u := u) hu).fun_sub hCorrInt
  rw [MeasureTheory.setIntegral_congr_fun (μ := (volume : Measure ℝ)) (s := Set.Ioi (0 : ℝ))
    measurableSet_Ioi (g := fun t : ℝ => bAnotherIntegrand u t +
      ((144 : ℂ) + ((Real.exp (2 * π * t) : ℝ) : ℂ)) * Real.exp (-π * u * t))
    (fun t _ => by simp [hpoint t])]
  exact integral_add hAnotherInt hCorrInt

lemma bRadial_eq_another_integral_of_gt2 {u : ℝ} (hu : 2 < u) : b' u =
    (-4 * (Complex.I : ℂ)) * (Real.sin (π * u / 2)) ^ (2 : ℕ) *
      ((144 : ℂ) / (π * u) + (1 : ℂ) / (π * (u - 2)) +
        ∫ t in Set.Ioi (0 : ℝ), bAnotherIntegrand u t) := by
  rw [show b' u = (-4 * (Complex.I : ℂ)) * (Real.sin (π * u / 2)) ^ (2 : ℕ) *
        (∫ t in Set.Ioi (0 : ℝ), bLaplaceIntegrand u t) from by
      simpa [bLaplaceIntegrand] using bRadial_eq_laplace_psiI_main (u := u) hu,
    bLaplaceIntegral_decomp hu, bCorr_integral_eval hu]
  ring_nf

/-- **Another integral for `b'`.** For real $u > 0$ with $u \ne 2$,

$$b'(u) = -4i \sin^2(\pi u/2) \left(\frac{144}{\pi u} + \frac{1}{\pi (u - 2)}
  + \int_0^\infty \big(\psi_I(it) - 144 - e^{2\pi t}\big)\, e^{-\pi u t}\,dt\right),$$

where $b'$ is the radial profile `b'` of the $-1$ Fourier eigenfunction `b` and $\psi_I$ is
`ψI'`, extended by $0$ off the upper half-plane. This is the representation of
[Via, Proposition 7], with the sign of the prefactor that matches the normalization of `b` in
`bRadial_eq_laplace_psiI_main`. -/
public theorem bRadial_eq_another_integral_main {u : ℝ} (hu : 0 < u) (hu2 : u ≠ 2) :
    b' u = (-4 * (Complex.I : ℂ)) * (Real.sin (π * u / 2)) ^ (2 : ℕ) *
      ((144 : ℂ) / (π * u) + (1 : ℂ) / (π * (u - 2)) + ∫ t in Set.Ioi (0 : ℝ),
        (ψI' ((Complex.I : ℂ) * (t : ℂ)) - (144 : ℂ) - ((Real.exp (2 * π * t)) : ℂ)) *
          Real.exp (-π * u * t)) := by
  simpa [bAnotherIntegrand] using bRadial_eq_another_integral_analytic_continuation_of_gt2
    (h_gt2 := fun r hr => by
      simpa [bAnotherIntegrand] using bRadial_eq_another_integral_of_gt2 (u := r) hr)
    (u := u) hu hu2

end

end MathlibExt.Geometry.SpherePacking.MagicFunction.g.CohnElkies.IntegralReps

namespace MathlibExt.Geometry.SpherePacking.MagicFunction.g.CohnElkies.IntegralReps

open MeasureTheory Real Complex
open MathlibExt.Geometry.SpherePacking.Integration (μIoi0)
open MathlibExt.Geometry.SpherePacking.MagicFunction.FourierEigenfunctions

/-- Pointwise factorisation of the correction integrand into three basis terms. -/
private lemma corrIntegrand_split (u : ℝ) (c36 c8640 c18144 : ℂ) (t : ℝ) :
    (c36 * Real.exp (2 * π * t) - c8640 * t + c18144) * Real.exp (-π * u * t) =
      c36 * (Real.exp (2 * π * t) * Real.exp (-π * u * t) : ℂ) +
        (-c8640) * (t * Real.exp (-π * u * t) : ℂ) +
        c18144 * (Real.exp (-π * u * t) : ℂ) := by
  ring

/-- Final arithmetic simplification combining the three basis integrals with the coefficients
`(36/π²) / (πu), (8640/π) / (πu)², (18144/π²) / (πu - 2π)`. -/
private lemma corrIntegral_arithmetic (u : ℝ) :
    ((36 / (π ^ (2 : ℕ)) : ℝ) : ℂ) * ((1 / (π * (u - 2)) : ℝ) : ℂ) +
        -((8640 / π : ℝ) : ℂ) * ((1 / (π * u) ^ (2 : ℕ) : ℝ) : ℂ) +
        ((18144 / (π ^ (2 : ℕ)) : ℝ) : ℂ) * ((1 / (π * u) : ℝ) : ℂ) =
      (36 : ℂ) / (π ^ (3 : ℕ) * (u - 2)) -
        (8640 : ℂ) / (π ^ (3 : ℕ) * u ^ (2 : ℕ)) + (18144 : ℂ) / (π ^ (3 : ℕ) * u) := by
  push_cast [Complex.ofReal_div, Complex.ofReal_mul]
  field_simp
  ring

/-- Integral of a triple sum is the sum of the integrals, under integrability assumptions. -/
private lemma integral_add_add {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g h : α → ℂ} (hf : Integrable f μ) (hg : Integrable g μ) (hh : Integrable h μ) :
    (∫ x, ((f x + g x) + h x) ∂ μ) =
      (∫ x, f x ∂ μ) + (∫ x, g x ∂ μ) + (∫ x, h x ∂ μ) := by
  simpa [add_assoc, MeasureTheory.integral_add (μ := μ) hf hg] using
    MeasureTheory.integral_add (μ := μ) (hf.add hg) hh

/-- Linearisation: the integral of `(c36 * exp(2πt) - c8640 * t + c18144) * exp(-πut)` over
`Ioi 0` splits as `c36 * I2 + (-c8640) * I1 + c18144 * I0`. -/
private lemma corrIntegral_linearise (u : ℝ) (c36 c8640 c18144 : ℂ)
    (hExpInt : IntegrableOn (fun t : ℝ => (Real.exp (-π * u * t) : ℂ)) (Set.Ioi (0 : ℝ)))
    (hTExpInt : IntegrableOn (fun t : ℝ => (t * Real.exp (-π * u * t) : ℂ)) (Set.Ioi (0 : ℝ)))
    (h2ExpInt : IntegrableOn
        (fun t : ℝ => (Real.exp (2 * π * t) * Real.exp (-π * u * t) : ℂ)) (Set.Ioi (0 : ℝ))) :
    (∫ t in Set.Ioi (0 : ℝ),
        (c36 * Real.exp (2 * π * t) - c8640 * t + c18144) * Real.exp (-π * u * t)) =
      c36 * (∫ t in Set.Ioi (0 : ℝ), (Real.exp (2 * π * t) * Real.exp (-π * u * t) : ℂ)) +
        (-c8640) * (∫ t in Set.Ioi (0 : ℝ), (t * Real.exp (-π * u * t) : ℂ)) +
        c18144 * (∫ t in Set.Ioi (0 : ℝ), (Real.exp (-π * u * t) : ℂ)) := by
  let f0 : ℝ → ℂ := fun t : ℝ => (Real.exp (-π * u * t) : ℂ)
  let f1 : ℝ → ℂ := fun t : ℝ => (t * Real.exp (-π * u * t) : ℂ)
  let f2 : ℝ → ℂ := fun t : ℝ => (Real.exp (2 * π * t) * Real.exp (-π * u * t) : ℂ)
  rw [show (∫ t in Set.Ioi (0 : ℝ),
      (c36 * Real.exp (2 * π * t) - c8640 * t + c18144) * Real.exp (-π * u * t)) =
      ∫ t in Set.Ioi (0 : ℝ), ((c36 * f2 t + (-c8640) * f1 t) + c18144 * f0 t) from
    congrArg (integral (volume.restrict (Set.Ioi 0))) <| by
      funext t; exact corrIntegrand_split u c36 c8640 c18144 t]
  have hI (f : ℝ → ℂ) (hf : IntegrableOn f (Set.Ioi (0 : ℝ))) : Integrable f μIoi0 := by
    simpa [MeasureTheory.IntegrableOn, μIoi0] using hf
  change (∫ t, ((c36 * f2 t + (-c8640) * f1 t) + c18144 * f0 t) ∂ μIoi0) = _
  rw [integral_add_add (μ := μIoi0) ((hI f2 h2ExpInt).const_mul c36)
      ((hI f1 hTExpInt).const_mul (-c8640)) ((hI f0 hExpInt).const_mul c18144),
    integral_const_mul c36 f2, integral_const_mul (-c8640) f1, integral_const_mul c18144 f0]
  rfl

lemma corrIntegral_eval {u : ℝ}
    {c36 c8640 c18144 : ℂ}
    (hc36 : c36 = ((36 / (π ^ (2 : ℕ)) : ℝ) : ℂ))
    (hc8640 : c8640 = ((8640 / π : ℝ) : ℂ))
    (hc18144 : c18144 = ((18144 / (π ^ (2 : ℕ)) : ℝ) : ℂ))
    {corr : ℝ → ℂ}
    (hcorr : corr =
      fun t : ℝ => (c36 * Real.exp (2 * π * t) - c8640 * t + c18144) * Real.exp (-π * u * t))
    (hIexp :
        (∫ t in Set.Ioi (0 : ℝ), (Real.exp (-π * u * t) : ℂ)) = ((1 / (π * u) : ℝ) : ℂ))
    (hItexp : (∫ t in Set.Ioi (0 : ℝ), (t * Real.exp (-π * u * t) : ℂ)) =
        ((1 / (π * u) ^ (2 : ℕ) : ℝ) : ℂ))
    (hI2exp : (∫ t in Set.Ioi (0 : ℝ), (Real.exp (2 * π * t) * Real.exp (-π * u * t) : ℂ)) =
        ((1 / (π * (u - 2)) : ℝ) : ℂ))
    (hExpInt : IntegrableOn (fun t : ℝ => (Real.exp (-π * u * t) : ℂ)) (Set.Ioi (0 : ℝ)))
    (hTExpInt : IntegrableOn (fun t : ℝ => (t * Real.exp (-π * u * t) : ℂ)) (Set.Ioi (0 : ℝ)))
    (h2ExpInt : IntegrableOn
        (fun t : ℝ => (Real.exp (2 * π * t) * Real.exp (-π * u * t) : ℂ)) (Set.Ioi (0 : ℝ))) :
    (∫ t in Set.Ioi (0 : ℝ), corr t) =
      (36 : ℂ) / (π ^ (3 : ℕ) * (u - 2)) -
        (8640 : ℂ) / (π ^ (3 : ℕ) * u ^ (2 : ℕ)) +
          (18144 : ℂ) / (π ^ (3 : ℕ) * u) := by
  rw [hcorr, corrIntegral_linearise u c36 c8640 c18144 hExpInt hTExpInt h2ExpInt,
    hI2exp, hItexp, hIexp, hc36, hc8640, hc18144]
  exact corrIntegral_arithmetic u

/-- Integrability of the `a` correction integrand `(c36 * exp(2πt) - c8640 t + c18144) * exp(-πut)`
on `(0, ∞)` for `u > 2`. -/
private lemma aCorr_integrableOn {u : ℝ} (hu : 2 < u) (c36 c8640 c18144 : ℂ) :
    IntegrableOn (fun t : ℝ =>
        (c36 * Real.exp (2 * π * t) - c8640 * t + c18144) * Real.exp (-π * u * t))
      (Set.Ioi (0 : ℝ)) :=
  (((((integrableOn_exp_two_pi_mul_exp_neg_pi_mul_Ioi_complex hu).const_mul c36).sub
      ((integrableOn_mul_exp_neg_pi_mul_Ioi_complex (lt_trans (by norm_num) hu)).const_mul
        c8640)).add
        ((integrableOn_exp_neg_pi_mul_Ioi_complex (lt_trans (by norm_num) hu)).const_mul
          c18144))).congr <|
    MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ioi fun t _ ↦ by dsimp; ring

/-- The Laplace integral `∫ aLaplaceIntegrand u t` equals the sum of `aAnotherIntegrand u t` and
the correction integral. -/
private lemma aLaplaceIntegral_decomp {u : ℝ} (hu0 : 0 < u) (hu : 2 < u)
    {c36 c8640 c18144 : ℂ} (hc36 : c36 = ((36 / (π ^ (2 : ℕ)) : ℝ) : ℂ))
    (hc8640 : c8640 = ((8640 / π : ℝ) : ℂ))
    (hc18144 : c18144 = ((18144 / (π ^ (2 : ℕ)) : ℝ) : ℂ))
    (corr : ℝ → ℂ)
    (hcorr : corr = fun t : ℝ =>
      (c36 * Real.exp (2 * π * t) - c8640 * t + c18144) * Real.exp (-π * u * t)) :
    (∫ t in Set.Ioi (0 : ℝ), aLaplaceIntegrand u t) =
      (∫ t in Set.Ioi (0 : ℝ), aAnotherIntegrand u t) + (∫ t in Set.Ioi (0 : ℝ), corr t) := by
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi
    (g := fun t : ℝ => aAnotherIntegrand u t + corr t) fun t _ ↦ by
    subst hc36 hc8640 hc18144 hcorr
    simp [-Complex.ofReal_exp, aLaplaceIntegrand, aAnotherIntegrand,
      sub_eq_add_neg, add_left_comm, add_comm, mul_left_comm, mul_comm]
    ring]
  exact integral_add (by simpa [MeasureTheory.IntegrableOn] using
    aAnotherIntegrand_integrable_of_pos hu0)
    (by simpa [MeasureTheory.IntegrableOn, hcorr] using aCorr_integrableOn hu c36 c8640 c18144)

lemma aRadial_eq_another_integral_of_gt2 {u : ℝ} (hu : 2 < u) :
    a' u =
      (4 * (Complex.I : ℂ)) *
        (Real.sin (π * u / 2)) ^ (2 : ℕ) *
          ((36 : ℂ) / (π ^ (3 : ℕ) * (u - 2)) -
            (8640 : ℂ) / (π ^ (3 : ℕ) * u ^ (2 : ℕ)) +
            (18144 : ℂ) / (π ^ (3 : ℕ) * u) +
              aAnotherIntegral u) := by
  have hu0 : 0 < u := lt_trans (by norm_num) hu
  have hLap' : a' u = (4 * (Complex.I : ℂ)) * (Real.sin (π * u / 2)) ^ (2 : ℕ) *
      (∫ t in Set.Ioi (0 : ℝ), aLaplaceIntegrand u t) := by
    simpa [aLaplaceIntegrand, mul_assoc] using aRadial_eq_laplace_phi0_main hu
  set c36 : ℂ := ((36 / (π ^ (2 : ℕ)) : ℝ) : ℂ) with hc36
  set c8640 : ℂ := ((8640 / π : ℝ) : ℂ) with hc8640
  set c18144 : ℂ := ((18144 / (π ^ (2 : ℕ)) : ℝ) : ℂ) with hc18144
  let corr : ℝ → ℂ :=
    fun t : ℝ => (c36 * Real.exp (2 * π * t) - c8640 * t + c18144) * Real.exp (-π * u * t)
  simpa [aAnotherIntegral, aLaplaceIntegral_decomp hu0 hu hc36 hc8640 hc18144 corr rfl,
    show (∫ t in Set.Ioi (0 : ℝ), corr t) =
      (36 : ℂ) / (π ^ (3 : ℕ) * (u - 2)) -
        (8640 : ℂ) / (π ^ (3 : ℕ) * u ^ (2 : ℕ)) + (18144 : ℂ) / (π ^ (3 : ℕ) * u) from
    corrIntegral_eval hc36 hc8640 hc18144 rfl
      (integral_exp_neg_pi_mul_Ioi_complex hu0)
      (integral_mul_exp_neg_pi_mul_Ioi_complex hu0)
      (integral_exp_two_pi_mul_exp_neg_pi_mul_Ioi_complex hu)
      (integrableOn_exp_neg_pi_mul_Ioi_complex hu0)
      (integrableOn_mul_exp_neg_pi_mul_Ioi_complex hu0)
      (integrableOn_exp_two_pi_mul_exp_neg_pi_mul_Ioi_complex hu),
    add_assoc, add_left_comm, add_comm] using hLap'

/-- **Another integral for `a'`.** For real $u > 0$ with $u \ne 2$, $a'(u)$ equals
$4i \sin^2(\pi u/2)$ times

$$\frac{36}{\pi^3 (u - 2)} - \frac{8640}{\pi^3 u^2} + \frac{18144}{\pi^3 u}
  + \int_0^\infty \Big(t^2 \varphi_0(i/t) - \frac{36}{\pi^2} e^{2\pi t} + \frac{8640}{\pi}\, t
  - \frac{18144}{\pi^2}\Big) e^{-\pi u t}\,dt,$$

where $a'$ is the radial profile `a'` of the $+1$ Fourier eigenfunction `a` (so that
$a(x) = a'(\lVert x\rVert^2)$) and $\varphi_0$ is `φ₀''`, extended by $0$ off the upper
half-plane. This is [Via, Proposition 3, (38)] with $r^2 = u$. -/
public theorem aRadial_eq_another_integral_main {u : ℝ} (hu : 0 < u) (hu2 : u ≠ 2) :
    a' u =
      (4 * (Complex.I : ℂ)) *
        (Real.sin (π * u / 2)) ^ (2 : ℕ) *
          ((36 : ℂ) / (π ^ (3 : ℕ) * (u - 2)) -
            (8640 : ℂ) / (π ^ (3 : ℕ) * u ^ (2 : ℕ)) +
            (18144 : ℂ) / (π ^ (3 : ℕ) * u) +
              ∫ t in Set.Ioi (0 : ℝ),
                ((((t ^ (2 : ℕ) : ℝ) : ℂ) * φ₀'' ((Complex.I : ℂ) / (t : ℂ)) -
                        ((36 / (π ^ (2 : ℕ)) : ℝ) : ℂ) * Real.exp (2 * π * t) +
                        ((8640 / π : ℝ) : ℂ) * t -
                        ((18144 / (π ^ (2 : ℕ)) : ℝ) : ℂ)) *
                    Real.exp (-π * u * t))) := by
  simpa [aAnotherIntegrand] using
    aRadial_eq_another_integral_analytic_continuation_of_gt2 (u := u) (hu := hu) (hu2 := hu2)
      fun r hr => by simpa [aAnotherIntegral] using aRadial_eq_another_integral_of_gt2 (u := r) hr

end MathlibExt.Geometry.SpherePacking.MagicFunction.g.CohnElkies.IntegralReps

namespace MathlibExt.Geometry.SpherePacking.MagicFunction.g.CohnElkies

open scoped BigOperators FourierTransform SchwartzMap Topology UpperHalfPlane
open MeasureTheory Real Complex
open MathlibExt.Geometry.SpherePacking.MagicFunction.FourierEigenfunctions
  MathlibExt.Geometry.SpherePacking.MagicFunction.g.CohnElkies.IntegralReps

local notation "ℝ⁸" => EuclideanSpace ℝ (Fin 8)

/-! ## Real-valuedness on the positive imaginary axis -/

private lemma imagAxis_im_eq_zero (F : ℍ → ℂ) (t : ℝ) (ht : 0 < t)
    (hF : ImaginaryAxis.ResToImagAxis.Real F) :
    (F ⟨Complex.I * t, by simp [ht]⟩).im = 0 := by
  simpa [Function.resToImagAxis, ht] using hF t ht

/-- The value `φ₀'' (it)` is real for `t > 0`. -/
private lemma φ₀''_imag_axis_im (t : ℝ) (ht : 0 < t) :
    (φ₀'' ((Complex.I : ℂ) * (t : ℂ))).im = 0 := by
  simpa [φ₀'', ht] using show (φ₀ ⟨Complex.I * t, by simp [ht]⟩).im = 0 by
    set z : ℍ := ⟨Complex.I * t, by simp [ht]⟩
    have hE2 : (E2 z).im = 0 := by simpa [z] using imagAxis_im_eq_zero E2 t ht E₂_imag_axis_real
    have hE4 : (E₄ z).im = 0 := by simpa [z] using imagAxis_im_eq_zero E₄ t ht E₄_imag_axis_real
    have hE6 : (E₆ z).im = 0 := by simpa [z] using imagAxis_im_eq_zero E₆ t ht E₆_imag_axis_real
    have hΔ : (Δ z).im = 0 := by simpa [z] using imagAxis_im_eq_zero Δ t ht Delta_imag_axis_pos.1
    simp [φ₀, z, Complex.div_im, hΔ,
      Discriminant.im_pow_eq_zero_of_im_eq_zero (show ((E2 z) * (E₄ z) - (E₆ z)).im = 0 by
        simp [Complex.sub_im, Complex.mul_im, hE2, hE4, hE6]) 2]

/-- For real $t > 0$, the value $\varphi_0(i/t)$ of `φ₀''` is real:
$\operatorname{Im} \varphi_0(i/t) = 0$. -/
public lemma φ₀''_imag_axis_div_im (t : ℝ) (ht : 0 < t) :
    (φ₀'' ((Complex.I : ℂ) / (t : ℂ))).im = 0 := by
  simpa [div_eq_mul_inv] using (φ₀''_imag_axis_im (t := (1 / t)) (by positivity))

/-- For real $t > 0$, the value $\psi_I(it)$ of `ψI'` is real:
$\operatorname{Im} \psi_I(it) = 0$. -/
public lemma ψI'_imag_axis_im (t : ℝ) (ht : 0 < t) :
    (ψI' ((Complex.I : ℂ) * (t : ℂ))).im = 0 := by
  set z : ℍ := ⟨Complex.I * t, by simp [ht]⟩
  have hH2 : (H₂ ⟨Complex.I * t, by simp [ht]⟩).im = 0 :=
    imagAxis_im_eq_zero H₂ t ht H₂_imag_axis_real
  have hH3 : (H₃ ⟨Complex.I * t, by simp [ht]⟩).im = 0 :=
    imagAxis_im_eq_zero H₃ t ht (by
      simpa [jacobi_identity] using H₂_imag_axis_real.add H₄_imag_axis_real)
  have hH4 : (H₄ ⟨Complex.I * t, by simp [ht]⟩).im = 0 :=
    imagAxis_im_eq_zero H₄ t ht H₄_imag_axis_real
  simpa [ψI', Function.resToImagAxis, ht, z] using show (ψI z).im = 0 by
    rw [ψI_eq]
    simp [z, Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.div_im, hH2, hH3, hH4,
      Discriminant.im_pow_eq_zero_of_im_eq_zero hH2 2,
      Discriminant.im_pow_eq_zero_of_im_eq_zero hH3 2]

/-! ## Integral representation for `𝓕 g` -/

namespace IntegralB

lemma B_mul_exp_eq_decomp {u t : ℝ} (ht : 0 < t) : (B t : ℂ) * Real.exp (-π * u * t) =
    -(aAnotherIntegrand u t) + ((36 / (π ^ (2 : ℕ)) : ℝ) : ℂ) * bAnotherIntegrand u t +
      ((8640 / π : ℝ) : ℂ) * ((t : ℂ) * (Real.exp (-π * u * t) : ℂ)) -
        ((12960 / (π ^ (2 : ℕ)) : ℝ) : ℂ) * (Real.exp (-π * u * t) : ℂ) := by
  have hB : (B t : ℂ) = (-(t ^ (2 : ℕ)) : ℂ) * φ₀'' ((Complex.I : ℂ) / (t : ℂ)) +
      ((36 / (π ^ (2 : ℕ)) : ℝ) : ℂ) * ψI' ((Complex.I : ℂ) * (t : ℂ)) := by
    apply Complex.ext <;> simp [B, φ₀''_imag_axis_div_im (t := t) ht, ψI'_imag_axis_im (t := t) ht]
  simp [hB, aAnotherIntegrand, bAnotherIntegrand, mul_assoc, mul_left_comm, mul_comm]; ring_nf

private lemma integrable_bAnother {u : ℝ} (hu : 0 < u) :
    Integrable (fun t : ℝ => bAnotherIntegrand u t)
      ((volume : Measure ℝ).restrict (Set.Ioi (0 : ℝ))) := by
  simpa [MeasureTheory.IntegrableOn, bAnotherIntegrand, bAnotherBase, mul_assoc] using
    bAnotherBase_integrable_exp hu

lemma integrableOn_B_mul_exp_neg_pi_mul {u : ℝ} (hu : 0 < u) :
    IntegrableOn (fun t : ℝ => (B t : ℂ) * Real.exp (-π * u * t)) (Set.Ioi (0 : ℝ)) :=
  ((((aAnotherIntegrand_integrable_of_pos hu).neg.add ((integrable_bAnother hu).const_mul _)).add
    ((integrableOn_mul_exp_neg_pi_mul_Ioi_complex hu).const_mul _)).sub
    ((integrableOn_exp_neg_pi_mul_Ioi_complex hu).const_mul _)).congr <|
  MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => by
    simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using
      (IntegralB.B_mul_exp_eq_decomp (t := t) ht).symm

lemma integral_B_mul_exp_decomp {u : ℝ} (hu : 0 < u) :
    (∫ t in Set.Ioi (0 : ℝ), (B t : ℂ) * Real.exp (-π * u * t)) =
      -(∫ t in Set.Ioi (0 : ℝ), aAnotherIntegrand u t) +
        ((36 / (π ^ (2 : ℕ)) : ℝ) : ℂ) * (∫ t in Set.Ioi (0 : ℝ), bAnotherIntegrand u t) +
        ((8640 / π : ℝ) : ℂ) * (∫ t in Set.Ioi (0 : ℝ), (t : ℂ) * (Real.exp (-π * u * t) : ℂ)) -
        ((12960 / (π ^ (2 : ℕ)) : ℝ) : ℂ) *
          (∫ t in Set.Ioi (0 : ℝ), (Real.exp (-π * u * t) : ℂ)) := by
  let μ : Measure ℝ := (volume : Measure ℝ).restrict (Set.Ioi (0 : ℝ))
  let f1 : ℝ → ℂ := fun t => -(aAnotherIntegrand u t)
  let f2 : ℝ → ℂ := fun t => ((36 / (π ^ (2 : ℕ)) : ℝ) : ℂ) * bAnotherIntegrand u t
  let f3 : ℝ → ℂ := fun t => ((8640 / π : ℝ) : ℂ) * ((t : ℂ) * (Real.exp (-π * u * t) : ℂ))
  let f4 : ℝ → ℂ := fun t => -((12960 / (π ^ (2 : ℕ)) : ℝ) : ℂ) * (Real.exp (-π * u * t) : ℂ)
  have hf1 : Integrable f1 μ := (aAnotherIntegrand_integrable_of_pos hu).neg
  have hf2 : Integrable f2 μ := (integrable_bAnother hu).const_mul _
  have hf3 : Integrable f3 μ := (integrableOn_mul_exp_neg_pi_mul_Ioi_complex hu).const_mul _
  have hf4 : Integrable f4 μ := by simpa [f4, mul_assoc] using
    (integrableOn_exp_neg_pi_mul_Ioi_complex hu).const_mul (-((12960 / (π ^ (2 : ℕ)) : ℝ) : ℂ))
  have hf23 : Integrable (fun t => f2 t + f3 t) μ := hf2.add hf3
  have hf234 : Integrable (fun t => (f2 t + f3 t) + f4 t) μ := hf23.add hf4
  rw [show (∫ t : ℝ, (B t : ℂ) * Real.exp (-π * u * t) ∂μ) =
        ∫ t : ℝ, (f1 t + ((f2 t + f3 t) + f4 t)) ∂μ from
      MeasureTheory.integral_congr_ae <|
        MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => by
          simpa [f1, f2, f3, f4, sub_eq_add_neg, add_assoc, add_left_comm, add_comm,
            mul_assoc] using IntegralB.B_mul_exp_eq_decomp (t := t) ht,
    MeasureTheory.integral_add hf1 hf234, MeasureTheory.integral_add hf23 hf4,
    MeasureTheory.integral_add hf2 hf3]
  simp only [f1, f2, f3, f4, MeasureTheory.integral_neg, μ, sub_eq_add_neg, add_assoc,
    add_left_comm, add_comm, mul_assoc]
  rw [show (∫ a in Set.Ioi (0 : ℝ), ((36 / π ^ 2 : ℝ) : ℂ) * bAnotherIntegrand u a) =
      ((36 / π ^ 2 : ℝ) : ℂ) * ∫ a in Set.Ioi (0 : ℝ), bAnotherIntegrand u a from
    MeasureTheory.integral_const_mul (μ := volume.restrict (Set.Ioi (0 : ℝ))) _ _,
    show (∫ a in Set.Ioi (0 : ℝ),
        -((12960 / π ^ 2 : ℝ) : ℂ) * (Real.exp (-π * (u * a)) : ℂ)) =
      -((12960 / π ^ 2 : ℝ) : ℂ) *
        ∫ a in Set.Ioi (0 : ℝ), (Real.exp (-π * (u * a)) : ℂ) from
    MeasureTheory.integral_const_mul (μ := volume.restrict (Set.Ioi (0 : ℝ))) _ _,
    show (∫ t in Set.Ioi (0 : ℝ),
        ((8640 / π : ℝ) : ℂ) * ((t : ℂ) * (Real.exp (-π * (u * t)) : ℂ))) =
      ((8640 / π : ℝ) : ℂ) *
        ∫ t in Set.Ioi (0 : ℝ), (t : ℂ) * (Real.exp (-π * (u * t)) : ℂ) from
    MeasureTheory.integral_const_mul (μ := volume.restrict (Set.Ioi (0 : ℝ))) _ _]
  ring

end IntegralB

/-- The Fourier transform of `g` decomposes as a linear combination of `a'(‖x‖²)` and
`b'(‖x‖²)` with constants `(πI)/8640` and `I/(240π)`. -/
private lemma fourier_g_eq_combination (x : ℝ⁸) :
    ((𝓕 g : 𝓢(ℝ⁸, ℂ)) x) =
      ((↑π * I) / 8640 : ℂ) * a' (‖x‖ ^ 2) + (I / (240 * (↑π)) : ℂ) * b' (‖x‖ ^ 2) := by
  change (FourierTransform.fourierCLE ℂ (SchwartzMap ℝ⁸ ℂ) g) x = _
  simp [show FourierTransform.fourierCLE ℂ (SchwartzMap ℝ⁸ ℂ) g =
      ((↑π * I) / 8640) • a + (I / (240 * (↑π))) • b from by
    simp [g, map_sub, map_smul, MagicFunction.a.Fourier.eig_a, MagicFunction.b.Fourier.eig_b,
      -FourierTransform.fourierCLE_apply],
    smul_eq_mul, MagicFunction.FourierEigenfunctions.a, MagicFunction.FourierEigenfunctions.b,
    schwartzMap_multidimensional_of_schwartzMap_real, SchwartzMap.compCLM_apply]

/-- The Fourier-side `a`-integrand at `u`. -/
private noncomputable def fourier_IA (u : ℝ) : ℂ :=
  ∫ t in Set.Ioi (0 : ℝ),
    ((((t ^ (2 : ℕ) : ℝ) : ℂ) * φ₀'' ((Complex.I : ℂ) / (t : ℂ)) -
        ((36 / (π ^ (2 : ℕ)) : ℝ) : ℂ) * Real.exp (2 * π * t) +
        ((8640 / π : ℝ) : ℂ) * t - ((18144 / (π ^ (2 : ℕ)) : ℝ) : ℂ)) * Real.exp (-π * u * t))

/-- The Fourier-side `b`-integrand at `u`. -/
private noncomputable def fourier_IB (u : ℝ) : ℂ :=
  ∫ t in Set.Ioi (0 : ℝ),
    (ψI' ((Complex.I : ℂ) * (t : ℂ)) - (144 : ℂ) - ((Real.exp (2 * π * t)) : ℂ)) *
      Real.exp (-π * u * t)

/-- The `a`-side rewrite: `(πI/8640) · a'(u)` factored as `sin² · (-π/2160) · (...)` plus
the residual integral `fourier_IA u`, using `aRadial_eq_another_integral_main`. -/
private lemma fourier_aTerm {u : ℝ} (hu : 0 < u) (hu2 : u ≠ 2) :
    ((↑π * I) / 8640 : ℂ) * a' u =
      (Real.sin (π * u / 2)) ^ (2 : ℕ) * (-(π / 2160 : ℂ)) *
        ((36 : ℂ) / (π ^ (3 : ℕ) * (u - 2)) - (8640 : ℂ) / (π ^ (3 : ℕ) * u ^ (2 : ℕ)) +
          (18144 : ℂ) / (π ^ (3 : ℕ) * u) + fourier_IA u) := by
  rw [show a' u = (4 * (Complex.I : ℂ)) * (Real.sin (π * u / 2)) ^ (2 : ℕ) *
      ((36 : ℂ) / (π ^ (3 : ℕ) * (u - 2)) - (8640 : ℂ) / (π ^ (3 : ℕ) * u ^ (2 : ℕ)) +
        (18144 : ℂ) / (π ^ (3 : ℕ) * u) + fourier_IA u) from by
    simpa [fourier_IA] using aRadial_eq_another_integral_main hu hu2]
  linear_combination ((Real.sin (π * u / 2)) ^ (2 : ℕ) *
    ((36 : ℂ) / (π ^ (3 : ℕ) * (u - 2)) - (8640 : ℂ) / (π ^ (3 : ℕ) * u ^ (2 : ℕ)) +
      (18144 : ℂ) / (π ^ (3 : ℕ) * u) + fourier_IA u)) *
        (by field_simp; rw [Complex.I_sq]; ring :
          (((↑π * I) / 8640 : ℂ) * (4 * (Complex.I : ℂ))) = -(π / 2160 : ℂ))

/-- The `b`-side rewrite: `(I/(240π)) · b'(u)` factored as `sin² · (1/(60π)) · (...)` plus
the residual integral `fourier_IB u`, using `bRadial_eq_another_integral_main`. -/
private lemma fourier_bTerm {u : ℝ} (hu : 0 < u) (hu2 : u ≠ 2) :
    (I / (240 * (↑π)) : ℂ) * b' u =
      (Real.sin (π * u / 2)) ^ (2 : ℕ) * (1 / (60 * π) : ℂ) *
        ((144 : ℂ) / (π * u) + (1 : ℂ) / (π * (u - 2)) + fourier_IB u) := by
  rw [show b' u = (-4 * (Complex.I : ℂ)) * (Real.sin (π * u / 2)) ^ (2 : ℕ) *
      ((144 : ℂ) / (π * u) + (1 : ℂ) / (π * (u - 2)) + fourier_IB u) from by
    simpa [fourier_IB] using bRadial_eq_another_integral_main hu hu2]
  linear_combination ((Real.sin (π * u / 2)) ^ (2 : ℕ) *
    ((144 : ℂ) / (π * u) + (1 : ℂ) / (π * (u - 2)) + fourier_IB u)) *
    (by field_simp; rw [Complex.I_sq]; ring :
      (((I / (240 * (↑π)) : ℂ)) * (-4 * (Complex.I : ℂ))) = (1 / (60 * π) : ℂ))

/-- The bracket identity: combining the `fourier_IA` and `fourier_IB` factors yields a single
`B`-integral prefactored by `π/2160`. -/
private lemma fourier_bracket {u : ℝ} (hu : 0 < u) :
    (-(π / 2160 : ℂ)) *
        ((36 : ℂ) / (π ^ (3 : ℕ) * (u - 2)) - (8640 : ℂ) / (π ^ (3 : ℕ) * u ^ (2 : ℕ)) +
          (18144 : ℂ) / (π ^ (3 : ℕ) * u) + fourier_IA u) +
      (1 / (60 * π) : ℂ) *
        ((144 : ℂ) / (π * u) + (1 : ℂ) / (π * (u - 2)) + fourier_IB u) =
      (π / 2160 : ℂ) * (∫ t in Set.Ioi (0 : ℝ), (B t : ℂ) * Real.exp (-π * u * t)) := by
  rw [show (∫ t in Set.Ioi (0 : ℝ), (B t : ℂ) * Real.exp (-π * u * t)) =
      -fourier_IA u + ((36 / (π ^ (2 : ℕ)) : ℝ) : ℂ) * fourier_IB u +
        ((8640 / π : ℝ) : ℂ) * (∫ t in Set.Ioi (0 : ℝ), (t : ℂ) * (Real.exp (-π * u * t) : ℂ)) -
        ((12960 / (π ^ (2 : ℕ)) : ℝ) : ℂ) *
          (∫ t in Set.Ioi (0 : ℝ), (Real.exp (-π * u * t) : ℂ)) from by
      simpa [fourier_IA, fourier_IB, aAnotherIntegrand, bAnotherIntegrand]
        using IntegralB.integral_B_mul_exp_decomp hu,
    integral_mul_exp_neg_pi_mul_Ioi_complex hu, integral_exp_neg_pi_mul_Ioi_complex hu]
  push_cast; field_simp; ring

theorem fourier_g_eq_integral_B_of_ne_two {x : ℝ⁸} (hx : 0 < ‖x‖ ^ 2) (hx2 : ‖x‖ ^ 2 ≠ 2) :
    ((𝓕 g : 𝓢(ℝ⁸, ℂ)) x) = (π / 2160 : ℂ) * (Real.sin (π * (‖x‖ ^ 2) / 2)) ^ (2 : ℕ) *
      (∫ t in Set.Ioi (0 : ℝ), (B t : ℂ) * Real.exp (-π * (‖x‖ ^ 2) * t)) := by
  set u : ℝ := ‖x‖ ^ 2
  have hFourier : ((𝓕 g : 𝓢(ℝ⁸, ℂ)) x) =
      ((↑π * I) / 8640 : ℂ) * a' u + (I / (240 * (↑π)) : ℂ) * b' u :=
    fourier_g_eq_combination x
  have hAterm := fourier_aTerm (u := u) hx hx2
  have hBterm := fourier_bTerm (u := u) hx hx2
  have hBracket := fourier_bracket (u := u) hx
  simpa [u, mul_assoc] using show ((𝓕 g : 𝓢(ℝ⁸, ℂ)) x) =
      (π / 2160 : ℂ) * (Real.sin (π * u / 2)) ^ (2 : ℕ) *
        (∫ t in Set.Ioi (0 : ℝ), (B t : ℂ) * Real.exp (-π * u * t)) by
    rw [hFourier, hAterm, hBterm]; grind only

/-- Bound the norm of `∫ B(t) · exp(-π u t)` by the `u = 2` integral, uniformly for `u ≥ 2`. -/
private lemma B_integral_norm_le {u : ℝ} (hu : 2 ≤ u) :
    ‖∫ t in Set.Ioi (0 : ℝ), (B t : ℂ) * Real.exp (-π * u * t)‖ ≤
      ∫ t in Set.Ioi (0 : ℝ), ‖(B t : ℂ) * Real.exp (-π * (2 : ℝ) * t)‖ :=
  norm_integral_le_of_norm_le
    (by simpa using (IntegralB.integrableOn_B_mul_exp_neg_pi_mul (u := 2) (by positivity)).norm)
    <| MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => by
      rw [norm_mul, norm_mul, Complex.norm_of_nonneg (Real.exp_pos _).le,
        Complex.norm_of_nonneg (Real.exp_pos _).le]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (norm_nonneg _)
      nlinarith [Real.pi_pos, mul_le_mul_of_nonneg_right hu ht.le]

/-- For a sequence `useq` of values `> 2` tending to `2`, the corresponding RHS of
`fourier_g_eq_integral_B_of_ne_two` tends to zero. -/
private lemma fourier_g_integral_B_RHS_tendsto_zero {useq : ℕ → ℝ}
    (huseq_gt2 : ∀ n, 2 < useq n) (huseq_to2 : Filter.Tendsto useq Filter.atTop (𝓝 (2 : ℝ))) :
    Filter.Tendsto (fun n : ℕ => (π / 2160 : ℂ) *
        (Real.sin (π * (useq n) / 2)) ^ (2 : ℕ) *
          (∫ t in Set.Ioi (0 : ℝ), (B t : ℂ) * Real.exp (-π * (useq n) * t)))
      Filter.atTop (𝓝 (0 : ℂ)) := by
  set M : ℝ := ∫ t in Set.Ioi (0 : ℝ), ‖(B t : ℂ) * Real.exp (-π * (2 : ℝ) * t)‖
  refine (tendsto_zero_iff_norm_tendsto_zero).2 <|
    squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_)
      ((tendsto_const_nhds.mul (show Filter.Tendsto (fun n : ℕ =>
          (Real.sin (π * (useq n) / 2)) ^ (2 : ℕ)) Filter.atTop (𝓝 (0 : ℝ)) by
        simpa [Function.comp_def] using
          (show ContinuousAt (fun u : ℝ => (Real.sin (π * u / 2)) ^ (2 : ℕ)) (2 : ℝ)
            by fun_prop).tendsto.comp huseq_to2)).trans (by simp) :
        Filter.Tendsto (fun n : ℕ => (‖(π / 2160 : ℂ)‖ * M) *
          (Real.sin (π * (useq n) / 2)) ^ (2 : ℕ)) Filter.atTop (𝓝 (0 : ℝ)))
  rw [norm_mul, norm_mul,
    show ‖((Real.sin (π * (useq n) / 2)) ^ (2 : ℕ) : ℂ)‖ =
        (Real.sin (π * (useq n) / 2)) ^ (2 : ℕ) by
      simpa [pow_two] using Complex.norm_of_nonneg (sq_nonneg (Real.sin (π * (useq n) / 2))),
    mul_right_comm]
  gcongr; exact B_integral_norm_le (huseq_gt2 n).le

/-- For $x \in \mathbb{R}^8$ with $\lVert x\rVert^2 > 0$, the Fourier transform $\hat g$ of the
magic function `g` satisfies

$$\hat g(x) = \frac{\pi}{2160} \sin^2\Big(\frac{\pi \lVert x\rVert^2}{2}\Big)
  \int_0^\infty B(t)\, e^{-\pi \lVert x\rVert^2 t}\,dt,$$

where $B(t) = -t^2 \operatorname{Re} \varphi_0(i/t) + \frac{36}{\pi^2} \operatorname{Re} \psi_I(it)$
is `B` [Via, (70)]. -/
public theorem fourier_g_eq_integral_B {x : ℝ⁸} (hx : 0 < ‖x‖ ^ 2) :
    ((𝓕 g : 𝓢(ℝ⁸, ℂ)) x) = (π / 2160 : ℂ) * (Real.sin (π * (‖x‖ ^ 2) / 2)) ^ (2 : ℕ) *
      (∫ t in Set.Ioi (0 : ℝ), (B t : ℂ) * Real.exp (-π * (‖x‖ ^ 2) * t)) := by
  by_cases hx2 : ‖x‖ ^ 2 = 2
  swap
  · exact fourier_g_eq_integral_B_of_ne_two (x := x) hx hx2
  -- Approximate `x` by a sequence `xseq n = (1 + 1/(n+1)) • x` with `‖xseq n‖ ^ 2 > 2`.
  let c : ℕ → ℝ := fun n => 1 + 1 / ((n : ℝ) + 1)
  let xseq : ℕ → ℝ⁸ := fun n => (c n) • x
  have hxseq : Filter.Tendsto xseq Filter.atTop (𝓝 x) := by
    simpa [xseq] using (show Filter.Tendsto c Filter.atTop (𝓝 (1 : ℝ)) by
      simpa [c] using tendsto_const_nhds.add
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))).smul_const x
  let useq : ℕ → ℝ := fun n => ‖xseq n‖ ^ 2
  have huseq_gt2 (n : ℕ) : 2 < useq n := by
    rw [show useq n = (c n) ^ (2 : ℕ) * (‖x‖ ^ 2) by
      simp [useq, xseq, norm_smul, abs_of_pos (by positivity : (0 : ℝ) < c n), pow_two,
        mul_assoc, mul_left_comm, mul_comm], hx2]
    nlinarith [sq_nonneg (c n - 1), (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1))]
  have huseq_to2 : Filter.Tendsto useq Filter.atTop (𝓝 (2 : ℝ)) := by
    simpa [useq, hx2, Function.comp_def] using
      ((by continuity : Continuous (fun y : ℝ⁸ => ‖y‖ ^ 2)).tendsto x).comp hxseq
  rw [tendsto_nhds_unique (((SchwartzMap.continuous (𝓕 g : 𝓢(ℝ⁸, ℂ))).tendsto x).comp hxseq)
    ((Filter.tendsto_congr fun n => fourier_g_eq_integral_B_of_ne_two (x := xseq n)
      ((by norm_num : (0:ℝ) < 2).trans (huseq_gt2 n)) (huseq_gt2 n).ne').mpr
        (fourier_g_integral_B_RHS_tendsto_zero huseq_gt2 huseq_to2))]
  simp [hx2]

/-! ## Cohn-Elkies sign conditions -/

noncomputable section

private lemma complex_eq_ofReal_of_im_eq_zero (z : ℂ) (hz : z.im = 0) : z = (z.re : ℂ) :=
  Complex.ext rfl (by simp [hz])

/-- Real part of `φ₀'' (I / t)` in terms of `FReal` and the imaginary-axis restriction of `Δ`. -/
private lemma phi0''_re_I_div (t : ℝ) (ht : 0 < t) :
    (φ₀'' ((Complex.I : ℂ) / (t : ℂ))).re =
      (FReal (1 / t)) / (Δ.resToImagAxis (1 / t)).re := by
  set s : ℝ := 1 / t
  have hs : 0 < s := one_div_pos.2 ht
  let z : ℍ := ⟨Complex.I * s, by simp [hs]⟩
  have hz : (z : ℂ) = (Complex.I : ℂ) / (t : ℂ) := by simp [z, s, div_eq_mul_inv]
  calc (φ₀'' ((Complex.I : ℂ) / (t : ℂ))).re
      = (φ₀ z).re := by simpa [hz] using congrArg Complex.re (φ₀''_coe_upperHalfPlane z)
    _ = ((F z) / (Δ z)).re := by simp [φ₀, F]
    _ = ((FReal s : ℂ) / (Δ.resToImagAxis s)).re := by
        simp [show F z = (FReal s : ℂ) by
          simpa [Function.resToImagAxis, hs, z] using F_eq_FReal (t := s) hs,
          show Δ z = Δ.resToImagAxis s by simp [Function.resToImagAxis, hs, z]]
    _ = ((FReal s : ℂ) / ((Δ.resToImagAxis s).re : ℂ)).re := by
        rw [complex_eq_ofReal_of_im_eq_zero _ (Delta_imag_axis_pos.1 s hs)]; rfl
    _ = (FReal s) / (Δ.resToImagAxis s).re := by rw [← Complex.ofReal_div]; simp
    _ = (FReal (1 / t)) / (Δ.resToImagAxis (1 / t)).re := by simp [s]

/-- Real part of `ψS` on the imaginary axis, written using `GReal` and `Δ`. -/
private lemma ψS_resToImagAxis_re (s : ℝ) (hs : 0 < s) :
    (ψS.resToImagAxis s).re = -(2⁻¹ * GReal s) / (Δ.resToImagAxis s).re := by
  let z : ℍ := ⟨Complex.I * s, by simp [hs]⟩
  calc (ψS.resToImagAxis s).re
      = ((-(1 / 2 : ℂ)) * (G.resToImagAxis s) / (Δ.resToImagAxis s)).re := by
        simpa using congrArg Complex.re (show ψS.resToImagAxis s =
            (-(1 / 2 : ℂ)) * (G.resToImagAxis s) / (Δ.resToImagAxis s) by
          simpa [Function.resToImagAxis, hs, z] using show
              ψS z = (-(1 / 2 : ℂ)) * (G z) / (Δ z) by
            rw [MagicFunction.b.PsiBounds.ψS_apply_eq_factor z]
            simp [G, show Δ z = (H₂ z * H₃ z * H₄ z) ^ 2 / (256 : ℂ) by
              simpa [mul_assoc] using discriminant_eq_H₂_H₃_H₄ z]
            field_simp [H₂_ne_zero z, H₃_ne_zero z, H₄_ne_zero z]; ring_nf)
    _ = ((-(1 / 2 : ℂ)) * (GReal s : ℂ) / (Δ.resToImagAxis s)).re := by
        simp [show G.resToImagAxis s = (GReal s : ℂ) by
          simpa [GReal] using G_eq_GReal (t := s) hs]
    _ = ((-(1 / 2 : ℂ)) * (GReal s : ℂ) / ((Δ.resToImagAxis s).re : ℂ)).re := by
        rw [complex_eq_ofReal_of_im_eq_zero _ (Delta_imag_axis_pos.1 s hs)]; rfl
    _ = (-(1 / 2 : ℝ)) * (GReal s) / (Δ.resToImagAxis s).re := by simp
    _ = -(2⁻¹ * GReal s) / (Δ.resToImagAxis s).re := by simp [div_eq_mul_inv, mul_assoc]

/-- Relate `ψI' (I * t)` to `ψS` at `1 / t` via the slash-action symmetry. -/
private lemma ψI'_re_mul_I (t : ℝ) (ht : 0 < t) :
    (ψI' ((Complex.I : ℂ) * (t : ℂ))).re =
      -(t ^ (2 : ℕ)) * (ψS.resToImagAxis (1 / t)).re := by
  set s : ℝ := 1 / t
  have hψS' : ψS.resToImagAxis s = ((-(s ^ (2 : ℕ)) : ℝ) : ℂ) * ψI.resToImagAxis t := by
    simpa [ψS, show (1 / s) = t by simp [s], zpow_ofNat, pow_two,
      mul_assoc, mul_left_comm, mul_comm] using
      ImaginaryAxis.resToImagAxis_slash_S (F := ψI) (k := (-2 : ℤ)) (t := s) (one_div_pos.2 ht)
  have hts : (t ^ (2 : ℕ)) * (s ^ (2 : ℕ)) = (1 : ℝ) := by
    simp [s, ht.ne', pow_two, div_eq_mul_inv, mul_assoc, mul_comm]
  have hψIaxis : ψI.resToImagAxis t = ((-(t ^ (2 : ℕ)) : ℝ) : ℂ) * ψS.resToImagAxis s :=
    calc ψI.resToImagAxis t
        = ((t ^ (2 : ℕ) * s ^ (2 : ℕ) : ℝ) : ℂ) * ψI.resToImagAxis t := by simp [hts]
      _ = ((-(t ^ (2 : ℕ)) : ℝ) : ℂ) * ψS.resToImagAxis s := by
          simpa [mul_assoc, mul_left_comm, mul_comm] using
            (congrArg (fun w : ℂ => ((-(t ^ (2 : ℕ)) : ℝ) : ℂ) * w) hψS').symm
  calc (ψI' ((Complex.I : ℂ) * (t : ℂ))).re
      = (ψI.resToImagAxis t).re := by simp [ψI', Function.resToImagAxis, ht]
    _ = (-(t ^ (2 : ℕ)) : ℝ) * (ψS.resToImagAxis s).re := by
      rw [hψIaxis]
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    _ = -(t ^ (2 : ℕ)) * (ψS.resToImagAxis (1 / t)).re := by simp [s]

/-- Rewrite `A t` as a quotient involving `FReal`, `GReal`, and `Δ` on the imaginary axis. -/
private lemma A_eq_neg_mul_FG_div_Delta (t : ℝ) (ht : 0 < t) :
    A t = (-(t ^ (2 : ℕ))) *
      ((FReal (1 / t) + 18 * π ^ (-2 : ℤ) * GReal (1 / t)) / (Δ.resToImagAxis (1 / t)).re) := by
  set s : ℝ := 1 / t
  have hs : 0 < s := one_div_pos.2 ht
  rw [show A t = (-(t ^ (2 : ℕ))) * (FReal s / (Δ.resToImagAxis s).re) -
        (36 / (π ^ (2 : ℕ)) : ℝ) * (-(t ^ (2 : ℕ)) * (ψS.resToImagAxis s).re) by
      simp [A, show (φ₀'' ((Complex.I : ℂ) / (t : ℂ))).re = FReal s / (Δ.resToImagAxis s).re by
        simpa [s] using phi0''_re_I_div (t := t) ht,
        show (ψI' ((Complex.I : ℂ) * (t : ℂ))).re = -(t ^ (2 : ℕ)) * (ψS.resToImagAxis s).re by
          simpa [s] using ψI'_re_mul_I (t := t) ht],
    ψS_resToImagAxis_re (s := s) hs]
  field_simp [ne_of_gt (Delta_imag_axis_pos.2 s hs)]; ring

/-- Rewrite `B t` as a quotient involving `FReal`, `GReal`, and `Δ` on the imaginary axis. -/
private lemma B_eq_neg_mul_FG_div_Delta (t : ℝ) (ht : 0 < t) :
    B t = (-(t ^ (2 : ℕ))) *
      ((FReal (1 / t) - 18 * π ^ (-2 : ℤ) * GReal (1 / t)) / (Δ.resToImagAxis (1 / t)).re) := by
  set s : ℝ := 1 / t
  have hs : 0 < s := one_div_pos.2 ht
  rw [show B t = (-(t ^ (2 : ℕ))) * (FReal s / (Δ.resToImagAxis s).re) +
        (36 / (π ^ (2 : ℕ)) : ℝ) * (-(t ^ (2 : ℕ)) * (ψS.resToImagAxis s).re) by
      simp [B, show (φ₀'' ((Complex.I : ℂ) / (t : ℂ))).re = FReal s / (Δ.resToImagAxis s).re by
        simpa [s] using phi0''_re_I_div (t := t) ht,
        show (ψI' ((Complex.I : ℂ) * (t : ℂ))).re = -(t ^ (2 : ℕ)) * (ψS.resToImagAxis s).re by
          simpa [s] using ψI'_re_mul_I (t := t) ht],
    ψS_resToImagAxis_re (s := s) hs]
  field_simp [ne_of_gt (Delta_imag_axis_pos.2 s hs)]; ring

end

/-- Pointwise decomposition of the kernel `A t`. -/
private lemma A_eq_decomposition {t : ℝ} (ht : t ∈ Set.Ioi (0 : ℝ)) :
    (A t : ℂ) = (-(t ^ (2 : ℕ)) : ℂ) * φ₀'' ((Complex.I : ℂ) / (t : ℂ)) +
      (-(36 / (π ^ (2 : ℕ)) : ℝ) : ℂ) * ψI' ((Complex.I : ℂ) * (t : ℂ)) := by
  apply Complex.ext <;> simp [A, sub_eq_add_neg, φ₀''_imag_axis_div_im t ht,
    ψI'_imag_axis_im t ht]

/-- The kernel `A`-integral splits into the (negative of the) `a`-Laplace integrand and a
multiple of the `b`-Laplace integrand. -/
private lemma A_integral_split {u : ℝ} (hu : 2 < u) :
    (∫ t in Set.Ioi (0 : ℝ), (A t : ℂ) * Real.exp (-π * u * t)) =
      -(∫ t in Set.Ioi (0 : ℝ),
          ((t ^ (2 : ℕ) : ℝ) : ℂ) * φ₀'' ((Complex.I : ℂ) / (t : ℂ)) * Real.exp (-π * u * t)) +
        (-(36 / (π ^ (2 : ℕ)) : ℝ) : ℂ) *
          ∫ t in Set.Ioi (0 : ℝ),
            ψI' ((Complex.I : ℂ) * (t : ℂ)) * Real.exp (-π * u * t) := by
  set IA : ℂ := ∫ t in Set.Ioi (0 : ℝ),
    ((t ^ (2 : ℕ) : ℝ) : ℂ) * φ₀'' ((Complex.I : ℂ) / (t : ℂ)) * Real.exp (-π * u * t)
  set IB : ℂ := ∫ t in Set.Ioi (0 : ℝ),
    ψI' ((Complex.I : ℂ) * (t : ℂ)) * Real.exp (-π * u * t)
  have hset : (∫ t in Set.Ioi (0 : ℝ), (A t : ℂ) * Real.exp (-π * u * t)) =
      ∫ t in Set.Ioi (0 : ℝ), (((-(t ^ (2 : ℕ)) : ℂ) * φ₀'' ((Complex.I : ℂ) / (t : ℂ)) +
        (-(36 / (π ^ (2 : ℕ)) : ℝ) : ℂ) * ψI' ((Complex.I : ℂ) * (t : ℂ))) *
        Real.exp (-π * u * t)) :=
    MeasureTheory.setIntegral_congr_fun (μ := (volume : Measure ℝ)) (s := Set.Ioi (0 : ℝ))
      measurableSet_Ioi (fun t ht => by simp [A_eq_decomposition ht])
  rw [hset]
  have hIntA : IntegrableOn (fun t : ℝ => ((t ^ (2 : ℕ) : ℝ) : ℂ) *
      φ₀'' ((Complex.I : ℂ) / (t : ℂ)) * Real.exp (-π * u * t)) (Set.Ioi (0 : ℝ)) := by
    simpa [MagicFunction.g.CohnElkies.IntegralReps.aLaplaceIntegrand, mul_assoc] using
      (MagicFunction.g.CohnElkies.IntegralReps.aLaplaceIntegral_convergent (u := u) hu)
  have hIntB : IntegrableOn (fun t : ℝ => ψI' ((Complex.I : ℂ) * (t : ℂ)) *
      Real.exp (-π * u * t)) (Set.Ioi (0 : ℝ)) := by
    simpa [MagicFunction.g.CohnElkies.IntegralReps.bLaplaceIntegrand] using
      (MagicFunction.g.CohnElkies.IntegralReps.bLaplaceIntegral_convergent (u := u) hu)
  set c : ℂ := (-(36 / (π ^ (2 : ℕ)) : ℝ) : ℂ)
  have hsplit : (fun t : ℝ => (((-(t ^ (2 : ℕ)) : ℂ) * φ₀'' ((Complex.I : ℂ) / (t : ℂ)) +
      c * ψI' ((Complex.I : ℂ) * (t : ℂ))) * Real.exp (-π * u * t))) =
      fun t : ℝ => -(((t ^ (2 : ℕ) : ℝ) : ℂ) * φ₀'' ((Complex.I : ℂ) / (t : ℂ)) *
        Real.exp (-π * u * t)) +
        c * (ψI' ((Complex.I : ℂ) * (t : ℂ)) * Real.exp (-π * u * t)) := by
    funext t; grind only [Complex.ofReal_pow]
  rw [hsplit]
  have hIntA'' : Integrable (fun t : ℝ =>
      -(((t ^ (2 : ℕ) : ℝ) : ℂ) * φ₀'' ((Complex.I : ℂ) / (t : ℂ)) * Real.exp (-π * u * t)))
      ((volume : Measure ℝ).restrict (Set.Ioi (0 : ℝ))) := hIntA.neg
  have hIntB'' : Integrable (fun t : ℝ =>
      c * (ψI' ((Complex.I : ℂ) * (t : ℂ)) * Real.exp (-π * u * t)))
      ((volume : Measure ℝ).restrict (Set.Ioi (0 : ℝ))) := hIntB.const_mul c
  change (∫ t : ℝ, -(((t ^ (2 : ℕ) : ℝ) : ℂ) * φ₀'' ((Complex.I : ℂ) / (t : ℂ)) *
      Real.exp (-π * u * t)) + c * (ψI' ((Complex.I : ℂ) * (t : ℂ)) * Real.exp (-π * u * t)) ∂
      ((volume : Measure ℝ).restrict (Set.Ioi (0 : ℝ)))) = -IA + c * IB
  rw [MeasureTheory.integral_add hIntA'' hIntB'']
  simp only [IA, IB, c, mul_assoc, MeasureTheory.integral_neg]
  rw [show (∫ a in Set.Ioi (0 : ℝ),
        -((36 / π ^ 2 : ℝ) : ℂ) * (ψI' (Complex.I * ↑a) * (Real.exp (-π * (u * a)) : ℂ))) =
      -((36 / π ^ 2 : ℝ) : ℂ) * ∫ a in Set.Ioi (0 : ℝ),
        ψI' (Complex.I * ↑a) * (Real.exp (-π * (u * a)) : ℂ) from
    MeasureTheory.integral_const_mul (μ := volume.restrict (Set.Ioi 0)) _ _]

/-- Algebraic identity combining the `a` and `b` prefactors into the `gRadial` constants. -/
private lemma gRadial_coef_combine {u : ℝ} (IA IB : ℂ) :
    ((↑π * Complex.I) / 8640 : ℂ) *
        ((4 * (Complex.I : ℂ)) * (Real.sin (π * u / 2)) ^ (2 : ℕ) * IA) +
      (-(Complex.I / (240 * (↑π)) : ℂ)) *
        ((-4 * (Complex.I : ℂ)) * (Real.sin (π * u / 2)) ^ (2 : ℕ) * IB) =
      (π / 2160 : ℂ) * (Real.sin (π * u / 2)) ^ (2 : ℕ) *
        (-IA + (-(36 / (π ^ (2 : ℕ)) : ℝ) : ℂ) * IB) := by
  have hcoefA :
      ((↑π * Complex.I) / 8640 : ℂ) * (4 * (Complex.I : ℂ)) = -(π / 2160 : ℂ) := by
    ring_nf; simp; ring
  have hcoefB :
      (-(Complex.I / (240 * (↑π)) : ℂ)) * (-4 * (Complex.I : ℂ)) = -(1 / (60 * π) : ℂ) := by
    field_simp [show (π : ℂ) ≠ 0 by exact_mod_cast Real.pi_ne_zero]; ring_nf; simp
  have h36 : (π / 2160 : ℂ) * (-(36 / (π ^ (2 : ℕ)) : ℝ) : ℂ) = (-(1 / (60 * π)) : ℂ) := by
    exact_mod_cast show (π / 2160 : ℝ) * (-(36 / (π ^ (2 : ℕ)) : ℝ)) = -(1 / (60 * π)) by
      field_simp [Real.pi_ne_zero]; norm_num
  grind only

/-- For real $u > 2$, the radial profile $g_0$ = `gRadial` of the magic function `g` (so that
$g(x) = g_0(\lVert x\rVert^2)$) satisfies

$$g_0(u) = \frac{\pi}{2160} \sin^2(\pi u/2) \int_0^\infty A(t)\, e^{-\pi u t}\,dt,$$

where $A(t) = -t^2 \operatorname{Re} \varphi_0(i/t) - \frac{36}{\pi^2} \operatorname{Re} \psi_I(it)$
is `A` [Via, (62)]. -/
public theorem gRadial_eq_integral_A {u : ℝ} (hu : 2 < u) : gRadial u =
    (π / 2160 : ℂ) * (Real.sin (π * u / 2)) ^ (2 : ℕ) *
    (∫ t in Set.Ioi (0 : ℝ), (A t : ℂ) * Real.exp (-π * u * t)) := by
  set IA : ℂ := ∫ t in Set.Ioi (0 : ℝ),
    ((t ^ (2 : ℕ) : ℝ) : ℂ) * φ₀'' ((Complex.I : ℂ) / (t : ℂ)) * Real.exp (-π * u * t)
  set IB : ℂ := ∫ t in Set.Ioi (0 : ℝ),
    ψI' ((Complex.I : ℂ) * (t : ℂ)) * Real.exp (-π * u * t)
  have ha' : a' u = (4 * (Complex.I : ℂ)) * (Real.sin (π * u / 2)) ^ (2 : ℕ) * IA := by
    simpa [IA, mul_assoc] using
      MagicFunction.g.CohnElkies.IntegralReps.aRadial_eq_laplace_phi0_main (u := u) hu
  have hb' : b' u = (-4 * (Complex.I : ℂ)) * (Real.sin (π * u / 2)) ^ (2 : ℕ) * IB := by
    simpa [IB, mul_assoc] using
      MagicFunction.g.CohnElkies.IntegralReps.bRadial_eq_laplace_psiI_main (u := u) hu
  have hg : gRadial u =
      ((↑π * Complex.I) / 8640 : ℂ) * a' u - (Complex.I / (240 * (↑π)) : ℂ) * b' u := by
    simp [gRadial, sub_eq_add_neg, smul_eq_mul]
  have hA_integral : (∫ t in Set.Ioi (0 : ℝ), (A t : ℂ) * Real.exp (-π * u * t)) =
      -IA + (-(36 / (π ^ (2 : ℕ)) : ℝ) : ℂ) * IB := A_integral_split (u := u) hu
  have hmain := gRadial_coef_combine (u := u) IA IB
  simp_all

private lemma integral_Ioi_ofReal_mul_exp (u : ℝ) (f : ℝ → ℝ) :
    (∫ t in Set.Ioi (0 : ℝ), (f t : ℂ) * Real.exp (-π * u * t)) =
      ((∫ t in Set.Ioi (0 : ℝ), f t * Real.exp (-π * u * t) : ℝ) : ℂ) := by
  simpa [Complex.ofReal_mul, mul_left_comm, mul_comm, mul_assoc] using
    (integral_ofReal (μ := (volume : Measure ℝ).restrict (Set.Ioi (0 : ℝ))) (𝕜 := ℂ)
      (f := fun t : ℝ => f t * Real.exp (-π * u * t)))

/-- For $x \in \mathbb{R}^8$ with $\lVert x\rVert^2 \ge 2$, the magic function `g` satisfies
$\operatorname{Re} g(x) \le 0$ [Via, Theorem 3, (3)]. -/
public theorem g_nonpos_of_norm_sq_ge_two (x : ℝ⁸) (hx : 2 ≤ ‖x‖ ^ 2) : (g x).re ≤ 0 := by
  rw [g_apply_eq_gRadial_norm_sq]
  refine (isClosed_Iic.preimage
      (Complex.continuous_re.comp (SchwartzMap.continuous gRadial))).closure_subset_iff.2
    (fun u' hu' => ?_) (by simpa [closure_Ioi] using hx : ‖x‖ ^ 2 ∈ closure (Set.Ioi (2 : ℝ)))
  have hEqReal : gRadial u' = (((π / 2160 : ℝ) * (Real.sin (π * u' / 2)) ^ (2 : ℕ) *
      ∫ t in Set.Ioi (0 : ℝ), A t * Real.exp (-π * u' * t) : ℝ) : ℂ) := by
    rw [gRadial_eq_integral_A (u := u') hu', integral_Ioi_ofReal_mul_exp u' A]; push_cast; ring
  have hA_neg : ∀ {t : ℝ}, 0 < t → A t < 0 := fun {t} ht => by
    set s : ℝ := 1 / t
    have hs : 0 < s := one_div_pos.2 ht
    have hA : A t = (-(t ^ (2 : ℕ))) *
        ((FReal s + 18 * π ^ (-2 : ℤ) * GReal s) / (Δ.resToImagAxis s).re) := by
      simpa [s] using A_eq_neg_mul_FG_div_Delta (t := t) ht
    simpa [hA] using mul_neg_of_neg_of_pos (neg_lt_zero.2 (pow_pos ht 2))
      (div_pos (FReal_add_mul_GReal_pos (t := s) hs) (Delta_imag_axis_pos.2 s hs))
  exact (congrArg Complex.re hEqReal).le.trans (mul_nonpos_of_nonneg_of_nonpos (by positivity)
    (MeasureTheory.setIntegral_nonpos (μ := (volume : Measure ℝ)) (s := Set.Ioi (0 : ℝ))
      measurableSet_Ioi fun t ht =>
        mul_nonpos_of_nonpos_of_nonneg (hA_neg ht).le (Real.exp_pos _).le))

/-- For every $x \in \mathbb{R}^8$, the Fourier transform $\hat g$ of the magic function `g`
satisfies $\operatorname{Re} \hat g(x) \ge 0$ [Via, Theorem 3, (4)]. -/
public theorem fourier_g_nonneg : ∀ x : ℝ⁸, (𝓕 g x).re ≥ 0 := fun x => by
  by_cases hx : x = 0
  · subst hx
    have h0 : (𝓕 g (0 : ℝ⁸)) = (1 : ℂ) := by
      simpa [FourierTransform.fourierCLE_apply, SchwartzMap.fourier_coe] using
        (fourier_g_zero : FourierTransform.fourierCLE ℂ (SchwartzMap ℝ⁸ ℂ) g 0 = 1)
    simp [h0]
  · have hx' : 0 < ‖x‖ ^ 2 := by positivity
    set u : ℝ := ‖x‖ ^ 2 with hu
    set IB : ℝ := ∫ t in Set.Ioi (0 : ℝ), B t * Real.exp (-π * u * t)
    set s : ℝ := (π / 2160 : ℝ) * (Real.sin (π * u / 2)) ^ (2 : ℕ)
    have hEqReal : (𝓕 g x) = ((s * IB : ℝ) : ℂ) := by
      rw [show 𝓕 g x = _ from fourier_g_eq_integral_B (x := x) hx', ← hu,
        integral_Ioi_ofReal_mul_exp u B]
      push_cast [s]; ring
    have hB_pos : ∀ {t : ℝ}, 0 < t → 0 < B t := fun {t} ht => by
      set sB : ℝ := 1 / t
      have hsB : 0 < sB := one_div_pos.2 ht
      have hΔpos : 0 < (Δ.resToImagAxis sB).re := (Delta_imag_axis_pos).2 sB hsB
      have hB :
          B t = (-(t ^ (2 : ℕ))) *
            ((FReal sB - 18 * π ^ (-2 : ℤ) * GReal sB) / (Δ.resToImagAxis sB).re) := by
        simpa [sB] using (B_eq_neg_mul_FG_div_Delta (t := t) ht)
      simpa [hB] using mul_pos_of_neg_of_neg (neg_lt_zero.2 (pow_pos ht _))
        (div_neg_of_neg_of_pos (FReal_sub_mul_GReal_neg (t := sB) hsB) hΔpos)
    have hIntegral : 0 ≤ IB :=
      MeasureTheory.setIntegral_nonneg (μ := (volume : Measure ℝ)) (s := Set.Ioi (0 : ℝ))
        measurableSet_Ioi fun t ht =>
          mul_nonneg (hB_pos ht).le (Real.exp_pos _).le
    rw [ge_iff_le, congrArg Complex.re hEqReal]
    exact mul_nonneg (by change 0 ≤ (π / 2160 : ℝ) * _; positivity) hIntegral

end MathlibExt.Geometry.SpherePacking.MagicFunction.g.CohnElkies
