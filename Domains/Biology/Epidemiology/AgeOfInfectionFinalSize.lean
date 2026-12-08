/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Domains.Biology.Epidemiology.EarlyEpidemicFinalSize
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Topology.Order.MonotoneConvergence


/-!
# Final-size relation for the age-of-infection model with arbitrary stage durations

The definitions `R0`, `incidence`, `forceOfInfection` and `IsSolution` describe the reproduction
number, incidence and susceptible equation of the age-of-infection model.

For a population of size `N > 0`, an infectiousness kernel nonnegative at nonnegative ages and
integrable on `(0, ∞)`, and a positive antitone susceptible solution on all real times with
continuous integrable derivative and positive limits `S₀` and `S∞` at `-∞` and `∞`,
`final_size_relation` proves `ln(S₀/S∞) = R₀ (S₀ - S∞)/N`. When `S₀ = N`, the attack fraction
satisfies `1 - Z = exp(-R₀ Z)`, whose root in `(0, 1)` exists uniquely exactly when `R₀ > 1`.

The proof integrates incidence and computes the integrated force of infection by convolution
with the kernel extended by zero to negative ages. Antitonicity bounds susceptibles below by
their positive final limit, so the logarithmic derivative is integrable. Integrating it gives
the identity, and exponentiation gives the normalized equation. The existing final-size root
API supplies supercritical existence and uniqueness; the strict exponential tangent inequality
proves the converse threshold.

Sources: J. Ma and D. J. D. Earn, "Generality of the final size formula for an epidemic of a
newly invading infectious disease", Bull. Math. Biol. 68 (2006) 679–702,
https://doi.org/10.1007/s11538-005-9047-7; F. Brauer, "Mathematical epidemiology: past,
present, and future", Infect. Dis. Model. 2 (2017) 113–127, Section 5.1, Eqs. (4)–(5),
https://doi.org/10.1016/j.idm.2017.02.001; W. O. Kermack and A. G. McKendrick, "A contribution
to the mathematical theory of epidemics", Proc. R. Soc. Lond. A 115 (1927) 700–721,
https://doi.org/10.1098/rspa.1927.0118.
-/

@[expose] public section

namespace WantedExt.Biology.Epidemiology.AgeOfInfectionFinalSizeWanted

open MeasureTheory Filter Set
open scoped Topology

/-- The basic reproduction number `R₀ = ∫₀^∞ A(τ) dτ`: the total infectiousness exerted by one
infected individual over its whole infection history (Ma and Earn 2006; Brauer 2017, §5.1).
Here `A` is any real function, and the integral is `0` when `A` is not integrable on `(0, ∞)`.
Ma and Earn define `R₀ = βT`, with `T` the mean infectious period (Section 6, Theorem 6.1), and
`R₀ = ∑ βᵢ Tᵢ` for `n` stages (Eq. (14)). -/
noncomputable def R0 (A : ℝ → ℝ) : ℝ :=
  ∫ τ in Ioi 0, A τ

/-- The incidence `ι(s) = -S'(s)`: new infections per unit time. -/
noncomputable def incidence (S : ℝ → ℝ) (s : ℝ) : ℝ :=
  -deriv S s

/-- The force of infection `F(t) = (1/N) ∫_{-∞}^t A(t - s) ι(s) ds` on each susceptible at time
`t`: the infectiousness-weighted past incidence, spread over the population of size `N`. -/
noncomputable def forceOfInfection (N : ℝ) (A S : ℝ → ℝ) (t : ℝ) : ℝ :=
  (1 / N) * ∫ s in Iic t, A (t - s) * incidence S s

/-- `(A, S)` solves the age-of-infection (Kermack–McKendrick) model with population size `N`:
susceptibles are depleted at rate `S'(t) = -F(t) S(t)` for all times `t`. -/
structure IsSolution (N : ℝ) (A S : ℝ → ℝ) : Prop where
  /-- Susceptibles are infected at the force-of-infection rate. -/
  hasDerivAt_susceptible : ∀ t, HasDerivAt S (-forceOfInfection N A S t * S t) t

open scoped Convolution

private theorem force_eq_convolution (N : ℝ) (A S : ℝ → ℝ) (t : ℝ) :
    forceOfInfection N A S t = (1 / N) *
      (incidence S ⋆[ContinuousLinearMap.mul ℝ ℝ] (Ici 0).indicator A) t := by
  have hi : (fun s => incidence S s * (Ici 0).indicator A (t - s)) =
      (Iic t).indicator (fun s => A (t - s) * incidence S s) := by
    funext s
    by_cases hs : s ≤ t
    · have ht : 0 ≤ t - s := sub_nonneg.mpr hs
      simp [Set.indicator, hs, ht, mul_comm]
    · have ht : ¬0 ≤ t - s := by linarith
      simp [Set.indicator, hs, ht]
  rw [convolution_mul, hi, integral_indicator measurableSet_Iic]
  rfl

private theorem integrated_force (N : ℝ) (A S : ℝ → ℝ)
    (hA : IntegrableOn A (Ioi 0)) (hS : Integrable (deriv S)) :
    (∫ t, forceOfInfection N A S t) = (1 / N) * (∫ t, incidence S t) * R0 A := by
  have hK : Integrable ((Ici 0).indicator A) :=
    ((integrableOn_Ici_iff_integrableOn_Ioi (f := A)).mpr hA).integrable_indicator measurableSet_Ici
  have hi : Integrable (incidence S) := hS.neg
  have heq : forceOfInfection N A S = fun t => (1 / N) *
      (incidence S ⋆[ContinuousLinearMap.mul ℝ ℝ] (Ici 0).indicator A) t :=
    funext (force_eq_convolution N A S)
  rw [heq]
  rw [integral_const_mul, integral_convolution (ContinuousLinearMap.mul ℝ ℝ) hi hK,
    integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi]
  simp only [ContinuousLinearMap.mul_apply', R0]
  ring

private theorem positive_root_threshold (R : ℝ) (hR_nonneg : 0 ≤ R) :
    ((∃! Z, 0 < Z ∧ Z < 1 ∧ 1 - Z = Real.exp (-(R * Z))) ↔ 1 < R) := by
  constructor
  · rintro ⟨Z, ⟨hZ, _, heq⟩, _⟩
    have hRpos : 0 < R := by
      by_contra hn
      have hzero : R = 0 := le_antisymm (not_lt.mp hn) hR_nonneg
      simp only [hzero, zero_mul, neg_zero, Real.exp_zero] at heq
      linarith
    have hne : -(R * Z) ≠ 0 := neg_ne_zero.mpr (mul_pos hRpos hZ).ne'
    have ht := Real.add_one_lt_exp hne
    rw [← heq] at ht
    nlinarith
  · intro hR
    refine ⟨MathlibExt.Biology.Epidemiology.EarlyEpidemicFinalSize.finalSizeRoot R,
      ⟨MathlibExt.Biology.Epidemiology.EarlyEpidemicFinalSize.finalSizeRoot_pos hR,
        MathlibExt.Biology.Epidemiology.EarlyEpidemicFinalSize.finalSizeRoot_lt_one hR,
        MathlibExt.Biology.Epidemiology.EarlyEpidemicFinalSize.one_sub_finalSizeRoot hR⟩,
      fun Z hZ => ?_⟩
    exact MathlibExt.Biology.Epidemiology.EarlyEpidemicFinalSize.eq_finalSizeRoot hR hZ.1 hZ.2.2

/-- **Final-size relation** (Ma and Earn 2006; Brauer 2017, §5.1, final size relation):
along a solution of the age-of-infection model in a population of size `N > 0` with
infectiousness `A(τ) ≥ 0` at infection ages `τ ≥ 0` and `R₀ < ∞`, positive antitone susceptibles
of continuous integrable derivative, `S(t) → S₀ > 0` as `t → -∞` and `S(t) → S∞ > 0` as `t → ∞`,
`ln(S₀/S∞) = R₀ (S₀ - S∞)/N`. Moreover, when `S₀ = N` the attack fraction `Z = 1 - S∞/N`
satisfies `1 - Z = e^{-R₀ Z}`, and that equation has a unique root in `(0, 1)` if and only
if `R₀ > 1`. Ma and Earn prove `Z = 1 - e^{-R₀ Z}` (Eq. (5), population normalised to 1) in the
limit of a vanishing initial number of infectives, with `R₀ = βT` (Theorem 6.1) and, for `n`
stages, `R₀ = ∑ βᵢ Tᵢ` (Theorem 7.1, Eq. (14)).

Sources: J. Ma and D. J. D. Earn, Bull. Math. Biol. 68 (2006) 679–702,
https://doi.org/10.1007/s11538-005-9047-7; F. Brauer, Infect. Dis. Model. 2 (2017) 113–127,
https://doi.org/10.1016/j.idm.2017.02.001. -/
public theorem final_size_relation (N : ℝ) (A S : ℝ → ℝ) (hN : 0 < N)
    (hA_nonneg : ∀ τ, 0 ≤ τ → 0 ≤ A τ) (hA : IntegrableOn A (Ioi 0))
    (hsol : IsSolution N A S) (hS_pos : ∀ t, 0 < S t)
    (hS_anti : Antitone S) (hS_deriv : Continuous (deriv S))
    (hS_int : Integrable (deriv S))
    {S₀ Sinf : ℝ} (hS₀ : Tendsto S atBot (𝓝 S₀)) (hS₀pos : 0 < S₀)
    (hS : Tendsto S atTop (𝓝 Sinf)) (hSinf : 0 < Sinf) :
    Real.log (S₀ / Sinf) = R0 A * (S₀ - Sinf) / N ∧
      (S₀ = N →
        1 - (1 - Sinf / N) = Real.exp (-(R0 A * (1 - Sinf / N))) ∧
          ((∃! Z, 0 < Z ∧ Z < 1 ∧ 1 - Z = Real.exp (-(R0 A * Z))) ↔ 1 < R0 A)) := by
  have hi : (∫ t, incidence S t) = S₀ - Sinf := by
    have hd := integral_of_hasDerivAt_of_tendsto
      (fun t => (hsol.hasDerivAt_susceptible t).differentiableAt.hasDerivAt)
      hS_int hS₀ hS
    change (∫ t, -deriv S t) = S₀ - Sinf
    rw [integral_neg, hd]
    ring
  have hFi := integrated_force N A S hA hS_int
  have hSc : Continuous S := continuous_iff_continuousAt.mpr
    (fun t => (hsol.hasDerivAt_susceptible t).continuousAt)
  have hQ : Integrable (fun t => deriv S t / S t) :=
    (hS_int.norm.div_const Sinf).mono'
      (hS_deriv.div hSc (fun t => (hS_pos t).ne')).aestronglyMeasurable
      (Eventually.of_forall fun t => by
        rw [norm_div, Real.norm_of_nonneg (hS_pos t).le]
        exact div_le_div_of_nonneg_left (norm_nonneg _) hSinf (hS_anti.le_of_tendsto hS t))
  have hlog : ∀ t, HasDerivAt (fun t => Real.log (S t)) (deriv S t / S t) t :=
    fun t => (hsol.hasDerivAt_susceptible t).differentiableAt.hasDerivAt.log (hS_pos t).ne'
  have hquot : (fun t => deriv S t / S t) = fun t => -forceOfInfection N A S t := by
    funext t
    rw [(hsol.hasDerivAt_susceptible t).deriv, mul_div_cancel_right₀ _ (hS_pos t).ne']
  have hlog₀ : Tendsto (fun t => Real.log (S t)) atBot (𝓝 (Real.log S₀)) :=
    (Real.continuousAt_log hS₀pos.ne').tendsto.comp hS₀
  have hlog_inf : Tendsto (fun t => Real.log (S t)) atTop (𝓝 (Real.log Sinf)) :=
    (Real.continuousAt_log hSinf.ne').tendsto.comp hS
  have hl := integral_of_hasDerivAt_of_tendsto hlog hQ hlog₀ hlog_inf
  rw [hquot, integral_neg, hFi, hi] at hl
  have hidentity : Real.log (S₀ / Sinf) = R0 A * (S₀ - Sinf) / N := by
    rw [Real.log_div hS₀pos.ne' hSinf.ne']
    calc
      Real.log S₀ - Real.log Sinf = (1 / N) * (S₀ - Sinf) * R0 A := by linarith
      _ = R0 A * (S₀ - Sinf) / N := by ring
  have hR : 0 ≤ R0 A := setIntegral_nonneg measurableSet_Ioi
    (fun τ hτ => hA_nonneg τ hτ.le)
  refine ⟨hidentity, fun hinit => ⟨?_, positive_root_threshold (R0 A) hR⟩⟩
  have hratio : 0 < Sinf / N := div_pos hSinf hN
  have hlogs : Real.log (Sinf / N) = -(R0 A * (1 - Sinf / N)) := by
    rw [Real.log_div hSinf.ne' hN.ne']
    rw [hinit, Real.log_div hN.ne' hSinf.ne'] at hidentity
    have hn : R0 A * (N - Sinf) / N = R0 A * (1 - Sinf / N) := by
      field_simp
    rw [hn] at hidentity
    linarith
  simpa only [sub_sub_cancel] using
    (Real.exp_log hratio).symm.trans (congrArg Real.exp hlogs)

end WantedExt.Biology.Epidemiology.AgeOfInfectionFinalSizeWanted
