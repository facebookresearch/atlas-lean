/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Process.HittingTime
public import MathlibExt.Probability.OrnsteinUhlenbeck
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import MathlibExt.Probability.OrnsteinUhlenbeckFirstPassage
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The Siegert formula: mean firing time of the noisy leaky integrate-and-fire neuron

The subthreshold voltage of a leaky integrate-and-fire neuron driven by white noise is the
Ornstein–Uhlenbeck process `τ dV = (μ - V) dt + σ √τ dW`, reset to `V₀ < θ` after each spike.
Siegert's formula gives the mean first passage time from `V₀` to the threshold `θ`:
`T = τ √π ∫_{(V₀-μ)/σ}^{(θ-μ)/σ} e^{u²} (1 + erf u) du`. With a refractory period `T_r`, the
stationary firing rate of the renewal spike train is `1 / (T_r + T)`; that renewal step is not
restated here.

The voltage is written as `V(t) = μ + (V₀ - μ) e^{-t/τ} + X(t)`, where `X` is an
Ornstein–Uhlenbeck process started at `0` with rate `1/τ` and noise amplitude `σ / √τ`
(`ProbabilityTheory.IsOrnsteinUhlenbeckFromZero` in `MathlibExt.Probability.OrnsteinUhlenbeck`,
which fixes the finite-dimensional laws), with continuous paths. The deterministic leaky
integrate-and-fire first hit is `Domains.Biology.Biophysics.IntegrateAndFire.FirstHit`.

## Main results

* `integral_firingTime`: the **Siegert formula**. For `τ > 0`, `σ > 0` and `V₀ < θ`, the firing
  time is finite almost surely, its finite value is integrable, and its mean is
  `siegertTime τ μ σ V₀ θ`.

## Implementation notes

The declarations keep the full names they had as wanted statements in
`WantedExt.Biology.Neuroscience.SiegertFormulaWanted`. In the proof, `V - μ` is the
Ornstein–Uhlenbeck path `(V₀ - μ) e^{-t/τ} + X t`, and
`F(z) = τ √π ∫_{z/σ}^{(θ-μ)/σ} e^{u²} (1 + erf u) du` satisfies
`ouGen (1/τ) (σ/√τ) F' F'' = -1` and `F (θ - μ) = 0`. Below the threshold it is nonnegative and
grows at most linearly, because `e^{x²} (1 + erf x) ≤ 1` for `x ≤ 0` (from
`1 + erf x = (2/√π) ∫_{-∞}^x e^{-s²} ds`). The verification theorem
`ProbabilityTheory.IsOrnsteinUhlenbeckFromZero.integral_hittingAfter` then gives the mean.

The proof is derived here. The source below derives the formula from the backward equation,
assuming that the passage-time moments exist (p. 14); here `F` solves its first-moment equation
((39), p. 13) for `V - μ`, and optional stopping of Dynkin's martingale turns that into the mean.

## References

* [K. Kreutz-Delgado, *Mean Time-to-Fire for the Noisy LIF Neuron: A detailed derivation of the
  Siegert Formula* (§2.6, (51), p. 18)][kreutzdelgado2015meantime], the formula for its process
  `dX = (m - κX) dt + s dW` (writing `m` and `s` for its drift constant and noise amplitude),
  which is `V` here for `κ = 1/τ`, `m = μ/τ` and `s = σ / √τ`. The note (p. 16) credits the
  formula to A. J. F. Siegert, *On the first passage time probability problem*, Phys. Rev. 81
  (1951), 617–623.
-/

@[expose] public section

namespace WantedExt.Biology.Neuroscience.SiegertFormulaWanted

open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The **error function** `erf u = (2/√π) ∫_0^u e^{-s²} ds`. -/
noncomputable def erf (u : ℝ) : ℝ :=
  2 / √π * ∫ s in (0 : ℝ)..u, exp (-s ^ 2)

-- the Siegert integrand
private noncomputable def sg (u : ℝ) : ℝ := exp (u ^ 2) * (1 + erf u)

private lemma hasDerivAt_erf (u : ℝ) : HasDerivAt erf (2 / √π * exp (-u ^ 2)) u := by
  have hc : Continuous fun s : ℝ => exp (-s ^ 2) := by fun_prop
  exact ((hc.integral_hasStrictDerivAt 0 u).hasDerivAt).const_mul _

private lemma continuous_erf : Continuous erf :=
  continuous_iff_continuousAt.2 fun u => (hasDerivAt_erf u).continuousAt

private lemma hasDerivAt_sg (u : ℝ) : HasDerivAt sg (2 * u * sg u + 2 / √π) u := by
  have h1 : HasDerivAt (fun u : ℝ => exp (u ^ 2)) (exp (u ^ 2) * (2 * u)) u := by
    have := (hasDerivAt_pow 2 u).exp
    convert this using 1
    push_cast; ring
  have h2 := h1.mul ((hasDerivAt_erf u).const_add 1)
  have he : exp (u ^ 2) * (2 / √π * exp (-u ^ 2)) = 2 / √π := by
    rw [mul_left_comm, ← exp_add]; simp
  refine h2.congr_deriv ?_
  rw [he]
  simp only [sg]
  ring

private lemma continuous_sg : Continuous sg := by
  unfold sg; exact (by fun_prop : Continuous fun u : ℝ => exp (u ^ 2)).mul
    (continuous_const.add continuous_erf)

-- `∫_{-∞}^0 e^{-s²} = √π / 2`
private lemma integral_Iic_zero : ∫ s in Iic (0 : ℝ), exp (-s ^ 2) = √π / 2 := by
  have h := integral_gaussian_Ioi 1
  simp only [neg_mul, one_mul, div_one] at h
  rw [← h]
  have := integral_comp_neg_Ioi 0 (fun s : ℝ => exp (-s ^ 2))
  simp only [neg_zero, neg_sq] at this
  exact this.symm

private lemma integrable_exp_neg_sq : Integrable (fun s : ℝ => exp (-s ^ 2)) := by
  simpa using integrable_exp_neg_mul_sq (b := 1) one_pos

-- `1 + erf x = (2/√π) ∫_{-∞}^x e^{-s²}`
private lemma one_add_erf (x : ℝ) : 1 + erf x = 2 / √π * ∫ s in Iic x, exp (-s ^ 2) := by
  have hpi : 0 < √π := Real.sqrt_pos.2 pi_pos
  have hint : ∀ a : ℝ, IntegrableOn (fun s : ℝ => exp (-s ^ 2)) (Iic a) :=
    fun a => integrable_exp_neg_sq.integrableOn
  have hsplit := intervalIntegral.integral_Iic_sub_Iic (hint 0) (hint x)
  rw [erf, ← hsplit, integral_Iic_zero]
  field_simp
  ring

private lemma integral_Iic_exp_neg_sub_sq (x : ℝ) :
    ∫ s in Iic x, exp (-(s - x) ^ 2) = √π / 2 := by
  have A := measurableEmbedding_addRight (G := ℝ) (-x)
  have h := A.setIntegral_map (μ := volume) (fun u : ℝ => exp (-u ^ 2)) (Iic 0)
  rw [map_add_right_eq_self volume (-x)] at h
  have hpre : (fun s : ℝ => s + -x) ⁻¹' Iic 0 = Iic x := by
    ext s; simp [← sub_eq_add_neg]
  rw [hpre, integral_Iic_zero] at h
  simpa [sub_eq_add_neg] using h.symm

private lemma one_add_erf_nonneg (x : ℝ) : 0 ≤ 1 + erf x := by
  rw [one_add_erf]
  exact mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Iic fun _ _ => (exp_pos _).le)

private lemma sg_nonneg (x : ℝ) : 0 ≤ sg x := mul_nonneg (exp_pos _).le (one_add_erf_nonneg x)

-- For `x ≤ 0`, `e^{x²} (1 + erf x) ≤ 1`.
private lemma sg_le_one {x : ℝ} (hx : x ≤ 0) : sg x ≤ 1 := by
  have hpi : 0 < √π := Real.sqrt_pos.2 pi_pos
  have hle : ∫ s in Iic x, exp (-s ^ 2) ≤ exp (-x ^ 2) * (√π / 2) := by
    rw [← integral_Iic_exp_neg_sub_sq x, ← integral_const_mul]
    refine setIntegral_mono_on integrable_exp_neg_sq.integrableOn
      ((integrable_exp_neg_sq.comp_sub_right x).integrableOn.const_mul _)
      measurableSet_Iic fun s hs => ?_
    rw [← exp_add]
    refine exp_le_exp.2 ?_
    have := mem_Iic.1 hs
    nlinarith
  unfold sg
  rw [one_add_erf]
  calc exp (x ^ 2) * (2 / √π * ∫ s in Iic x, exp (-s ^ 2)) ≤
      exp (x ^ 2) * (2 / √π * (exp (-x ^ 2) * (√π / 2))) := by gcongr
    _ = 1 := by
      rw [show exp (x ^ 2) * (2 / √π * (exp (-x ^ 2) * (√π / 2))) =
        exp (x ^ 2) * exp (-x ^ 2) * (2 / √π * (√π / 2)) by ring, ← exp_add]
      field_simp; simp

-- `erf x ≤ 2x/√π` for `x ≥ 0`.
private lemma erf_le {x : ℝ} (hx : 0 ≤ x) : erf x ≤ 2 / √π * x := by
  unfold erf
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc ∫ s in (0 : ℝ)..x, exp (-s ^ 2) ≤ ∫ s in (0 : ℝ)..x, (1 : ℝ) :=
        intervalIntegral.integral_mono_on hx
          ((by fun_prop : Continuous fun s : ℝ => exp (-s ^ 2)).intervalIntegrable _ _)
          intervalIntegrable_const fun s _ => exp_le_one_iff.2 (by nlinarith [sq_nonneg s])
    _ = x := by simp

-- A uniform bound on `(-∞, b]`.
private lemma sg_le (b : ℝ) {x : ℝ} (hx : x ≤ b) :
    sg x ≤ max 1 (exp (b ^ 2) * (1 + 2 / √π * |b|)) := by
  rcases le_total x 0 with h0 | h0
  · exact (sg_le_one h0).trans (le_max_left _ _)
  · refine le_trans ?_ (le_max_right _ _)
    unfold sg
    have hb : 0 ≤ b := h0.trans hx
    have h1 : exp (x ^ 2) ≤ exp (b ^ 2) := exp_le_exp.2 (by nlinarith)
    have h2 : 1 + erf x ≤ 1 + 2 / √π * |b| := by
      have := erf_le h0
      rw [abs_of_nonneg hb]
      nlinarith [Real.sqrt_pos.2 pi_pos, (by positivity : (0 : ℝ) ≤ 2 / √π)]
    exact mul_le_mul h1 h2 (one_add_erf_nonneg x) (exp_pos _).le

/-- **Siegert's mean firing time.** The integral
`τ √π ∫_{(V₀-μ)/σ}^{(θ-μ)/σ} e^{u²} (1 + erf u) du` of all real `τ`, `μ`, `σ`, `V₀` and `θ`. It is
the mean firing time on the domain of `integral_firingTime`: `τ > 0`, `σ > 0` and `V₀ < θ`.
Outside that domain it need not be a time: for `τ > 0`, `σ > 0` and `V₀ > θ` the integrand is
positive and the bounds are reversed, so the value is negative. -/
noncomputable def siegertTime (τ μ σ V₀ θ : ℝ) : ℝ :=
  τ * √π * ∫ u in (V₀ - μ) / σ..(θ - μ) / σ, exp (u ^ 2) * (1 + erf u)

/-- **Membrane voltage**: `V(t, ω) = μ + (V₀ - μ) e^{-t/τ} + X(t, ω)`. In general
`V(0, ω) = V₀ + X(0, ω)`, which equals the initial voltage `V₀` when `X(0, ω) = 0`. -/
noncomputable def voltage (τ μ V₀ : ℝ) (X : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  μ + (V₀ - μ) * exp (-(t : ℝ) / τ) + X t ω

/-- The **firing time** (first-passage infimum): Mathlib's `hittingAfter` of the membrane voltage
`V(t)` to `[θ, ∞)` starting from `0`, taking values in `WithTop ℝ≥0` (`⊤` if the hit set
`{t ≥ 0 | θ ≤ V(t)}` is empty). For an arbitrary path this is the infimum of the hit set (not
necessarily attained at that time for discontinuous paths); for continuous paths it is the first
time `V(t) ≥ θ`. -/
noncomputable def firingTime (τ μ V₀ θ : ℝ) (X : ℝ≥0 → Ω → ℝ) : Ω → WithTop ℝ≥0 :=
  hittingAfter (voltage τ μ V₀ X) (Set.Ici θ) 0

/-- The finite value of the firing time as a real number (`untopD 0`: `0` on the event that the
neuron never fires). -/
noncomputable def firingTimeValue (τ μ V₀ θ : ℝ) (X : ℝ≥0 → Ω → ℝ) (ω : Ω) : ℝ :=
  (WithTop.untopD (0 : ℝ≥0) (firingTime τ μ V₀ θ X ω) : ℝ≥0)

-- the primitive of the Siegert integrand
private noncomputable def sgPrim (x : ℝ) : ℝ := ∫ u in (0 : ℝ)..x, sg u

private lemma hasDerivAt_sgPrim (x : ℝ) : HasDerivAt sgPrim (sg x) x :=
  (continuous_sg.integral_hasStrictDerivAt 0 x).hasDerivAt

private lemma integral_sg_eq (a b : ℝ) : ∫ u in a..b, sg u = sgPrim b - sgPrim a := by
  simp only [sgPrim]
  rw [intervalIntegral.integral_interval_sub_left (continuous_sg.intervalIntegrable _ _)
    (continuous_sg.intervalIntegrable _ _)]

/-- **Siegert formula** (Siegert 1951). Let `P` be a probability measure, `τ > 0`, `σ > 0`,
`V₀ < θ`, and let `X` be an Ornstein–Uhlenbeck process started at `0` with rate `1/τ` and noise
amplitude `σ / √τ` under `P`, every path of which is continuous. Then the firing time of
`V(t) = μ + (V₀ - μ) e^{-t/τ} + X(t)` at threshold `θ` (with values in `WithTop ℝ≥0`) is finite
almost surely, its finite value `firingTimeValue` is integrable, and its mean is
`τ √π ∫_{(V₀-μ)/σ}^{(θ-μ)/σ} e^{u²} (1 + erf u) du`.

The instance `_hP` is part of the statement but unused: `hX` already makes `P` a probability
measure.

Sources: A. J. F. Siegert, "On the first passage time probability problem", Phys. Rev. 81
(1951) 617–623; "Mean time-to-fire for the noisy LIF neuron: a detailed derivation of the
Siegert formula", arXiv:1501.04032. -/
theorem integral_firingTime (P : Measure Ω) [_hP : IsProbabilityMeasure P]
    (τ μ σ V₀ θ : ℝ) (hτ : 0 < τ) (hσ : 0 < σ) (hV₀ : V₀ < θ) (X : ℝ≥0 → Ω → ℝ)
    (hX : IsOrnsteinUhlenbeckFromZero (1 / τ) (σ / √τ) X P)
    (hcont : ∀ ω, Continuous fun t => X t ω) :
    (∀ᵐ ω ∂P, firingTime τ μ V₀ θ X ω ≠ ⊤) ∧
      Integrable (firingTimeValue τ μ V₀ θ X) P ∧
      ∫ ω, firingTimeValue τ μ V₀ θ X ω ∂P = siegertTime τ μ σ V₀ θ := by
  have hpi : 0 < √π := Real.sqrt_pos.2 pi_pos
  have hsτ : 0 < √τ := Real.sqrt_pos.2 hτ
  set y := θ - μ
  set x₀ := V₀ - μ
  have hxy : x₀ < y := by simp only [x₀, y]; linarith
  set F : ℝ → ℝ := fun z => τ * √π * (sgPrim (y / σ) - sgPrim (z / σ))
  set F' : ℝ → ℝ := fun z => -(τ * √π * sg (z / σ) / σ)
  set F'' : ℝ → ℝ := fun z => -(τ * √π * (2 * (z / σ) * sg (z / σ) + 2 / √π) / σ ^ 2)
  have hdiv : ∀ z, HasDerivAt (fun z : ℝ => z / σ) (1 / σ) z := fun z =>
    (hasDerivAt_id z).div_const σ
  have hF : ∀ z, HasDerivAt F (F' z) z := fun z => by
    have h := ((hasDerivAt_sgPrim (z / σ)).comp z (hdiv z)).const_sub (sgPrim (y / σ))
    have h2 := h.const_mul (τ * √π)
    refine h2.congr_deriv ?_
    simp only [F']
    field_simp
  have hF' : ∀ z, HasDerivAt F' (F'' z) z := fun z => by
    have h := ((hasDerivAt_sg (z / σ)).comp z (hdiv z)).const_mul (τ * √π) |>.div_const σ |>.neg
    refine h.congr_deriv ?_
    simp only [F'']
    field_simp
  have hF''c : Continuous F'' := by
    have := continuous_sg
    simp only [F'']
    fun_prop
  -- the generator identity
  have hgen : ∀ z ≤ y, OrnsteinUhlenbeck.ouGen (1 / τ) (σ / √τ) F' F'' z = -1 := fun z _ => by
    simp only [OrnsteinUhlenbeck.ouGen, F', F'']
    rw [div_pow, Real.sq_sqrt hτ.le]
    field_simp
    ring
  have hFy : F y = 0 := by simp [F]
  have hF0 : ∀ z ≤ y, 0 ≤ F z := fun z hz => by
    simp only [F]
    rw [← integral_sg_eq]
    refine mul_nonneg (by positivity) (intervalIntegral.integral_nonneg
      (div_le_div_of_nonneg_right hz hσ.le) fun u _ => sg_nonneg u)
  -- bounds below the level
  set M := max 1 (exp ((y / σ) ^ 2) * (1 + 2 / √π * |y / σ|))
  have hM : 1 ≤ M := le_max_left _ _
  have hsgM : ∀ z ≤ y, sg (z / σ) ≤ M := fun z hz =>
    sg_le (y / σ) (div_le_div_of_nonneg_right hz hσ.le)
  have hlin : ∀ A B z : ℝ, 0 ≤ A → 0 ≤ B → A + B * |z| ≤ (A + B) * exp (1 * |z|) := by
    intro A B z hA hB
    have h1 : 1 ≤ exp (1 * |z|) := one_le_exp (by positivity)
    have h2 : |z| ≤ exp (1 * |z|) := by
      rw [one_mul]; exact (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp |z|)
    nlinarith
  set C := τ * √π * M * (|y| + 1) / σ + τ * √π * M / σ +
    τ * √π * (2 * M / σ + 2 / √π) / σ ^ 2 + 1
  have hC0 : ∀ A B : ℝ, 0 ≤ A → 0 ≤ B → A + B ≤ C → ∀ z, A + B * |z| ≤ C * exp (1 * |z|) :=
    fun A B hA hB hAB z => (hlin A B z hA hB).trans
      (mul_le_mul_of_nonneg_right hAB (exp_pos _).le)
  have hb : ∀ z ≤ y, |F z| ≤ C * exp (1 * |z|) := fun z hz => by
    rw [abs_of_nonneg (hF0 z hz)]
    simp only [F]
    rw [← integral_sg_eq]
    have hle : ∫ u in z / σ..y / σ, sg u ≤ M * (y / σ - z / σ) := by
      have := intervalIntegral.integral_mono_on (div_le_div_of_nonneg_right hz hσ.le)
        (continuous_sg.intervalIntegrable _ _) (intervalIntegrable_const (μ := volume) (c := M))
        (fun u hu => sg_le (y / σ) hu.2)
      simpa [intervalIntegral.integral_const, mul_comm] using this
    refine le_trans (mul_le_mul_of_nonneg_left hle (by positivity)) (le_trans ?_
      (hC0 (τ * √π * M * |y| / σ) (τ * √π * M / σ) (by positivity) (by positivity) ?_ z))
    · have : y / σ - z / σ ≤ (|y| + |z|) / σ := by
        rw [div_sub_div_same]
        exact div_le_div_of_nonneg_right (by linarith [le_abs_self y, neg_abs_le z]) hσ.le
      calc τ * √π * (M * (y / σ - z / σ)) ≤ τ * √π * (M * ((|y| + |z|) / σ)) := by gcongr
        _ = τ * √π * M * |y| / σ + τ * √π * M / σ * |z| := by ring
    · have : τ * √π * M * |y| / σ ≤ τ * √π * M * (|y| + 1) / σ := by gcongr; linarith
      have : 0 ≤ τ * √π * (2 * M / σ + 2 / √π) / σ ^ 2 := by positivity
      simp only [C]; linarith
  have hb' : ∀ z ≤ y, |F' z| ≤ C * exp (1 * |z|) := fun z hz => by
    simp only [F', abs_neg]
    rw [abs_of_nonneg (by have := sg_nonneg (z / σ); positivity)]
    have h1 : τ * √π * sg (z / σ) / σ ≤ τ * √π * M / σ := by gcongr; exact hsgM z hz
    refine h1.trans (le_trans ?_ (hC0 (τ * √π * M / σ) 0 (by positivity) le_rfl ?_ z))
    · simp
    · have : 0 ≤ τ * √π * M * (|y| + 1) / σ := by positivity
      have : 0 ≤ τ * √π * (2 * M / σ + 2 / √π) / σ ^ 2 := by positivity
      simp only [C]; linarith
  have hb'' : ∀ z ≤ y, |F'' z| ≤ C * exp (1 * |z|) := fun z hz => by
    simp only [F'', abs_neg]
    have hs := sg_nonneg (z / σ)
    have hsM := hsgM z hz
    have habs : |τ * √π * (2 * (z / σ) * sg (z / σ) + 2 / √π) / σ ^ 2| ≤
        τ * √π * (2 / √π) / σ ^ 2 + τ * √π * (2 * M / σ) / σ ^ 2 * |z| := by
      rw [abs_div, abs_mul, abs_of_pos (by positivity : 0 < τ * √π),
        abs_of_pos (by positivity : 0 < σ ^ 2)]
      have : |2 * (z / σ) * sg (z / σ) + 2 / √π| ≤ 2 / √π + 2 * M / σ * |z| := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_of_pos (by positivity : 0 < 2 / √π), abs_mul, abs_mul, abs_div,
          abs_of_pos hσ, abs_of_nonneg hs, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        have := abs_nonneg z
        have : 2 * (|z| / σ) * sg (z / σ) ≤ 2 * (|z| / σ) * M := by gcongr
        have : 2 * (|z| / σ) * M = 2 * M / σ * |z| := by ring
        linarith
      calc τ * √π * |2 * (z / σ) * sg (z / σ) + 2 / √π| / σ ^ 2 ≤
          τ * √π * (2 / √π + 2 * M / σ * |z|) / σ ^ 2 := by gcongr
        _ = _ := by ring
    refine habs.trans (hC0 _ _ (by positivity) (by positivity) ?_ z)
    have : 0 ≤ τ * √π * M * (|y| + 1) / σ := by positivity
    have : 0 ≤ τ * √π * M / σ := by positivity
    have : τ * √π * (2 / √π) / σ ^ 2 + τ * √π * (2 * M / σ) / σ ^ 2 =
        τ * √π * (2 * M / σ + 2 / √π) / σ ^ 2 := by ring
    simp only [C]; linarith
  -- apply the first-passage theorem
  obtain ⟨h1, h2, h3⟩ := hX.integral_hittingAfter (by positivity) hcont hxy hF hF' hF''c
    zero_le_one hb hb' hb'' hgen hFy hF0
  have hT : firingTime τ μ V₀ θ X =
      hittingAfter (fun (t : ℝ≥0) ω => x₀ * exp (-(1 / τ) * t) + X t ω) (Ici y) 0 := by
    have hfun : ∀ (t : ℝ≥0) (ω : Ω), voltage τ μ V₀ X t ω ∈ Ici θ ↔
        x₀ * exp (-(1 / τ) * t) + X t ω ∈ Ici y := fun t ω => by
      simp only [voltage, mem_Ici, x₀, y]
      rw [show -(1 / τ) * (t : ℝ) = -(t : ℝ) / τ by ring]
      constructor <;> intro h <;> linarith
    funext ω
    simp only [firingTime, hittingAfter]
    split_ifs with h1 h2 h2
    · congr 2; ext j; simp only [mem_ofPred_eq, hfun]
    · exact absurd (by obtain ⟨j, hj, hj'⟩ := h1; exact ⟨j, hj, (hfun j ω).1 hj'⟩) h2
    · exact absurd (by obtain ⟨j, hj, hj'⟩ := h2; exact ⟨j, hj, (hfun j ω).2 hj'⟩) h1
    · rfl
  have hV : firingTimeValue τ μ V₀ θ X = fun ω => (((hittingAfter
      (fun (t : ℝ≥0) ω => x₀ * exp (-(1 / τ) * t) + X t ω) (Ici y) 0 ω).untopD (0 : ℝ≥0) :
        ℝ≥0) : ℝ) := by
    funext ω; simp only [firingTimeValue, hT]
  refine ⟨?_, ?_, ?_⟩
  · simpa only [hT] using h1
  · rw [hV]; exact h2
  · rw [hV, h3]
    simp only [siegertTime, F]
    rw [← integral_sg_eq]
    rfl

end WantedExt.Biology.Neuroscience.SiegertFormulaWanted
