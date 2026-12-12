/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Probability.ConditionalExpectation
public import Mathlib.Probability.CondVar
public import Mathlib.Probability.Independence.Conditional
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.Notation
public import MathlibExt.Probability.Causality.AugmentedIPW.Score
public import MathlibExt.Probability.Causality.CausalIdentification
import MathlibExt.Probability.Causality.MissingData.MARBridge

/-!
# Treatment-effect variable importance measures

For an outcome `Y`, a binary treatment `A`, covariates `X` and potential outcomes `Y₁, Y₀`, this
file defines the prediction risk `predRisk` of the individual treatment effect, the conditional
average treatment effect `cateRV`, the subgroup-averaged effect `cateSubRV` given the covariates
outside a set `s`, the treatment-effect variable importance `teVIM` and its scaled share
`teVIMscaled`, and proves `treatmentEffectVariableImportance`: under consistency, conditional
exchangeability, positivity and square-integrable potential outcomes, the CATE and the TE-VIM are
identified, the risk of every square-integrable covariate function decomposes, the TE-VIM is the
mean squared distance between the two effects and the drop in variance, and the AIPW
pseudo-outcome has the two effects as its regressions on `X` and on `X_{-s}`.

Positivity is assumed only in its weak form `0 < π(X) < 1` almost surely. The integrability of
the inverse-propensity-weighted terms of the AIPW score then follows from conditional
exchangeability, by truncating the weights.

## References

* O. Hines, K. Diaz-Ordaz and S. Vansteelandt, *Variable importance measures for heterogeneous
  causal effects*, Biometrics 81(4) (2025), ujaf140, Sections 1 and 2.
-/

@[expose] public section

namespace WantedExt.Biology.TreatmentEffectVariableImportanceWanted

open MeasureTheory ProbabilityTheory
open MathlibExt.Probability.Causality (aipwScore observed aipwScore_eq)

/-- Mean squared error of predicting the individual treatment effect `Δ` with a
random-variable predictor `g`: `E[(Δ - g) ^ 2]`. For a covariate function `f`,
`L{f}` is `predRisk μ Δ (f ∘ X)`. The Bochner integral is `0` when `(Δ - g) ^ 2` is not
integrable. -/
noncomputable def predRisk {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (Δ g : Ω → ℝ) : ℝ :=
  ∫ ω, (Δ ω - g ω) ^ 2 ∂μ

/-- The conditional average treatment effect as a random variable:
`E[Y₁ - Y₀ | X]`, the conditional expectation of the individual effect given
the covariate sigma-algebra; as for every conditional expectation, it is `0` when
`Y₁ - Y₀` is not integrable. -/
noncomputable def cateRV {Ω : Type*} [MeasurableSpace Ω]
    {p : ℕ} (μ : Measure Ω) (Y₁ Y₀ : Ω → ℝ) (X : Ω → Fin p → ℝ) : Ω → ℝ :=
  μ[Y₁ - Y₀ | MeasurableSpace.comap X inferInstance]

/-- The subgroup-averaged effect given covariates outside `s`: `E[Y₁ - Y₀ | X_{-s}]`.
Coordinates in `s` are masked to `0` before conditioning; it is `0` when `Y₁ - Y₀` is not
integrable. -/
noncomputable def cateSubRV {Ω : Type*} [MeasurableSpace Ω]
    {p : ℕ} (μ : Measure Ω) (Y₁ Y₀ : Ω → ℝ) (X : Ω → Fin p → ℝ)
    (s : Finset (Fin p)) : Ω → ℝ :=
  μ[Y₁ - Y₀ |
    MeasurableSpace.comap
      (fun ω : Ω => fun i : Fin p => if i ∈ s then (0 : ℝ) else X ω i)
      inferInstance]

/-- The unscaled treatment-effect variable importance of `X_s`:
`Θ_s = L{τ_s} - L{τ}`, the excess risk of the subgroup-averaged predictor over
the CATE predictor. -/
noncomputable def teVIM {Ω : Type*} [MeasurableSpace Ω]
    {p : ℕ} (μ : Measure Ω) (Y₁ Y₀ : Ω → ℝ) (X : Ω → Fin p → ℝ)
    (s : Finset (Fin p)) : ℝ :=
  predRisk μ (Y₁ - Y₀) (cateSubRV μ Y₁ Y₀ X s) -
    predRisk μ (Y₁ - Y₀) (cateRV μ Y₁ Y₀ X)

/-- The scaled share `Ψ_s` of effect heterogeneity explained by `X_s` beyond
`X_{-s}`: `none` when `Var[τ(X)] = 0`, and otherwise `some (Θ_s / Var[τ(X)])`. `Var` is the
`ProbabilityTheory.variance`, which is `0` for a random variable that is not square
integrable, so `none` is also returned then. -/
noncomputable def teVIMscaled {Ω : Type*} [MeasurableSpace Ω]
    {p : ℕ} (μ : Measure Ω) (Y₁ Y₀ : Ω → ℝ) (X : Ω → Fin p → ℝ)
    (s : Finset (Fin p)) : Option ℝ :=
  if Var[cateRV μ Y₁ Y₀ X; μ] = 0 then none
  else some (teVIM μ Y₁ Y₀ X s / Var[cateRV μ Y₁ Y₀ X; μ])

section Lemmas

variable {Ω : Type*} {ms m mAX mΩ : MeasurableSpace Ω} {μ : Measure Ω}

-- Risk decomposition: for square-integrable `Z` and `m`-measurable square-integrable `g`,
-- `E[(Z - g)²] = E[(E[Z | m] - g)²] + E[(Z - E[Z | m])²]`.
private lemma integral_sq_sub_eq_add [IsFiniteMeasure μ]
    (hm : m ≤ mΩ) {Z g : Ω → ℝ} (hZ : MemLp Z 2 μ) (hg : MemLp g 2 μ)
    (hgm : StronglyMeasurable[m] g) :
    ∫ ω, (Z ω - g ω) ^ 2 ∂μ =
      ∫ ω, ((μ[Z | m]) ω - g ω) ^ 2 ∂μ + ∫ ω, (Z ω - (μ[Z | m]) ω) ^ 2 ∂μ := by
  set c := μ[Z | m] with hc
  have hc2 : MemLp c 2 μ := hZ.condExp one_le_two
  have hcm : StronglyMeasurable[m] c := stronglyMeasurable_condExp
  have hh2 : MemLp (c - g) 2 μ := hc2.sub hg
  have hhm : StronglyMeasurable[m] (c - g) := hcm.sub hgm
  have hhZ : Integrable ((c - g) * Z) μ := hh2.integrable_mul hZ
  have hhc : Integrable ((c - g) * c) μ := hh2.integrable_mul hc2
  have hcross : ∫ ω, (Z ω - c ω) * (c ω - g ω) ∂μ = 0 := by
    have h1 : ∫ ω, ((c - g) * Z) ω ∂μ = ∫ ω, ((c - g) * c) ω ∂μ := by
      rw [← integral_condExp hm (f := (c - g) * Z)]
      exact integral_congr_ae
        (condExp_mul_of_stronglyMeasurable_left hhm hhZ (hZ.integrable one_le_two))
    have h2 : (fun ω => (Z ω - c ω) * (c ω - g ω)) =
        fun ω => ((c - g) * Z) ω - ((c - g) * c) ω := by
      funext ω; simp only [Pi.mul_apply, Pi.sub_apply]; ring
    rw [h2, integral_sub hhZ hhc, h1, sub_self]
  have hZc2 : MemLp (Z - c) 2 μ := hZ.sub hc2
  have hI1 : Integrable (fun ω => (Z ω - c ω) ^ 2) μ := hZc2.integrable_sq
  have hI2 : Integrable (fun ω => (Z ω - c ω) * (c ω - g ω)) μ := hZc2.integrable_mul hh2
  have hI3 : Integrable (fun ω => (c ω - g ω) ^ 2) μ := hh2.integrable_sq
  have hexp : (fun ω => (Z ω - g ω) ^ 2) = fun ω =>
      (Z ω - c ω) ^ 2 + 2 * ((Z ω - c ω) * (c ω - g ω)) + (c ω - g ω) ^ 2 := by
    funext ω; ring
  have e1 : ∫ ω, ((Z ω - c ω) ^ 2 + 2 * ((Z ω - c ω) * (c ω - g ω)) + (c ω - g ω) ^ 2) ∂μ =
      ∫ ω, ((Z ω - c ω) ^ 2 + 2 * ((Z ω - c ω) * (c ω - g ω))) ∂μ +
        ∫ ω, (c ω - g ω) ^ 2 ∂μ := integral_add (hI1.add (hI2.const_mul 2)) hI3
  have e2 : ∫ ω, ((Z ω - c ω) ^ 2 + 2 * ((Z ω - c ω) * (c ω - g ω))) ∂μ =
      ∫ ω, (Z ω - c ω) ^ 2 ∂μ + ∫ ω, 2 * ((Z ω - c ω) * (c ω - g ω)) ∂μ :=
    integral_add hI1 (hI2.const_mul 2)
  rw [hexp, e1, e2, integral_const_mul, hcross]
  ring

-- Inverse weighting by an `m`-measurable `q > 0` keeps integrability when
-- `E[h | m] = q E[g | m]` for nonnegative integrable `h` and `g`; the weights are truncated.
private lemma integrable_inv_mul_of_condExp [IsFiniteMeasure μ]
    (hm : m ≤ mΩ) {q h g : Ω → ℝ} (hqm : StronglyMeasurable[m] q)
    (hqpos : ∀ᵐ ω ∂μ, 0 < q ω) (hh : Integrable h μ) (hh0 : 0 ≤ᵐ[μ] h)
    (hg0 : 0 ≤ᵐ[μ] g) (hhg : μ[h | m] =ᵐ[μ] q * μ[g | m]) :
    Integrable (fun ω => (q ω)⁻¹ * h ω) μ := by
  set w : ℕ → Ω → ℝ := fun n ω => min (q ω)⁻¹ n with hw
  have hwm : ∀ n, StronglyMeasurable[m] (w n) := fun n =>
    (hqm.measurable.inv.min measurable_const).stronglyMeasurable
  have hwpos : ∀ n, ∀ᵐ ω ∂μ, 0 ≤ w n ω := fun n => hqpos.mono fun ω hω =>
    le_min (inv_nonneg.2 hω.le) (Nat.cast_nonneg n)
  have hwbd : ∀ n, ∀ᵐ ω ∂μ, ‖w n ω‖ ≤ n := fun n => (hwpos n).mono fun ω hω => by
    rw [Real.norm_eq_abs, abs_of_nonneg hω]; exact min_le_right _ _
  have hwh : ∀ n, Integrable (w n * h) μ := fun n =>
    hh.bdd_mul ((hwm n).mono hm).aestronglyMeasurable (hwbd n)
  have hle : ∀ n, ∫ ω, (w n * h) ω ∂μ ≤ ∫ ω, g ω ∂μ := by
    intro n
    have hc0 : 0 ≤ᵐ[μ] μ[g | m] := condExp_nonneg hg0
    calc ∫ ω, (w n * h) ω ∂μ = ∫ ω, (μ[w n * h | m]) ω ∂μ := (integral_condExp hm).symm
      _ = ∫ ω, (w n * (q * μ[g | m])) ω ∂μ := by
          refine integral_congr_ae ?_
          filter_upwards [condExp_stronglyMeasurable_mul_of_bound hm (hwm n) hh n (hwbd n),
            hhg] with ω h₁ h₂
          rw [h₁, Pi.mul_apply, Pi.mul_apply, h₂]
      _ ≤ ∫ ω, (μ[g | m]) ω ∂μ := by
          refine integral_mono_ae ?_ integrable_condExp ?_
          · refine ((integrable_condExp (f := g) (m := m)).bdd_mul (c := 1)
              ((hwm n).mul hqm |>.mono hm |>.aestronglyMeasurable) ?_).congr ?_
            · filter_upwards [hwpos n, hqpos] with ω h₁ h₂
              rw [Pi.mul_apply, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h₁ h₂.le)]
              calc w n ω * q ω ≤ (q ω)⁻¹ * q ω :=
                    mul_le_mul_of_nonneg_right (min_le_left _ _) h₂.le
                _ = 1 := inv_mul_cancel₀ h₂.ne'
            · exact Filter.Eventually.of_forall fun ω => by simp [mul_assoc]
          · filter_upwards [hwpos n, hqpos, hc0] with ω h₁ h₂ h₃
            have hwq : w n ω * q ω ≤ 1 := by
              calc w n ω * q ω ≤ (q ω)⁻¹ * q ω :=
                    mul_le_mul_of_nonneg_right (min_le_left _ _) h₂.le
                _ = 1 := inv_mul_cancel₀ h₂.ne'
            simp only [Pi.mul_apply]
            calc w n ω * (q ω * (μ[g | m]) ω) = (w n ω * q ω) * (μ[g | m]) ω := by ring
              _ ≤ 1 * (μ[g | m]) ω := mul_le_mul_of_nonneg_right hwq h₃
              _ = (μ[g | m]) ω := one_mul _
      _ = ∫ ω, g ω ∂μ := integral_condExp hm
  have hmeas : AEStronglyMeasurable (fun ω => (q ω)⁻¹ * h ω) μ :=
    (hqm.mono hm).measurable.inv.aestronglyMeasurable.mul hh.aestronglyMeasurable
  have hnn : 0 ≤ᵐ[μ] fun ω => (q ω)⁻¹ * h ω := by
    filter_upwards [hqpos, hh0] with ω h₁ h₂ using mul_nonneg (inv_nonneg.2 h₁.le) h₂
  refine ⟨hmeas, (hasFiniteIntegral_iff_ofReal hnn).2 ?_⟩
  have hsup : ∀ᵐ ω ∂μ, ENNReal.ofReal ((q ω)⁻¹ * h ω) =
      ⨆ n : ℕ, ENNReal.ofReal ((w n * h) ω) := by
    filter_upwards [hqpos, hh0] with ω h₁ h₂
    refine le_antisymm ?_ (iSup_le fun n => ENNReal.ofReal_le_ofReal ?_)
    · obtain ⟨n, hn⟩ := exists_nat_ge (q ω)⁻¹
      refine le_iSup_of_le n (le_of_eq ?_)
      simp only [Pi.mul_apply, hw, min_eq_left hn]
    · simp only [Pi.mul_apply, hw]
      exact mul_le_mul_of_nonneg_right (min_le_left _ _) h₂
  have hmono : ∀ᵐ ω ∂μ, Monotone fun n : ℕ => ENNReal.ofReal ((w n * h) ω) := by
    filter_upwards [hh0] with ω h₂
    intro a b hab
    refine ENNReal.ofReal_le_ofReal ?_
    simp only [Pi.mul_apply, hw]
    exact mul_le_mul_of_nonneg_right (min_le_min_left _ (Nat.cast_le.2 hab)) h₂
  calc ∫⁻ ω, ENNReal.ofReal ((q ω)⁻¹ * h ω) ∂μ
      = ∫⁻ ω, ⨆ n : ℕ, ENNReal.ofReal ((w n * h) ω) ∂μ := lintegral_congr_ae hsup
    _ = ⨆ n : ℕ, ∫⁻ ω, ENNReal.ofReal ((w n * h) ω) ∂μ :=
        lintegral_iSup' (fun n => (hwh n).aemeasurable.ennreal_ofReal) hmono
    _ = ⨆ n : ℕ, ENNReal.ofReal (∫ ω, (w n * h) ω ∂μ) := by
        congr 1; funext n
        refine (ofReal_integral_eq_lintegral_ofReal (hwh n) ?_).symm
        filter_upwards [hwpos n, hh0] with ω h₁ h₂ using mul_nonneg h₁ h₂
    _ ≤ ENNReal.ofReal (∫ ω, g ω ∂μ) := iSup_le fun n => ENNReal.ofReal_le_ofReal (hle n)
    _ < ⊤ := ENNReal.ofReal_lt_top

-- One arm of the identification: with `q` the conditional probability of the arm `S` given
-- `m`, `Ya` the arm's potential outcome and `ma` the outcome regression on the arm,
-- `E[Ya | m] = ma` and `E[1_S Y | m] = ma q`.
private lemma arm_condExp [IsFiniteMeasure μ] (hm : m ≤ mAX)
    (hAX : mAX ≤ mΩ) {S : Set Ω} (hS : MeasurableSet[mAX] S) {Y Ya q ma : Ω → ℝ}
    (hY : Integrable Y μ) (hcons : S.indicator Y =ᵐ[μ] S.indicator Ya)
    (hprod : μ[S.indicator Ya | m] =ᵐ[μ] μ[S.indicator 1 | m] * μ[Ya | m])
    (hq : μ[S.indicator 1 | m] =ᵐ[μ] q) (hqpos : ∀ᵐ ω ∂μ, 0 < q ω)
    (hma : StronglyMeasurable[m] ma)
    (hreg : S.indicator (μ[Y | mAX]) =ᵐ[μ] S.indicator ma) :
    μ[Ya | m] =ᵐ[μ] ma ∧ μ[S.indicator Y | m] =ᵐ[μ] ma * q := by
  have hS0 : MeasurableSet S := hAX _ hS
  have hSma : S.indicator ma = ma * S.indicator 1 := by
    funext ω; by_cases h : ω ∈ S <;> simp [h]
  have hSmai : Integrable (S.indicator ma) μ :=
    (integrable_condExp.indicator hS0).congr hreg
  have hSY : μ[S.indicator Y | m] =ᵐ[μ] ma * q := by
    calc μ[S.indicator Y | m] =ᵐ[μ] μ[μ[S.indicator Y | mAX] | m] :=
          (condExp_condExp_of_le hm hAX).symm
      _ =ᵐ[μ] μ[S.indicator ma | m] :=
          condExp_congr_ae ((condExp_indicator hY hS).trans hreg)
      _ =ᵐ[μ] ma * μ[S.indicator 1 | m] := by
          rw [hSma]
          exact condExp_mul_of_stronglyMeasurable_left hma (hSma ▸ hSmai)
            ((integrable_const 1).indicator hS0)
      _ =ᵐ[μ] ma * q := by
          filter_upwards [hq] with ω h
          rw [Pi.mul_apply, Pi.mul_apply, h]
  refine ⟨?_, hSY⟩
  filter_upwards [hprod, condExp_congr_ae (m := m) hcons, hSY, hq, hqpos]
    with ω h₁ h₂ h₃ h₄ h₅
  rw [h₂, h₁, Pi.mul_apply, h₄] at h₃
  rw [Pi.mul_apply, mul_comm] at h₃
  exact mul_left_cancel₀ h₅.ne' (by linarith [h₃])

-- One arm of the AIPW score: the inverse-weighted residual `1_S (Y - ma) / q` is integrable
-- and has conditional mean zero given `m`.
private lemma aipw_arm [IsFiniteMeasure μ] (hm : m ≤ mΩ)
    {S : Set Ω} (hS : MeasurableSet S) {Y Ya q ma : Ω → ℝ} (hqm : StronglyMeasurable[m] q)
    (hqpos : ∀ᵐ ω ∂μ, 0 < q ω) (hY : Integrable Y μ) (hYa : Integrable Ya μ)
    (hma : StronglyMeasurable[m] ma) (hmai : Integrable ma μ)
    (hcons : S.indicator Y =ᵐ[μ] S.indicator Ya) (hq : μ[S.indicator 1 | m] =ᵐ[μ] q)
    (hprodabs : μ[S.indicator (fun ω => |Ya ω|) | m] =ᵐ[μ]
      μ[S.indicator 1 | m] * μ[fun ω => |Ya ω| | m])
    (hSY : μ[S.indicator Y | m] =ᵐ[μ] ma * q) :
    Integrable (S.indicator fun ω => (Y ω - ma ω) / q ω) μ ∧
      μ[S.indicator (fun ω => (Y ω - ma ω) / q ω) | m] =ᵐ[μ] 0 := by
  have h1 : Integrable (S.indicator (1 : Ω → ℝ)) μ := (integrable_const 1).indicator hS
  have hSma : S.indicator ma = ma * S.indicator 1 := by
    funext ω; by_cases h : ω ∈ S <;> simp [h]
  have hSmai : Integrable (S.indicator ma) μ := hmai.indicator hS
  have hSmaE : μ[S.indicator ma | m] =ᵐ[μ] ma * q := by
    rw [hSma]
    filter_upwards [condExp_mul_of_stronglyMeasurable_left hma (hSma ▸ hSmai) h1, hq]
      with ω h₁ h₂
    rw [h₁, Pi.mul_apply, Pi.mul_apply, h₂]
  set r : Ω → ℝ := S.indicator Y - S.indicator ma with hr
  have hri : Integrable r μ := (hY.indicator hS).sub hSmai
  have hrE : μ[r | m] =ᵐ[μ] 0 := by
    filter_upwards [condExp_sub (m := m) (hY.indicator hS) hSmai, hSY, hSmaE]
      with ω h₁ h₂ h₃
    rw [hr, h₁, Pi.sub_apply, h₂, h₃, sub_self, Pi.zero_apply]
  -- integrability of the two weighted absolute terms
  have hA1 : Integrable (fun ω => (q ω)⁻¹ * S.indicator (fun ω => |Ya ω|) ω) μ := by
    refine integrable_inv_mul_of_condExp (g := fun ω => |Ya ω|) hm hqm hqpos (hYa.abs.indicator hS)
      (Filter.Eventually.of_forall fun ω => Set.indicator_nonneg (fun _ _ => abs_nonneg _) ω)
      (Filter.Eventually.of_forall fun ω => abs_nonneg _) ?_
    filter_upwards [hprodabs, hq] with ω h₁ h₂
    rw [h₁, Pi.mul_apply, Pi.mul_apply, h₂]
  have hA2 : Integrable (fun ω => (q ω)⁻¹ * S.indicator (fun ω => |ma ω|) ω) μ := by
    have hmabs : StronglyMeasurable[m] fun ω => |ma ω| := hma.norm
    have hSabs : S.indicator (fun ω => |ma ω|) = (fun ω => |ma ω|) * S.indicator 1 := by
      funext ω; by_cases h : ω ∈ S <;> simp [h]
    refine integrable_inv_mul_of_condExp (g := fun ω => |ma ω|) hm hqm hqpos
      (hmai.abs.indicator hS)
      (Filter.Eventually.of_forall fun ω => Set.indicator_nonneg (fun _ _ => abs_nonneg _) ω)
      (Filter.Eventually.of_forall fun ω => abs_nonneg _) ?_
    rw [condExp_of_stronglyMeasurable hm hmabs hmai.abs, hSabs]
    filter_upwards [condExp_mul_of_stronglyMeasurable_left hmabs
      (hSabs ▸ hmai.abs.indicator hS) h1, hq] with ω h₁ h₂
    rw [h₁, Pi.mul_apply, Pi.mul_apply, h₂, mul_comm]
  have hmeasF : AEStronglyMeasurable (S.indicator fun ω => (Y ω - ma ω) / q ω) μ :=
    ((hY.aemeasurable.sub hmai.aemeasurable).div
      (hqm.mono hm).measurable.aemeasurable).aestronglyMeasurable.indicator hS
  have hFi : Integrable (S.indicator fun ω => (Y ω - ma ω) / q ω) μ := by
    refine (hA1.add hA2).mono' hmeasF ?_
    filter_upwards [hcons, hqpos] with ω h₁ h₂
    by_cases hω : ω ∈ S
    · have hYω : Y ω = Ya ω := by simpa [hω] using h₁
      simp only [Set.indicator_of_mem hω, Pi.add_apply, Real.norm_eq_abs, hYω]
      rw [abs_div, abs_of_pos h₂, div_eq_inv_mul, ← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 h₂.le)
      have := abs_add_le (Ya ω) (-(ma ω))
      rwa [abs_neg, ← sub_eq_add_neg] at this
    · simp [Set.indicator_of_notMem hω]
  refine ⟨hFi, ?_⟩
  have hFr : (S.indicator fun ω => (Y ω - ma ω) / q ω) =ᵐ[μ] (fun ω => (q ω)⁻¹) * r := by
    refine Filter.Eventually.of_forall fun ω => ?_
    by_cases hω : ω ∈ S
    · simp [hr, Set.indicator_of_mem hω, div_eq_inv_mul, mul_sub]
    · simp [hr, Set.indicator_of_notMem hω]
  have hqinv : StronglyMeasurable[m] fun ω => (q ω)⁻¹ := hqm.measurable.inv.stronglyMeasurable
  filter_upwards [condExp_congr_ae (m := m) hFr,
    condExp_mul_of_stronglyMeasurable_left hqinv (hFi.congr hFr) hri, hrE] with ω h₁ h₂ h₃
  rw [h₁, h₂, Pi.mul_apply, h₃, Pi.zero_apply, mul_zero]


-- The parts that need only square integrability, for sub-σ-algebras `ms ≤ m`.
private lemma general_parts [IsProbabilityMeasure μ] (hms : ms ≤ m) (hm : m ≤ mΩ)
    {Z : Ω → ℝ} (hZ : MemLp Z 2 μ) :
    (μ[Z | ms] =ᵐ[μ] μ[μ[Z | m] | ms]) ∧
    (∀ g : Ω → ℝ, StronglyMeasurable[m] g → MemLp g 2 μ →
      ∫ ω, (Z ω - g ω) ^ 2 ∂μ = ∫ ω, ((μ[Z | m]) ω - g ω) ^ 2 ∂μ + μ[Var[Z; μ | m]]) ∧
    (∫ ω, (Z ω - (μ[Z | ms]) ω) ^ 2 ∂μ - ∫ ω, (Z ω - (μ[Z | m]) ω) ^ 2 ∂μ =
      ∫ ω, ((μ[Z | m]) ω - (μ[Z | ms]) ω) ^ 2 ∂μ) ∧
    (∫ ω, ((μ[Z | m]) ω - (μ[Z | ms]) ω) ^ 2 ∂μ = Var[μ[Z | m]; μ] - Var[μ[Z | ms]; μ]) := by
  have hτs : μ[Z | ms] =ᵐ[μ] μ[μ[Z | m] | ms] := (condExp_condExp_of_le hms hm).symm
  have hV : μ[Var[Z; μ | m]] = ∫ ω, (Z ω - (μ[Z | m]) ω) ^ 2 ∂μ := by
    rw [condVar, integral_condExp hm]; rfl
  refine ⟨hτs, fun g hgm hg => ?_, ?_, ?_⟩
  · rw [hV]; exact integral_sq_sub_eq_add hm hZ hg hgm
  · rw [integral_sq_sub_eq_add hm hZ (hZ.condExp one_le_two)
      (stronglyMeasurable_condExp.mono hms)]
    ring
  · have hτ2 : MemLp (μ[Z | m]) 2 μ := hZ.condExp one_le_two
    have htot := integral_condVar_add_variance_condExp (hms.trans hm) hτ2
    have h1 : μ[Var[μ[Z | m]; μ | ms]] =
        ∫ ω, ((μ[Z | m]) ω - (μ[Z | ms]) ω) ^ 2 ∂μ := by
      rw [condVar, integral_condExp (hms.trans hm)]
      refine integral_congr_ae ?_
      filter_upwards [hτs] with ω h
      simp only [Pi.pow_apply, Pi.sub_apply, h]
    have h2 : Var[μ[μ[Z | m] | ms]; μ] = Var[μ[Z | ms]; μ] := variance_congr hτs.symm
    rw [h1, h2] at htot
    linarith

end Lemmas

/-- **Treatment-effect variable importance without measurability of the outcome.** Let `A` be
a binary (`0`/`1`) treatment, `X` covariates in `ℝ ^ p`, `Y₁, Y₀` measurable potential outcomes
and `Y` an outcome on a standard Borel probability space, with no measurability assumed of `Y`.
Under consistency (`Y = observed {A = 1} Y₀ Y₁` a.e.), conditional exchangeability (`Y₁, Y₀`
each conditionally independent of `A` given `X`), positivity (`0 < π(X) < 1` a.e. with
`π ∘ X = E[A | X]`), square-integrable potential outcomes, and `oreg (A, X) = E[Y | A, X]` a.e.,
the twelve conclusions of `treatmentEffectVariableImportance` hold: the CATE equals
`oreg 1 - oreg 0` a.e. and `τ_s = E[τ(X) | X_{-s}]`; the risk decomposition of every
square-integrable `f`; `Θ_s = E[(τ(X) - τ_s(X)) ^ 2] = Var[τ(X)] - Var[τ_s(X)] ≥ 0`, its
expression in the outcome regressions and `Θ_univ = Var[τ(X)]`; the scaled share is `some v`
with `v ∈ [0, 1]` when `Var[τ(X)] > 0`, and `none` with `Θ_s = 0` when `Var[τ(X)] = 0`; and the
AIPW score has conditional means `τ(X)` given `X` and `τ_s(X)` given `X_{-s}`. Consistency makes
`Y` almost everywhere equal to a measurable function, which is all the proof needs of `Y`.

Source: O. Hines, K. Diaz-Ordaz and S. Vansteelandt, "Variable importance
measures for heterogeneous causal effects", Biometrics 81(4) (2025), ujaf140,
https://doi.org/10.1093/biomtc/ujaf140, Sections 1 and 2. -/
theorem treatmentEffectVariableImportance_general
    {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    {p : ℕ} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → Fin p → ℝ) (A Y Y₁ Y₀ : Ω → ℝ)
    (pscore : (Fin p → ℝ) → ℝ) (oreg : ℝ → (Fin p → ℝ) → ℝ)
    (s : Finset (Fin p))
    (hX : Measurable X) (hA : Measurable A)
    (hY₁ : Measurable Y₁) (hY₀ : Measurable Y₀)
    (hAbin : ∀ᵐ ω ∂μ, A ω = 0 ∨ A ω = 1)
    (hcons : Y =ᵐ[μ] observed {ω | A ω = 1} Y₀ Y₁)
    (hexch₁ : CondIndepFun (MeasurableSpace.comap X inferInstance) hX.comap_le
      Y₁ A μ)
    (hexch₀ : CondIndepFun (MeasurableSpace.comap X inferInstance) hX.comap_le
      Y₀ A μ)
    (hY₁₂ : MemLp Y₁ 2 μ) (hY₀₂ : MemLp Y₀ 2 μ)
    (hpscore : Measurable pscore)
    (hπdef : (fun ω => pscore (X ω)) =ᵐ[μ]
      μ[A | MeasurableSpace.comap X inferInstance])
    (hpos : ∀ᵐ ω ∂μ, 0 < pscore (X ω) ∧ pscore (X ω) < 1)
    (horeg : ∀ a, Measurable (oreg a))
    (hμdef : (fun ω => oreg (A ω) (X ω)) =ᵐ[μ]
      μ[Y | MeasurableSpace.comap (fun ω => (A ω, X ω)) inferInstance]) :
    (cateRV μ Y₁ Y₀ X =ᵐ[μ] fun ω => oreg 1 (X ω) - oreg 0 (X ω)) ∧
    (cateSubRV μ Y₁ Y₀ X s =ᵐ[μ]
      μ[cateRV μ Y₁ Y₀ X |
        MeasurableSpace.comap
          (fun ω : Ω => fun i : Fin p => if i ∈ s then (0 : ℝ) else X ω i)
          inferInstance]) ∧
    (∀ f : (Fin p → ℝ) → ℝ, Measurable f → MemLp (fun ω => f (X ω)) 2 μ →
      predRisk μ (Y₁ - Y₀) (fun ω => f (X ω)) =
        (∫ ω, (cateRV μ Y₁ Y₀ X ω - f (X ω)) ^ 2 ∂μ) +
          μ[Var[Y₁ - Y₀; μ | MeasurableSpace.comap X inferInstance]]) ∧
    (teVIM μ Y₁ Y₀ X s =
      ∫ ω, (cateRV μ Y₁ Y₀ X ω - cateSubRV μ Y₁ Y₀ X s ω) ^ 2 ∂μ) ∧
    (teVIM μ Y₁ Y₀ X s =
      Var[cateRV μ Y₁ Y₀ X; μ] - Var[cateSubRV μ Y₁ Y₀ X s; μ]) ∧
    (0 ≤ teVIM μ Y₁ Y₀ X s) ∧
    (teVIM μ Y₁ Y₀ X s =
      Var[fun ω => oreg 1 (X ω) - oreg 0 (X ω); μ] -
        Var[μ[fun ω => oreg 1 (X ω) - oreg 0 (X ω) |
          MeasurableSpace.comap
            (fun ω : Ω => fun i : Fin p => if i ∈ s then (0 : ℝ) else X ω i)
            inferInstance]; μ]) ∧
    (teVIM μ Y₁ Y₀ X Finset.univ = Var[cateRV μ Y₁ Y₀ X; μ]) ∧
    (0 < Var[cateRV μ Y₁ Y₀ X; μ] →
      ∃ v : ℝ, teVIMscaled μ Y₁ Y₀ X s = some v ∧ 0 ≤ v ∧ v ≤ 1) ∧
    (Var[cateRV μ Y₁ Y₀ X; μ] = 0 →
      teVIMscaled μ Y₁ Y₀ X s = none ∧ teVIM μ Y₁ Y₀ X s = 0) ∧
    (μ[aipwScore {ω | A ω = 1} X Y pscore (oreg 0) (oreg 1) |
        MeasurableSpace.comap X inferInstance] =ᵐ[μ]
      cateRV μ Y₁ Y₀ X) ∧
      (μ[aipwScore {ω | A ω = 1} X Y pscore (oreg 0) (oreg 1) |
        MeasurableSpace.comap
          (fun ω : Ω => fun i : Fin p => if i ∈ s then (0 : ℝ) else X ω i)
          inferInstance] =ᵐ[μ]
      cateSubRV μ Y₁ Y₀ X s) := by
  classical
  -- σ-algebras
  have hXm : Measurable[MeasurableSpace.comap X inferInstance] X := comap_measurable X
  have hmsle : ∀ t : Finset (Fin p),
      MeasurableSpace.comap (fun ω : Ω => fun i : Fin p => if i ∈ t then (0 : ℝ) else X ω i)
        inferInstance ≤ MeasurableSpace.comap X inferInstance := by
    intro t
    have hmask : Measurable fun x : Fin p → ℝ => fun i : Fin p =>
        if i ∈ t then (0 : ℝ) else x i := by
      refine measurable_pi_iff.2 fun i => ?_
      by_cases hi : i ∈ t
      · simp only [hi, ↓reduceIte]; exact measurable_const
      · simp only [hi, ↓reduceIte]; exact measurable_pi_apply i
    exact (hmask.comp hXm).comap_le
  have hAX : MeasurableSpace.comap (fun ω => (A ω, X ω)) inferInstance ≤ ‹MeasurableSpace Ω› :=
    (hA.prodMk hX).comap_le
  have hmAX : MeasurableSpace.comap X inferInstance ≤
      MeasurableSpace.comap (fun ω => (A ω, X ω)) inferInstance :=
    (measurable_snd.comp (comap_measurable fun ω => (A ω, X ω))).comap_le
  have hAm : Measurable[MeasurableSpace.comap (fun ω => (A ω, X ω)) inferInstance] A :=
    measurable_fst.comp (comap_measurable fun ω => (A ω, X ω))
  set T : Set Ω := {ω | A ω = 1} with hT
  have hTAX : MeasurableSet[MeasurableSpace.comap (fun ω => (A ω, X ω)) inferInstance] T :=
    hAm (measurableSet_singleton 1)
  have hTm : MeasurableSet T := hA (measurableSet_singleton 1)
  -- integrability
  have hY₁i : Integrable Y₁ μ := hY₁₂.integrable one_le_two
  have hY₀i : Integrable Y₀ μ := hY₀₂.integrable one_le_two
  have hYi : Integrable Y μ :=
    ((hY₁i.indicator hTm).add (hY₀i.indicator hTm.compl)).congr hcons.symm
  -- propensities of the two arms
  have hT1 : T.indicator (1 : Ω → ℝ) =ᵐ[μ] A := hAbin.mono fun ω h => by
    rcases h with h | h <;> simp [T, h]
  have hπ : μ[T.indicator 1 | MeasurableSpace.comap X inferInstance] =ᵐ[μ]
      fun ω => pscore (X ω) := (condExp_congr_ae hT1).trans hπdef.symm
  have hTc1 : Tᶜ.indicator (1 : Ω → ℝ) = (fun _ => (1 : ℝ)) - T.indicator 1 := by
    funext ω; by_cases h : ω ∈ T <;> simp [h]
  have hπc : μ[Tᶜ.indicator 1 | MeasurableSpace.comap X inferInstance] =ᵐ[μ]
      fun ω => 1 - pscore (X ω) := by
    rw [hTc1]
    have hT1i : Integrable (T.indicator (1 : Ω → ℝ)) μ := (integrable_const 1).indicator hTm
    filter_upwards [condExp_sub (m := MeasurableSpace.comap X inferInstance)
      (integrable_const (1 : ℝ)) hT1i, hπ] with ω h₁ h₂
    rw [h₁, Pi.sub_apply, condExp_const hX.comap_le, h₂]
  have hpos₁ : ∀ᵐ ω ∂μ, 0 < pscore (X ω) := hpos.mono fun ω h => h.1
  have hpos₀ : ∀ᵐ ω ∂μ, 0 < 1 - pscore (X ω) := hpos.mono fun ω h => sub_pos.2 h.2
  have hπm : StronglyMeasurable[MeasurableSpace.comap X inferInstance]
      fun ω => pscore (X ω) := (hpscore.comp hXm).stronglyMeasurable
  have hπcm : StronglyMeasurable[MeasurableSpace.comap X inferInstance]
      fun ω => 1 - pscore (X ω) := (measurable_const.sub (hpscore.comp hXm)).stronglyMeasurable
  have horm : ∀ a, StronglyMeasurable[MeasurableSpace.comap X inferInstance]
      fun ω => oreg a (X ω) := fun a => ((horeg a).comp hXm).stronglyMeasurable
  -- consistency and outcome regressions on the arms
  have hcons₁ : T.indicator Y =ᵐ[μ] T.indicator Y₁ := hcons.mono fun ω h => by
    by_cases hω : ω ∈ T <;> simp [hω, h, observed]
  have hcons₀ : Tᶜ.indicator Y =ᵐ[μ] Tᶜ.indicator Y₀ := hcons.mono fun ω h => by
    by_cases hω : ω ∈ T <;> simp [hω, h, observed]
  have hreg₁ : T.indicator (μ[Y | MeasurableSpace.comap (fun ω => (A ω, X ω)) inferInstance])
      =ᵐ[μ] T.indicator fun ω => oreg 1 (X ω) := hμdef.mono fun ω h => by
    by_cases hω : ω ∈ T
    · have hA1 : A ω = 1 := hω
      simp only [Set.indicator_of_mem hω, ← h, hA1]
    · simp [Set.indicator_of_notMem hω]
  have hreg₀ : Tᶜ.indicator (μ[Y | MeasurableSpace.comap (fun ω => (A ω, X ω)) inferInstance])
      =ᵐ[μ] Tᶜ.indicator fun ω => oreg 0 (X ω) := by
    filter_upwards [hμdef, hAbin] with ω h hb
    by_cases hω : ω ∈ T
    · simp [hω]
    · have hA0 : A ω = 0 := hb.resolve_right hω
      simp only [Set.indicator_of_mem (show ω ∈ Tᶜ from hω), ← h, hA0]
  -- conditional exchangeability as product rules
  have hφ₁ : Measurable (({1} : Set ℝ).indicator (1 : ℝ → ℝ)) :=
    measurable_const.indicator (measurableSet_singleton 1)
  have hφ₀ : Measurable (({1}ᶜ : Set ℝ).indicator (1 : ℝ → ℝ)) :=
    measurable_const.indicator (measurableSet_singleton 1).compl
  have hφ₁A : ({1} : Set ℝ).indicator (1 : ℝ → ℝ) ∘ A = T.indicator 1 := by
    funext ω
    by_cases h : A ω = 1
    · rw [Function.comp_apply, Set.indicator_of_mem (show A ω ∈ ({1} : Set ℝ) from h),
        Set.indicator_of_mem (show ω ∈ T from h)]
      simp only [Pi.one_apply]
    · rw [Function.comp_apply, Set.indicator_of_notMem (show A ω ∉ ({1} : Set ℝ) from h),
        Set.indicator_of_notMem (show ω ∉ T from h)]
  have hφ₀A : ({1}ᶜ : Set ℝ).indicator (1 : ℝ → ℝ) ∘ A = Tᶜ.indicator 1 := by
    funext ω
    by_cases h : A ω = 1
    · rw [Function.comp_apply,
        Set.indicator_of_notMem (show A ω ∉ ({1}ᶜ : Set ℝ) from fun h' => h' h),
        Set.indicator_of_notMem (show ω ∉ Tᶜ from fun h' => h' h)]
    · rw [Function.comp_apply, Set.indicator_of_mem (show A ω ∈ ({1}ᶜ : Set ℝ) from h),
        Set.indicator_of_mem (show ω ∈ Tᶜ from h)]
      simp only [Pi.one_apply]
  have hmeasT1 : Measurable (T.indicator (1 : Ω → ℝ)) := measurable_const.indicator hTm
  have hmeasTc1 : Measurable (Tᶜ.indicator (1 : Ω → ℝ)) := measurable_const.indicator hTm.compl
  have hprod : ∀ {S : Set Ω} {V : Ω → ℝ}, MeasurableSet S → Measurable V → Integrable V μ →
      CondIndepFun (MeasurableSpace.comap X inferInstance) hX.comap_le V
        (S.indicator (1 : Ω → ℝ)) μ →
      μ[S.indicator V | MeasurableSpace.comap X inferInstance] =ᵐ[μ]
        μ[S.indicator 1 | MeasurableSpace.comap X inferInstance] *
          μ[V | MeasurableSpace.comap X inferInstance] := by
    intro S V hS hV hVi hci
    have hmul : V * S.indicator 1 = S.indicator V := by
      funext ω; by_cases h : ω ∈ S <;> simp [h]
    have hS1m : Measurable (S.indicator (1 : Ω → ℝ)) := measurable_const.indicator hS
    have hS1i : Integrable (S.indicator (1 : Ω → ℝ)) μ := (integrable_const 1).indicator hS
    have hVSi : Integrable (V * S.indicator (1 : Ω → ℝ)) μ := hmul ▸ hVi.indicator hS
    have := MathlibExt.Probability.Causality.MissingData.condExp_mul_of_condIndepFun
      hX.comap_le hV hS1m hci hVi hS1i hVSi
    rw [hmul] at this
    filter_upwards [this] with ω h
    rw [h, Pi.mul_apply, Pi.mul_apply, mul_comm]
  have hci₁ := hexch₁.comp measurable_id hφ₁
  have hci₀ := hexch₀.comp measurable_id hφ₀
  have hcia₁ := hexch₁.comp (continuous_abs.measurable) hφ₁
  have hcia₀ := hexch₀.comp (continuous_abs.measurable) hφ₀
  rw [hφ₁A] at hci₁ hcia₁
  rw [hφ₀A] at hci₀ hcia₀
  have hprod₁ := hprod hTm hY₁ hY₁i hci₁
  have hprod₀ := hprod hTm.compl hY₀ hY₀i hci₀
  have hprodabs₁ := hprod (V := fun ω => |Y₁ ω|) hTm (continuous_abs.measurable.comp hY₁)
    hY₁i.abs hcia₁
  have hprodabs₀ := hprod (V := fun ω => |Y₀ ω|) hTm.compl (continuous_abs.measurable.comp hY₀)
    hY₀i.abs hcia₀
  -- identification on each arm
  obtain ⟨hE₁, hTY⟩ := arm_condExp hmAX hAX hTAX hYi hcons₁ hprod₁ hπ hpos₁ (horm 1) hreg₁
  obtain ⟨hE₀, hTcY⟩ := arm_condExp hmAX hAX hTAX.compl hYi hcons₀ hprod₀ hπc hpos₀ (horm 0)
    hreg₀
  have hcate : cateRV μ Y₁ Y₀ X =ᵐ[μ] fun ω => oreg 1 (X ω) - oreg 0 (X ω) := by
    filter_upwards [condExp_sub (m := MeasurableSpace.comap X inferInstance) hY₁i hY₀i,
      hE₁, hE₀] with ω h₁ h₂ h₃
    simp only [cateRV]
    rw [h₁, Pi.sub_apply, h₂, h₃]
  -- the parts that need only square integrability
  obtain ⟨g1, g2, g3, g4⟩ := general_parts (hmsle s) hX.comap_le (hY₁₂.sub hY₀₂)
  obtain ⟨-, -, gu3, gu4⟩ := general_parts (hmsle Finset.univ) hX.comap_le (hY₁₂.sub hY₀₂)
  have hP4 : teVIM μ Y₁ Y₀ X s =
      ∫ ω, (cateRV μ Y₁ Y₀ X ω - cateSubRV μ Y₁ Y₀ X s ω) ^ 2 ∂μ := g3
  have hP5 : teVIM μ Y₁ Y₀ X s =
      Var[cateRV μ Y₁ Y₀ X; μ] - Var[cateSubRV μ Y₁ Y₀ X s; μ] := g3.trans g4
  have hP6 : 0 ≤ teVIM μ Y₁ Y₀ X s := hP4 ▸ integral_nonneg fun ω => sq_nonneg _
  have hVτs0 := variance_nonneg (cateSubRV μ Y₁ Y₀ X s) μ
  -- the AIPW score
  have hm1i : Integrable (fun ω => oreg 1 (X ω)) μ := integrable_condExp.congr hE₁
  have hm0i : Integrable (fun ω => oreg 0 (X ω)) μ := integrable_condExp.congr hE₀
  obtain ⟨hF₁i, hF₁E⟩ := aipw_arm hX.comap_le hTm hπm hpos₁ hYi hY₁i (horm 1) hm1i hcons₁ hπ
    hprodabs₁ hTY
  obtain ⟨hF₀i, hF₀E⟩ := aipw_arm hX.comap_le hTm.compl hπcm hpos₀ hYi hY₀i (horm 0) hm0i
    hcons₀ hπc hprodabs₀ hTcY
  have hDm : StronglyMeasurable[MeasurableSpace.comap X inferInstance]
      fun ω => oreg 1 (X ω) - oreg 0 (X ω) := (horm 1).sub (horm 0)
  have hDi : Integrable (fun ω => oreg 1 (X ω) - oreg 0 (X ω)) μ := hm1i.sub hm0i
  have hF₁i' : Integrable (T.indicator fun ω => (Y ω - oreg 1 (X ω)) / pscore (X ω)) μ := hF₁i
  have hF₀i' : Integrable
      (Tᶜ.indicator fun ω => (Y ω - oreg 0 (X ω)) / (1 - pscore (X ω))) μ := hF₀i
  have hφ : aipwScore T X Y pscore (oreg 0) (oreg 1) =
      (fun ω => oreg 1 (X ω) - oreg 0 (X ω)) +
        (T.indicator fun ω => (Y ω - oreg 1 (X ω)) / pscore (X ω)) -
          (Tᶜ.indicator fun ω => (Y ω - oreg 0 (X ω)) / (1 - pscore (X ω))) := by
    funext ω; rw [aipwScore_eq]; rfl
  have hP11 : μ[aipwScore T X Y pscore (oreg 0) (oreg 1) |
      MeasurableSpace.comap X inferInstance] =ᵐ[μ] cateRV μ Y₁ Y₀ X := by
    rw [hφ]
    filter_upwards [condExp_sub (m := MeasurableSpace.comap X inferInstance)
      (hDi.add hF₁i') hF₀i', condExp_add (m := MeasurableSpace.comap X inferInstance) hDi hF₁i',
      hF₁E, hF₀E, hcate] with ω h₁ h₂ h₃ h₄ h₅
    rw [h₁, Pi.sub_apply, h₂, Pi.add_apply, h₃, h₄, h₅,
      condExp_of_stronglyMeasurable hX.comap_le hDm hDi]
    simp
  refine ⟨hcate, g1, fun f hf hf2 => g2 _ (hf.comp hXm).stronglyMeasurable hf2, hP4, hP5, hP6,
    ?_, ?_, ?_, ?_, hP11, ?_⟩
  · rw [hP5]
    congr 1
    · exact variance_congr hcate
    · exact variance_congr (g1.trans (condExp_congr_ae hcate))
  · have hu : teVIM μ Y₁ Y₀ X Finset.univ =
        Var[cateRV μ Y₁ Y₀ X; μ] - Var[cateSubRV μ Y₁ Y₀ X Finset.univ; μ] := gu3.trans gu4
    have hsubuniv : cateSubRV μ Y₁ Y₀ X Finset.univ = fun _ => ∫ ω, (Y₁ - Y₀) ω ∂μ := by
      simp only [cateSubRV, Finset.mem_univ, ↓reduceIte, MeasurableSpace.comap_const,
        condExp_bot]
    have hVconst : ∀ c : ℝ, Var[fun _ : Ω => c; μ] = 0 := by
      intro c
      rw [variance_eq_integral aemeasurable_const]
      simp
    rw [hu, hsubuniv, hVconst, sub_zero]
  · intro hV
    refine ⟨teVIM μ Y₁ Y₀ X s / Var[cateRV μ Y₁ Y₀ X; μ], by simp [teVIMscaled, hV.ne'],
      div_nonneg hP6 hV.le, (div_le_one hV).2 (by linarith)⟩
  · intro hV
    exact ⟨by simp [teVIMscaled, hV], by linarith⟩
  · filter_upwards [(condExp_condExp_of_le (hmsle s) hX.comap_le).symm.trans
      (condExp_congr_ae hP11), g1] with ω h₁ h₂
    exact h₁.trans h₂.symm

/-- **Treatment-effect variable importance (TE-VIM).** Let `Y` be a real outcome,
`A` a binary (`0`/`1`) treatment, `X` covariates in `ℝ ^ p`, and `Y₁, Y₀`
potential outcomes on a standard Borel probability space. Assume consistency
(`Y = observed {A = 1} Y₀ Y₁` a.e.: `Y₁` where `A = 1`, `Y₀` elsewhere), conditional exchangeability
(`Y₁, Y₀` each conditionally independent of `A` given `X`), positivity
(`0 < π(X) < 1` a.e. with `π ∘ X = E[A | X]`), square-integrable potential
outcomes, and that `oreg a` and the propensity regression recover the
corresponding conditional expectations. Then the CATE `τ(X) = E[Y₁ - Y₀ | X]`
equals `oreg 1 - oreg 0` a.e. (identified); the subgroup effect
`τ_s(X) = E[Y₁ - Y₀ | X_{-s}]` equals `E[τ(X) | X_{-s}]`; every
square-integrable `f` satisfies the risk decomposition
`L{f} = E[(τ(X) - f(X)) ^ 2] + E[var(Y₁ - Y₀ | X)]` with an `f`-free second
term; `Θ_s = E[(τ(X) - τ_s(X)) ^ 2] = Var[τ(X)] - Var[τ_s(X)] ≥ 0` and equals its
observable regression functional (identified); `Θ_univ = Var[τ(X)]`; when
`Var[τ(X)] > 0` the scaled share is defined with `Ψ_s ∈ [0, 1]` (as `some v`);
when `Var[τ(X)] = 0` the scaled `Ψ_s` is undefined (`none`) while the unscaled
`Θ_s = 0` with no extra hypothesis; and the doubly robust pseudo-outcome, the AIPW score
`φ = aipwScore {A = 1} X Y π μ(0, ·) μ(1, ·)`, satisfies `E[φ | X] = τ(X)` and
`E[φ | X_{-s}] = τ_s(X)` a.e., so both effects can be learned by regressing `φ` on `X` and
`X_{-s}`.

Standard Borel sample space, measurability, and the `X_{-s}` masking are
formalization choices backing the source conditions. The hypothesis `_hY` that `Y` is
measurable restates the source's setting, and the proof does not use it.

Source: O. Hines, K. Diaz-Ordaz and S. Vansteelandt, "Variable importance
measures for heterogeneous causal effects", Biometrics 81(4) (2025), ujaf140,
https://doi.org/10.1093/biomtc/ujaf140. Section 1 (decomposition of `L{f}` and
definition of `Θ_s`), Section 2 (identification, DR-learner identities). -/
theorem treatmentEffectVariableImportance
    {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    {p : ℕ} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → Fin p → ℝ) (A Y Y₁ Y₀ : Ω → ℝ)
    (pscore : (Fin p → ℝ) → ℝ) (oreg : ℝ → (Fin p → ℝ) → ℝ)
    (s : Finset (Fin p))
    (hX : Measurable X) (hA : Measurable A) (_hY : Measurable Y)
    (hY₁ : Measurable Y₁) (hY₀ : Measurable Y₀)
    (hAbin : ∀ᵐ ω ∂μ, A ω = 0 ∨ A ω = 1)
    (hcons : Y =ᵐ[μ] observed {ω | A ω = 1} Y₀ Y₁)
    (hexch₁ : CondIndepFun (MeasurableSpace.comap X inferInstance) hX.comap_le
      Y₁ A μ)
    (hexch₀ : CondIndepFun (MeasurableSpace.comap X inferInstance) hX.comap_le
      Y₀ A μ)
    (hY₁₂ : MemLp Y₁ 2 μ) (hY₀₂ : MemLp Y₀ 2 μ)
    (hpscore : Measurable pscore)
    (hπdef : (fun ω => pscore (X ω)) =ᵐ[μ]
      μ[A | MeasurableSpace.comap X inferInstance])
    (hpos : ∀ᵐ ω ∂μ, 0 < pscore (X ω) ∧ pscore (X ω) < 1)
    (horeg : ∀ a, Measurable (oreg a))
    (hμdef : (fun ω => oreg (A ω) (X ω)) =ᵐ[μ]
      μ[Y | MeasurableSpace.comap (fun ω => (A ω, X ω)) inferInstance]) :
    (cateRV μ Y₁ Y₀ X =ᵐ[μ] fun ω => oreg 1 (X ω) - oreg 0 (X ω)) ∧
    (cateSubRV μ Y₁ Y₀ X s =ᵐ[μ]
      μ[cateRV μ Y₁ Y₀ X |
        MeasurableSpace.comap
          (fun ω : Ω => fun i : Fin p => if i ∈ s then (0 : ℝ) else X ω i)
          inferInstance]) ∧
    (∀ f : (Fin p → ℝ) → ℝ, Measurable f → MemLp (fun ω => f (X ω)) 2 μ →
      predRisk μ (Y₁ - Y₀) (fun ω => f (X ω)) =
        (∫ ω, (cateRV μ Y₁ Y₀ X ω - f (X ω)) ^ 2 ∂μ) +
          μ[Var[Y₁ - Y₀; μ | MeasurableSpace.comap X inferInstance]]) ∧
    (teVIM μ Y₁ Y₀ X s =
      ∫ ω, (cateRV μ Y₁ Y₀ X ω - cateSubRV μ Y₁ Y₀ X s ω) ^ 2 ∂μ) ∧
    (teVIM μ Y₁ Y₀ X s =
      Var[cateRV μ Y₁ Y₀ X; μ] - Var[cateSubRV μ Y₁ Y₀ X s; μ]) ∧
    (0 ≤ teVIM μ Y₁ Y₀ X s) ∧
    (teVIM μ Y₁ Y₀ X s =
      Var[fun ω => oreg 1 (X ω) - oreg 0 (X ω); μ] -
        Var[μ[fun ω => oreg 1 (X ω) - oreg 0 (X ω) |
          MeasurableSpace.comap
            (fun ω : Ω => fun i : Fin p => if i ∈ s then (0 : ℝ) else X ω i)
            inferInstance]; μ]) ∧
    (teVIM μ Y₁ Y₀ X Finset.univ = Var[cateRV μ Y₁ Y₀ X; μ]) ∧
    (0 < Var[cateRV μ Y₁ Y₀ X; μ] →
      ∃ v : ℝ, teVIMscaled μ Y₁ Y₀ X s = some v ∧ 0 ≤ v ∧ v ≤ 1) ∧
    (Var[cateRV μ Y₁ Y₀ X; μ] = 0 →
      teVIMscaled μ Y₁ Y₀ X s = none ∧ teVIM μ Y₁ Y₀ X s = 0) ∧
    (μ[aipwScore {ω | A ω = 1} X Y pscore (oreg 0) (oreg 1) |
        MeasurableSpace.comap X inferInstance] =ᵐ[μ]
      cateRV μ Y₁ Y₀ X) ∧
      (μ[aipwScore {ω | A ω = 1} X Y pscore (oreg 0) (oreg 1) |
        MeasurableSpace.comap
          (fun ω : Ω => fun i : Fin p => if i ∈ s then (0 : ℝ) else X ω i)
          inferInstance] =ᵐ[μ]
      cateSubRV μ Y₁ Y₀ X s) :=
  treatmentEffectVariableImportance_general μ X A Y Y₁ Y₀ pscore oreg s hX hA hY₁ hY₀ hAbin hcons
    hexch₁ hexch₀ hY₁₂ hY₀₂ hpscore hπdef hpos horeg hμdef

end WantedExt.Biology.TreatmentEffectVariableImportanceWanted
