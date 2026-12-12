/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Metabolic-labelling kinetics of new and total RNA

The pulse solution (`labelledRNA` for new RNA and `totalRNA` for total RNA), the one-shot
slope (`labelSlope`) and the chase solution (`chaseRNA`) of Qiu et al. (2022). The theorem
`metabolic_labelling_kinetics` proves the pulse ODEs with their initial conditions, the
steady-state slope relation, the one-shot estimators of the degradation and transcription
rates and the total-RNA velocity, the strict increase of the pulse-series slopes towards `1`
with the log-linear identity, and the chase ODE with its initial condition.

Sources: X. Qiu, Y. Zhang, J. D. Martin-Rufino, C. Weng, S. Hosseinzadeh, D. Yang,
A. N. Pogson, M. Y. Hein, K. H. J. Min, L. Wang, et al., "Mapping transcriptomic vector
fields of single cells", Cell 185 (2022), https://doi.org/10.1016/j.cell.2021.12.045,
STAR Methods (Model 2 and its solutions, "One-shot experiment", "Kinetics (pulse)
experiment"); F. Erhard, M. A. P. Baptista, T. Krammer, et al., "scSLAM-seq reveals core
features of transcription dynamics in single cells", Nature 571 (2019), 419–423,
https://doi.org/10.1038/s41586-019-1369-y.
-/

@[expose] public section

namespace WantedExt.Biology.MetabolicLabellingKineticsWanted

open Filter Topology

/-- Labelled (new) RNA at time `t` of a labelling pulse: `ρα/γ · (1 - e^{-γt})`,
with synthesis rate `α`, degradation rate `γ` and labelling efficiency `ρ`.
Qiu et al. (2022, STAR Methods, Model 2) give this as the labelled-RNA solution of
$l' = \rho\alpha - \gamma l$, $l(0) = 0$, with synthesis rate $\alpha$, degradation rate $\gamma$
and labelling correction coefficient $\rho$. The formula is taken here for all real parameters;
when $\gamma = 0$, division by zero is read as $0$, so the value is $0$ (not the limit
$\rho\alpha t$). -/
noncomputable def labelledRNA (α γ ρ : ℝ) (t : ℝ) : ℝ :=
  ρ * α / γ * (1 - Real.exp (-γ * t))

/-- Total RNA at time `t`: `r₀ e^{-γt} + α/γ · (1 - e^{-γt})`, with initial
amount `r₀`.
Qiu et al. (2022, STAR Methods, Model 2) give this as the total-RNA solution of
$r' = \alpha - \gamma r$, $r(0) = r_0$, with synthesis rate $\alpha$ and degradation rate $\gamma$.
The formula is taken here for all real parameters; when $\gamma = 0$, division by zero is read
as $0$, so the value is $r_0$ (not $r_0 + \alpha t$). -/
noncomputable def totalRNA (α γ r₀ : ℝ) (t : ℝ) : ℝ :=
  r₀ * Real.exp (-γ * t) + α / γ * (1 - Real.exp (-γ * t))

/-- One-shot slope at labelling time `t`: `k = ρ(1 - e^{-γt})`, the
zero-intercept slope of labelled against total RNA across cells at steady state. -/
noncomputable def labelSlope (ρ γ : ℝ) (t : ℝ) : ℝ :=
  ρ * (1 - Real.exp (-γ * t))

/-- Labelled RNA at time `t` after wash-out (chase): `l₀ e^{-γt}`. -/
noncomputable def chaseRNA (γ l₀ : ℝ) (t : ℝ) : ℝ :=
  l₀ * Real.exp (-γ * t)

/-- The derivative of `t ↦ Real.exp (-γ * t)` is `Real.exp (-γ * t) * (-γ)`,
by the chain rule for `Real.exp` applied to the linear map `t ↦ -γ * t`. -/
private theorem hasDerivAt_exp_neg_mul (γ t : ℝ) :
    HasDerivAt (fun t => Real.exp (-γ * t)) (Real.exp (-γ * t) * (-γ)) t := by
  have hlin : HasDerivAt (fun t : ℝ => -γ * t) (-γ * 1) t :=
    HasDerivAt.const_mul (-γ) (hasDerivAt_id t)
  simpa using hlin.exp

/-- With `0 < γ`, `labelledRNA α γ ρ` has derivative `ρ * α - γ * labelledRNA α γ ρ t`
at every `t`, by scaling the derivative of `1 - Real.exp (-γ * t)` and simplifying the
resulting identity with `γ ≠ 0`. -/
private theorem hasDerivAt_labelledRNA (α γ ρ t : ℝ) (hγ : 0 < γ) :
    HasDerivAt (labelledRNA α γ ρ) (ρ * α - γ * labelledRNA α γ ρ t) t := by
  have hexp := hasDerivAt_exp_neg_mul γ t
  have hsub : HasDerivAt (fun t : ℝ => 1 - Real.exp (-γ * t))
      (-(Real.exp (-γ * t) * (-γ))) t :=
    HasDerivAt.const_sub 1 hexp
  have hmul := HasDerivAt.const_mul (ρ * α / γ) hsub
  have hEqFun : (fun y : ℝ => ρ * α / γ * (1 - Real.exp (-γ * y))) =
      labelledRNA α γ ρ := by
    funext y
    rfl
  have hEqDer : ρ * α / γ * (-(Real.exp (-γ * t) * (-γ))) =
      ρ * α - γ * labelledRNA α γ ρ t := by
    unfold labelledRNA
    have hγne : γ ≠ 0 := ne_of_gt hγ
    field_simp
    ring
  rw [hEqFun, hEqDer] at hmul
  exact hmul

/-- With `0 < γ`, `totalRNA α γ r₀` has derivative `α - γ * totalRNA α γ r₀ t` at
every `t`, by adding the derivatives of the decay term and the scaled `1 - Real.exp (-γ * t)`
term and simplifying the resulting identity with `γ ≠ 0`. -/
private theorem hasDerivAt_totalRNA (α γ r₀ t : ℝ) (hγ : 0 < γ) :
    HasDerivAt (totalRNA α γ r₀) (α - γ * totalRNA α γ r₀ t) t := by
  have hexp := hasDerivAt_exp_neg_mul γ t
  have h1 : HasDerivAt (fun t : ℝ => r₀ * Real.exp (-γ * t))
      (r₀ * (Real.exp (-γ * t) * (-γ))) t :=
    HasDerivAt.const_mul r₀ hexp
  have hsub : HasDerivAt (fun t : ℝ => 1 - Real.exp (-γ * t))
      (-(Real.exp (-γ * t) * (-γ))) t :=
    HasDerivAt.const_sub 1 hexp
  have h2 : HasDerivAt (fun t : ℝ => α / γ * (1 - Real.exp (-γ * t)))
      (α / γ * (-(Real.exp (-γ * t) * (-γ)))) t :=
    HasDerivAt.const_mul (α / γ) hsub
  have hadd := h1.add h2
  have hEqFun : ((fun t : ℝ => r₀ * Real.exp (-γ * t)) +
      fun t : ℝ => α / γ * (1 - Real.exp (-γ * t))) = totalRNA α γ r₀ := by
    funext y
    rfl
  have hEqDer : r₀ * (Real.exp (-γ * t) * (-γ)) +
      α / γ * (-(Real.exp (-γ * t) * (-γ))) = α - γ * totalRNA α γ r₀ t := by
    unfold totalRNA
    have hγne : γ ≠ 0 := ne_of_gt hγ
    field_simp
    ring
  rw [hEqFun, hEqDer] at hadd
  exact hadd

/-- `chaseRNA γ l₀` has derivative `-γ * chaseRNA γ l₀ t` at every `t`, by scaling the
derivative of `Real.exp (-γ * t)`. -/
private theorem hasDerivAt_chaseRNA (γ l₀ t : ℝ) :
    HasDerivAt (chaseRNA γ l₀) (-γ * chaseRNA γ l₀ t) t := by
  have hexp := hasDerivAt_exp_neg_mul γ t
  have hmul : HasDerivAt (fun t : ℝ => l₀ * Real.exp (-γ * t))
      (l₀ * (Real.exp (-γ * t) * (-γ))) t :=
    HasDerivAt.const_mul l₀ hexp
  have hEqFun : (fun y : ℝ => l₀ * Real.exp (-γ * y)) = chaseRNA γ l₀ := by
    funext y
    rfl
  have hEqDer : l₀ * (Real.exp (-γ * t) * (-γ)) = -γ * chaseRNA γ l₀ t := by
    unfold chaseRNA
    ring
  rw [hEqFun, hEqDer] at hmul
  exact hmul

/-- `labelledRNA α γ ρ 0 = 0`, since `Real.exp 0 = 1`. -/
private theorem labelledRNA_zero (α γ ρ : ℝ) : labelledRNA α γ ρ 0 = 0 := by
  unfold labelledRNA
  simp

/-- `totalRNA α γ r₀ 0 = r₀`, since `Real.exp 0 = 1`. -/
private theorem totalRNA_zero (α γ r₀ : ℝ) : totalRNA α γ r₀ 0 = r₀ := by
  unfold totalRNA
  simp

/-- `chaseRNA γ l₀ 0 = l₀`, since `Real.exp 0 = 1`. -/
private theorem chaseRNA_zero (γ l₀ : ℝ) : chaseRNA γ l₀ 0 = l₀ := by
  unfold chaseRNA
  simp

/-- Under the steady-state hypothesis `totalRNA α γ r₀ t = α / γ`,
`labelledRNA α γ ρ t` equals `labelSlope ρ γ t * totalRNA α γ r₀ t`, by rewriting with
the hypothesis. -/
private theorem steady_state_labelled (α γ ρ r₀ t : ℝ)
    (h : totalRNA α γ r₀ t = α / γ) :
    labelledRNA α γ ρ t = labelSlope ρ γ t * totalRNA α γ r₀ t := by
  unfold labelledRNA labelSlope
  rw [h]
  ring

/-- With `0 < γ` and `0 < t`, `0 < 1 - Real.exp (-γ * t)`, since `-γ * t < 0` makes
`Real.exp (-γ * t) < 1`. -/
private theorem exp_sub_pos (γ t : ℝ) (hγ : 0 < γ) (ht : 0 < t) :
    0 < 1 - Real.exp (-γ * t) := by
  have hneg : -γ * t < 0 := by
    have hpos : 0 < γ * t := mul_pos hγ ht
    have heq : -γ * t = -(γ * t) := by ring
    rw [heq]
    linarith
  have hexp : Real.exp (-γ * t) < 1 := Real.exp_lt_one_iff.mpr hneg
  linarith

/-- `-Real.log (1 - labelSlope 1 γ t) = γ * t` for all `γ` and `t`, since
`1 - labelSlope 1 γ t` is `Real.exp (-γ * t)`. -/
private theorem neg_log_labelSlope_one (γ t : ℝ) :
    -Real.log (1 - labelSlope 1 γ t) = γ * t := by
  unfold labelSlope
  have h : (1 : ℝ) - 1 * (1 - Real.exp (-γ * t)) = Real.exp (-γ * t) := by ring
  rw [h, Real.log_exp]
  ring

/-- With `0 < t`, `γ = -(1 / t) * Real.log (1 - labelSlope 1 γ t)`, by dividing the
log-linear identity by the nonzero `t`. -/
private theorem gamma_form (γ t : ℝ) (ht : 0 < t) :
    γ = -(1 / t) * Real.log (1 - labelSlope 1 γ t) := by
  have htne : t ≠ 0 := ne_of_gt ht
  have hlog := neg_log_labelSlope_one γ t
  calc γ = (1 / t) * (γ * t) := by field_simp
    _ = (1 / t) * (-Real.log (1 - labelSlope 1 γ t)) := by rw [hlog]
    _ = -(1 / t) * Real.log (1 - labelSlope 1 γ t) := by ring

/-- With `0 < γ` and `0 < t`, `α = γ * labelledRNA α γ 1 t / (1 - Real.exp (-γ * t))`,
clearing the nonzero denominator `1 - Real.exp (-γ * t)` and simplifying with `γ ≠ 0`. -/
private theorem alpha_form_div (α γ t : ℝ) (hγ : 0 < γ) (ht : 0 < t) :
    α = γ * labelledRNA α γ 1 t / (1 - Real.exp (-γ * t)) := by
  have hγne : γ ≠ 0 := ne_of_gt hγ
  have hpos := exp_sub_pos γ t hγ ht
  have hne : (1 - Real.exp (-γ * t)) ≠ 0 := ne_of_gt hpos
  rw [eq_div_iff hne]
  unfold labelledRNA
  field_simp

/-- `labelSlope 1 γ t = 1 - Real.exp (-γ * t)`. -/
private theorem labelSlope_one_eq (γ t : ℝ) :
    labelSlope 1 γ t = 1 - Real.exp (-γ * t) := by
  unfold labelSlope
  ring

/-- With `0 < γ` and `0 < t`, `α = γ / labelSlope 1 γ t * labelledRNA α γ 1 t`, by
rewriting the slope as `1 - Real.exp (-γ * t)` in the division form. -/
private theorem alpha_form_slope (α γ t : ℝ) (hγ : 0 < γ) (ht : 0 < t) :
    α = γ / labelSlope 1 γ t * labelledRNA α γ 1 t := by
  have h1 := alpha_form_div α γ t hγ ht
  rw [labelSlope_one_eq]
  calc α = γ * labelledRNA α γ 1 t / (1 - Real.exp (-γ * t)) := h1
    _ = γ / (1 - Real.exp (-γ * t)) * labelledRNA α γ 1 t := by ring

/-- Under the transcription-rate identity `α = γ / labelSlope 1 γ t * labelledRNA α γ 1 t`,
the total-RNA velocity `α - γ * totalRNA α γ r₀ t` equals the estimator form, by
congruence. -/
private theorem velocity_form (α γ r₀ t : ℝ)
    (hα : α = γ / labelSlope 1 γ t * labelledRNA α γ 1 t) :
    α - γ * totalRNA α γ r₀ t =
      γ / labelSlope 1 γ t * labelledRNA α γ 1 t - γ * totalRNA α γ r₀ t := by
  exact congrArg (fun x : ℝ => x - γ * totalRNA α γ r₀ t) hα

/-- With `0 < γ`, `labelSlope 1 γ` is strictly monotone, since `t ↦ -γ * t` is strictly
antitone while `Real.exp` is strictly monotone. -/
private theorem strictMono_labelSlope_one (γ : ℝ) (hγ : 0 < γ) :
    StrictMono (labelSlope 1 γ) := by
  intro a b hab
  unfold labelSlope
  have h1 : -γ * b < -γ * a := by
    have hpos : 0 < γ * (b - a) := mul_pos hγ (sub_pos.mpr hab)
    have heq : -γ * b - -γ * a = -(γ * (b - a)) := by ring
    linarith
  have h2 : Real.exp (-γ * b) < Real.exp (-γ * a) := Real.exp_lt_exp.mpr h1
  have h3 : (1 : ℝ) * (1 - Real.exp (-γ * a)) < 1 * (1 - Real.exp (-γ * b)) := by
    have hlt : (1 : ℝ) - Real.exp (-γ * a) < 1 - Real.exp (-γ * b) := by linarith
    linarith
  exact h3

/-- With `0 < γ`, `labelSlope 1 γ` tends to `1` at infinity, since
`Real.exp (-γ * t)` tends to `0` along `t * γ → ∞`. -/
private theorem tendsto_labelSlope_one (γ : ℝ) (hγ : 0 < γ) :
    Tendsto (labelSlope 1 γ) atTop (𝓝 1) := by
  have hlin : Tendsto (fun t : ℝ => t * γ) atTop atTop :=
    Tendsto.atTop_mul_const hγ tendsto_id
  have hexp0 : Tendsto (fun t : ℝ => Real.exp (-γ * t)) atTop (𝓝 0) := by
    have hcomp : Tendsto ((fun x : ℝ => Real.exp (-x)) ∘ fun t : ℝ => t * γ) atTop
        (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp hlin
    have heq : (fun t : ℝ => Real.exp (-γ * t)) =
        (fun x : ℝ => Real.exp (-x)) ∘ fun t : ℝ => t * γ := by
      funext t
      simp only [Function.comp_apply]
      congr 1
      ring
    rw [heq]
    exact hcomp
  have hsub : Tendsto (fun t : ℝ => 1 - Real.exp (-γ * t)) atTop (𝓝 (1 - 0)) :=
    Tendsto.const_sub 1 hexp0
  rw [sub_zero] at hsub
  have heq2 : labelSlope 1 γ = fun t : ℝ => 1 - Real.exp (-γ * t) := by
    funext t
    unfold labelSlope
    ring
  rw [heq2]
  exact hsub

/-- **Metabolic-labelling kinetics of new and total RNA.** For one gene in one cell, with
synthesis rate `α ≥ 0`, degradation rate `γ > 0`, labelling efficiency `ρ ∈ (0, 1]` and
initial total RNA `r₀`, the labelled RNA `labelledRNA α γ ρ` and the total RNA
`totalRNA α γ r₀` satisfy `l̇ = ρα - γl` and `ṙ = α - γr` for `t ≥ 0`, with
`l(0) = 0` and `r(0) = r₀`. At steady state (`r = α/γ`), `l = k·r` with
`k = labelSlope ρ γ t`. With labelled RNA corrected so that `ρ = 1`, for `t > 0` the
degradation rate is `γ = -(1/t) ln(1 - k)`, the transcription rate is
`α = γl/(1 - e^{-γt}) = (γ/k)l`, and the total-RNA velocity is
`ṙ = α - γr = (γ/k)l - γr`. For labelling times `t₁ < ⋯ < t_J` the slopes
`k(t_j) = 1 - e^{-γt_j}` strictly increase towards `1`, and
`-ln(1 - k(t_j)) = γt_j`. After wash-out, labelled RNA follows `chaseRNA γ l₀`,
which satisfies `l̇ = -γl` for `t ≥ 0` with `l(0) = l₀`. The positivity `t > 0` is
supplied where the statement divides by `t` or by `k`.

Sources: X. Qiu, Y. Zhang, J. D. Martin-Rufino, C. Weng, S. Hosseinzadeh, D. Yang,
A. N. Pogson, M. Y. Hein, K. H. J. Min, L. Wang, et al., "Mapping transcriptomic vector
fields of single cells", Cell 185 (2022), https://doi.org/10.1016/j.cell.2021.12.045,
STAR Methods (Model 2 and its solutions, "One-shot experiment", "Kinetics (pulse)
experiment"); F. Erhard, M. A. P. Baptista, T. Krammer, et al., "scSLAM-seq reveals core
features of transcription dynamics in single cells", Nature 571 (2019), 419–423,
https://doi.org/10.1038/s41586-019-1369-y. -/
public theorem metabolic_labelling_kinetics
    (α γ ρ r₀ l₀ : ℝ) (hα : 0 ≤ α) (hγ : 0 < γ) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) :
    (∀ t, 0 ≤ t → HasDerivAt (labelledRNA α γ ρ) (ρ * α - γ * labelledRNA α γ ρ t) t) ∧
    (∀ t, 0 ≤ t → HasDerivAt (totalRNA α γ r₀) (α - γ * totalRNA α γ r₀ t) t) ∧
    labelledRNA α γ ρ 0 = 0 ∧
    totalRNA α γ r₀ 0 = r₀ ∧
    (∀ t, totalRNA α γ r₀ t = α / γ →
      labelledRNA α γ ρ t = labelSlope ρ γ t * totalRNA α γ r₀ t) ∧
    (∀ t, 0 < t → γ = -(1 / t) * Real.log (1 - labelSlope 1 γ t)) ∧
    (∀ t, 0 < t → α = γ * labelledRNA α γ 1 t / (1 - Real.exp (-γ * t))) ∧
    (∀ t, 0 < t → α = γ / labelSlope 1 γ t * labelledRNA α γ 1 t) ∧
    (∀ t, 0 < t → α - γ * totalRNA α γ r₀ t =
      γ / labelSlope 1 γ t * labelledRNA α γ 1 t - γ * totalRNA α γ r₀ t) ∧
    (∀ (J : ℕ) (t : Fin J → ℝ), StrictMono t →
      StrictMono (fun j => labelSlope 1 γ (t j))) ∧
    Tendsto (labelSlope 1 γ) atTop (𝓝 1) ∧
    (∀ t, -Real.log (1 - labelSlope 1 γ t) = γ * t) ∧
    (∀ t, 0 ≤ t → HasDerivAt (chaseRNA γ l₀) (-γ * chaseRNA γ l₀ t) t) ∧
    chaseRNA γ l₀ 0 = l₀
    := by
  have _ := hα
  have _ := hρ0
  have _ := hρ1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t _
    exact hasDerivAt_labelledRNA α γ ρ t hγ
  · intro t _
    exact hasDerivAt_totalRNA α γ r₀ t hγ
  · exact labelledRNA_zero α γ ρ
  · exact totalRNA_zero α γ r₀
  · intro t h
    exact steady_state_labelled α γ ρ r₀ t h
  · intro t ht
    exact gamma_form γ t ht
  · intro t ht
    exact alpha_form_div α γ t hγ ht
  · intro t ht
    exact alpha_form_slope α γ t hγ ht
  · intro t ht
    exact velocity_form α γ r₀ t (alpha_form_slope α γ t hγ ht)
  · intro J t ht
    exact (strictMono_labelSlope_one γ hγ).comp ht
  · exact tendsto_labelSlope_one γ hγ
  · intro t
    exact neg_log_labelSlope_one γ t
  · intro t _
    exact hasDerivAt_chaseRNA γ l₀ t
  · exact chaseRNA_zero γ l₀

end WantedExt.Biology.MetabolicLabellingKineticsWanted
