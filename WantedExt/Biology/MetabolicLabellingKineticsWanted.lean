/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Metabolic-labelling kinetics of new and total RNA

The pulse, one-shot, pulse-series and chase kinetics of Qiu et al. (2022).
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
public theorem_wanted metabolic_labelling_kinetics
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

end WantedExt.Biology.MetabolicLabellingKineticsWanted
