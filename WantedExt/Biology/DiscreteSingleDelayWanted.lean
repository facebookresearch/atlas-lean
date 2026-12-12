/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

namespace WantedExt.Biology.DiscreteSingleDelayWanted

/-- Parameters of the discrete single-delay model of the intravenous glucose tolerance test: real
numbers `G_b`, `I_b`, `V_g`, `D_g`, `K_xgI`, `T_gh`, `K_xi`, `V_i`, `T_igmax`, `G_star`, `τ_g`, `γ`
and `I_ΔG`, with `G_b`, `I_b`, `V_g`, `D_g`, `K_xgI`, `K_xi`, `V_i`, `T_igmax`, `G_star` and `τ_g`
positive and `0 ≤ γ`; `T_gh` and `I_ΔG` are unrestricted. -/
structure Params where
  G_b : ℝ
  I_b : ℝ
  V_g : ℝ
  D_g : ℝ
  K_xgI : ℝ
  T_gh : ℝ
  K_xi : ℝ
  V_i : ℝ
  T_igmax : ℝ
  G_star : ℝ
  τ_g : ℝ
  γ : ℝ
  I_ΔG : ℝ
  G_b_pos : 0 < G_b
  I_b_pos : 0 < I_b
  V_g_pos : 0 < V_g
  D_g_pos : 0 < D_g
  K_xgI_pos : 0 < K_xgI
  K_xi_pos : 0 < K_xi
  V_i_pos : 0 < V_i
  T_igmax_pos : 0 < T_igmax
  G_star_pos : 0 < G_star
  τ_g_pos : 0 < τ_g
  γ_nonneg : 0 ≤ γ

/-- Glucose concentration increment from the intravenous bolus, `G_Δ = D_g / V_g`. -/
noncomputable def Params.G_Δ (p : Params) : ℝ := p.D_g / p.V_g

/-- `IsSolution p G I`: `G t > 0` for every real `t`; `G t = G_b` for `t < 0`; `G 0 = G_b + G_Δ` and
`I 0 = I_b + I_ΔG * G_Δ`; `G` and `I` are continuous on `[0, ∞)`; and at every `t ≥ 0` the right
derivatives (derivatives within `[t, ∞)`) are `G' t = -K_xgI * I t * G t + T_gh / V_g` and
`I' t = -K_xi * I t + (T_igmax / V_i) *
((G (t - τ_g) / G_star) ^ γ / (1 + (G (t - τ_g) / G_star) ^ γ))`, with real powers. -/
def IsSolution (p : Params) (G I : ℝ → ℝ) : Prop :=
  (∀ t : ℝ, 0 < G t) ∧
  (∀ t : ℝ, t < 0 → G t = p.G_b) ∧
  G 0 = p.G_b + p.G_Δ ∧
  I 0 = p.I_b + p.I_ΔG * p.G_Δ ∧
  ContinuousOn G (Set.Ici 0) ∧
  ContinuousOn I (Set.Ici 0) ∧
  (∀ t : ℝ, 0 ≤ t →
    HasDerivWithinAt G (-p.K_xgI * I t * G t + p.T_gh / p.V_g) (Set.Ici t) t) ∧
  (∀ t : ℝ, 0 ≤ t →
    HasDerivWithinAt I
      (-p.K_xi * I t + (p.T_igmax / p.V_i) *
        ((G (t - p.τ_g) / p.G_star) ^ p.γ /
          (1 + (G (t - p.τ_g) / p.G_star) ^ p.γ))) (Set.Ici t) t)

/-- The discrete single-delay model of the intravenous glucose tolerance test, specified by
exact agreement with `IsSolution`. Time is real, glucose is measured in mM, insulin in pM,
and time in minutes. Both trajectories are continuous on `[0, ∞)`, linking their initial values
to the subsequent trajectories. The equations use right derivatives within `Set.Ici t` at every
`t ≥ 0`, allowing the insulin derivative to jump at the delay breakpoint `t = τ_g`, where the
delayed glucose input uses the bolus value `G 0`. Only glucose has a prescribed negative-time
history; its bolus jump at zero is allowed. The glucose domain is positive, including when
the real exponent `γ` is zero.

Source: S. Panunzi, P. Palumbo and A. De Gaetano, "A discrete Single Delay Model for the
Intra-Venous Glucose Tolerance Test", Theoretical Biology and Medical Modelling 4 (2007), 35,
Methods, equations (1) and (2), history and initial conditions, and Table 3.
https://doi.org/10.1186/1742-4682-4-35 -/
def_wanted discrete_single_delay_model (p : Params) :
    { model : (ℝ → ℝ) → (ℝ → ℝ) → Prop //
      ∀ (G I : ℝ → ℝ), model G I ↔ IsSolution p G I }

end WantedExt.Biology.DiscreteSingleDelayWanted
