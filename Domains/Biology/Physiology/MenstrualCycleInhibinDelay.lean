/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Menstrual cycle model with inhibin delay

The solution predicate of the Margolskee–Selgrade model of hormonal control of the menstrual
cycle, with a delayed inhibin feedback on FSH synthesis.
-/

@[expose] public section

namespace WantedExt.Biology.MenstrualCycleInhibinDelayWanted

structure State where
  RP_LH : ℝ
  LH : ℝ
  RP_FSH : ℝ
  FSH : ℝ
  ReF : ℝ
  SeF : ℝ
  PrF : ℝ
  Ov₁ : ℝ
  Ov₂ : ℝ
  Lut₁ : ℝ
  Lut₂ : ℝ
  Lut₃ : ℝ
  Lut₄ : ℝ
  nonneg : 0 ≤ RP_LH ∧ 0 ≤ LH ∧ 0 ≤ RP_FSH ∧ 0 ≤ FSH ∧
    0 ≤ ReF ∧ 0 ≤ SeF ∧ 0 ≤ PrF ∧ 0 ≤ Ov₁ ∧ 0 ≤ Ov₂ ∧
    0 ≤ Lut₁ ∧ 0 ≤ Lut₂ ∧ 0 ≤ Lut₃ ∧ 0 ≤ Lut₄

structure Parameters where
  e₀ : ℝ
  e₁ : ℝ
  e₂ : ℝ
  e₃ : ℝ
  p₀ : ℝ
  p₁ : ℝ
  p₂ : ℝ
  h₀ : ℝ
  h₁ : ℝ
  h₂ : ℝ
  h₃ : ℝ
  τ : ℝ
  v : ℝ
  V₀_LH : ℝ
  V₁_LH : ℝ
  Km_LH : ℝ
  Ki_LH_P : ℝ
  k_LH : ℝ
  c_LH_P : ℝ
  c_LH_E : ℝ
  a_LH : ℝ
  V_FSH : ℝ
  Ki_FSH_Inh : ℝ
  k_FSH : ℝ
  c_FSH_P : ℝ
  c_FSH_E : ℝ
  a_FSH : ℝ
  b : ℝ
  c₁ : ℝ
  c₂ : ℝ
  α : ℝ
  c₃ : ℝ
  β : ℝ
  c₄ : ℝ
  c₅ : ℝ
  γ : ℝ
  d₁ : ℝ
  d₂ : ℝ
  k₁ : ℝ
  k₂ : ℝ
  k₃ : ℝ
  k₄ : ℝ
  positive : 0 < e₀ ∧ 0 < e₁ ∧ 0 < e₂ ∧ 0 < e₃ ∧
    0 < p₁ ∧ 0 < p₂ ∧
    0 < h₀ ∧ 0 < h₁ ∧ 0 < h₂ ∧ 0 < h₃ ∧
    0 < τ ∧ 0 < v ∧
    0 < V₀_LH ∧ 0 < V₁_LH ∧ 0 < Km_LH ∧ 0 < Ki_LH_P ∧
    0 < k_LH ∧ 0 < c_LH_P ∧ 0 < c_LH_E ∧ 0 < a_LH ∧
    0 < V_FSH ∧ 0 < Ki_FSH_Inh ∧ 0 < k_FSH ∧ 0 < c_FSH_P ∧
    0 < c_FSH_E ∧ 0 < a_FSH ∧
    0 < b ∧ 0 < c₁ ∧ 0 < c₂ ∧ 0 < α ∧ 0 < c₃ ∧ 0 < β ∧
    0 < c₄ ∧ 0 < c₅ ∧ 0 < γ ∧ 0 < d₁ ∧ 0 < d₂ ∧
    0 < k₁ ∧ 0 < k₂ ∧ 0 < k₃ ∧ 0 < k₄
  p0_eq : p₀ = 0

noncomputable def estradiol (p : Parameters) (x : State) : ℝ :=
  p.e₀ + p.e₁ * x.SeF + p.e₂ * x.PrF + p.e₃ * x.Lut₄

noncomputable def progesterone (p : Parameters) (x : State) : ℝ :=
  p.p₀ + p.p₁ * x.Lut₃ + p.p₂ * x.Lut₄

noncomputable def inhibin (p : Parameters) (x : State) : ℝ :=
  p.h₀ + p.h₁ * x.PrF + p.h₂ * x.Lut₂ + p.h₃ * x.Lut₃

noncomputable def lhRelease (p : Parameters) (x : State) : ℝ :=
  p.k_LH * (1 + p.c_LH_P * progesterone p x) * x.RP_LH /
    (1 + p.c_LH_E * estradiol p x)

noncomputable def fshRelease (p : Parameters) (x : State) : ℝ :=
  p.k_FSH * (1 + p.c_FSH_P * progesterone p x) * x.RP_FSH /
    (1 + p.c_FSH_E * estradiol p x ^ 2)

attribute [nolint docBlame] State State.LH State.FSH State.ReF
  State.SeF State.PrF State.Ov₁ State.Ov₂ State.Lut₁ State.Lut₂ State.Lut₃ State.Lut₄
  Parameters Parameters.e₀ Parameters.e₁ Parameters.e₂ Parameters.e₃ Parameters.p₀
  Parameters.p₁ Parameters.p₂ Parameters.h₀ Parameters.h₁ Parameters.h₂ Parameters.h₃
  Parameters.τ Parameters.v Parameters.b Parameters.c₁ Parameters.c₂ Parameters.α
  Parameters.c₃ Parameters.β Parameters.c₄ Parameters.c₅ Parameters.γ Parameters.d₁
  Parameters.d₂ Parameters.k₁ Parameters.k₂ Parameters.k₃ Parameters.k₄
  estradiol progesterone inhibin lhRelease fshRelease

attribute [nolint docBlame defsWithUnderscore] State.RP_LH State.RP_FSH Parameters.V₀_LH
  Parameters.V₁_LH Parameters.Km_LH Parameters.Ki_LH_P Parameters.k_LH Parameters.c_LH_P
  Parameters.c_LH_E Parameters.a_LH Parameters.V_FSH Parameters.Ki_FSH_Inh Parameters.k_FSH
  Parameters.c_FSH_P Parameters.c_FSH_E Parameters.a_FSH
  Parameters.V₁_LH Parameters.Km_LH Parameters.Ki_LH_P Parameters.k_LH Parameters.c_LH_P
  Parameters.c_LH_E Parameters.a_LH Parameters.V_FSH Parameters.Ki_FSH_Inh Parameters.k_FSH
  Parameters.c_FSH_P Parameters.c_FSH_E Parameters.a_FSH

/-- **Menstrual cycle model with inhibin delay.** For parameters `p` (every parameter
positive except `p₀ = 0`, including the delay `τ > 0`, the blood volume `v > 0` and
the real exponents `α > 0`, `β > 0`, `γ > 0`), the predicate `IsSolution` holds of
a trajectory `x : ℝ → State` exactly when, at every time `t`, all thirteen
differential equations (S1)–(S13) hold. The pituitary equations are
`d/dt RP_LH = (V₀_LH + V₁_LH * E₂^8 / (Km_LH^8 + E₂^8)) / (1 + P₄ / Ki_LH_P) - k_LH * (1 + c_LH_P *
P₄) * RP_LH / (1 + c_LH_E * E₂)` (S1),
`d/dt LH = k_LH * (1 + c_LH_P * P₄) * RP_LH / (1 + c_LH_E * E₂) / v - a_LH * LH` (S2),
`d/dt RP_FSH = V_FSH / (1 + Inh(t - τ) / Ki_FSH_Inh) - k_FSH * (1 + c_FSH_P * P₄) * RP_FSH / (1 +
c_FSH_E * E₂^2)` (S3),
`d/dt FSH = k_FSH * (1 + c_FSH_P * P₄) * RP_FSH / (1 + c_FSH_E * E₂^2) / v - a_FSH * FSH` (S4).
The ovarian equations are
`d/dt ReF = b * FSH + (c₁ * FSH - c₂ * LH^α) * ReF` (S5),
`d/dt SeF = c₂ * LH^α * ReF + (c₃ * LH^β - c₄ * LH) * SeF` (S6),
`d/dt PrF = c₄ * LH * SeF - c₅ * LH^γ * PrF` (S7),
`d/dt Ov₁ = c₅ * LH^γ * PrF - d₁ * Ov₁` (S8),
`d/dt Ov₂ = d₁ * Ov₁ - d₂ * Ov₂` (S9),
`d/dt Lut₁ = d₂ * Ov₂ - k₁ * Lut₁` (S10),
`d/dt Lut₂ = k₁ * Lut₁ - k₂ * Lut₂` (S11),
`d/dt Lut₃ = k₂ * Lut₂ - k₃ * Lut₃` (S12),
`d/dt Lut₄ = k₃ * Lut₃ - k₄ * Lut₄` (S13).
The ovarian hormones are `E₂ = e₀ + e₁ * SeF + e₂ * PrF + e₃ * Lut₄` (A1),
`P₄ = p₀ + p₁ * Lut₃ + p₂ * Lut₄` (A2) and
`Inh = h₀ + h₁ * PrF + h₂ * Lut₂ + h₃ * Lut₃` (A3); only the inhibin in FSH
synthesis is delayed, all other terms use current values. Real LH powers use
`Real.rpow` on the nonnegative concentration. Nonnegativity of the thirteen state
variables and the parameter signs are encoded in `State` and `Parameters`.

Source: A. Margolskee and J. F. Selgrade, "Dynamics and bifurcation of a model for
hormonal control of the menstrual cycle with inhibin delay", Mathematical Biosciences
234(2) (2011) 95–107, Section 2, the auxiliary equations (A1)–(A3), System (S1)–(S13)
and Table 1; Section 3, the inhibin delay and the simulation initial values,
https://doi.org/10.1016/j.mbs.2011.09.001. -/
public def menstrualCycleInhibinDelayModel (p : Parameters) :
    { IsSolution : (ℝ → State) → Prop //
      ∀ x : ℝ → State, IsSolution x ↔ ∀ t : ℝ,
        HasDerivAt (fun s => (x s).RP_LH)
          ((p.V₀_LH + p.V₁_LH * estradiol p (x t) ^ 8 /
              (p.Km_LH ^ 8 + estradiol p (x t) ^ 8)) /
            (1 + progesterone p (x t) / p.Ki_LH_P) -
            lhRelease p (x t)) t ∧
        HasDerivAt (fun s => (x s).LH)
          (lhRelease p (x t) / p.v - p.a_LH * (x t).LH) t ∧
        HasDerivAt (fun s => (x s).RP_FSH)
          (p.V_FSH / (1 + inhibin p (x (t - p.τ)) / p.Ki_FSH_Inh) -
            fshRelease p (x t)) t ∧
        HasDerivAt (fun s => (x s).FSH)
          (fshRelease p (x t) / p.v - p.a_FSH * (x t).FSH) t ∧
        HasDerivAt (fun s => (x s).ReF)
          (p.b * (x t).FSH +
            (p.c₁ * (x t).FSH - p.c₂ * Real.rpow (x t).LH p.α) * (x t).ReF) t ∧
        HasDerivAt (fun s => (x s).SeF)
          (p.c₂ * Real.rpow (x t).LH p.α * (x t).ReF +
            (p.c₃ * Real.rpow (x t).LH p.β - p.c₄ * (x t).LH) * (x t).SeF) t ∧
        HasDerivAt (fun s => (x s).PrF)
          (p.c₄ * (x t).LH * (x t).SeF -
            p.c₅ * Real.rpow (x t).LH p.γ * (x t).PrF) t ∧
        HasDerivAt (fun s => (x s).Ov₁)
          (p.c₅ * Real.rpow (x t).LH p.γ * (x t).PrF - p.d₁ * (x t).Ov₁) t ∧
        HasDerivAt (fun s => (x s).Ov₂)
          (p.d₁ * (x t).Ov₁ - p.d₂ * (x t).Ov₂) t ∧
        HasDerivAt (fun s => (x s).Lut₁)
          (p.d₂ * (x t).Ov₂ - p.k₁ * (x t).Lut₁) t ∧
        HasDerivAt (fun s => (x s).Lut₂)
          (p.k₁ * (x t).Lut₁ - p.k₂ * (x t).Lut₂) t ∧
        HasDerivAt (fun s => (x s).Lut₃)
          (p.k₂ * (x t).Lut₂ - p.k₃ * (x t).Lut₃) t ∧
        HasDerivAt (fun s => (x s).Lut₄)
          (p.k₃ * (x t).Lut₃ - p.k₄ * (x t).Lut₄) t } :=
  ⟨_, fun _ => Iff.rfl⟩

end WantedExt.Biology.MenstrualCycleInhibinDelayWanted
