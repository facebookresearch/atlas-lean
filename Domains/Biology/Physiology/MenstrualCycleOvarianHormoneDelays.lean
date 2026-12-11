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
# Menstrual cycle model with ovarian-hormone delays

The thirteen delay differential equations of Selgrade, Harris and Pasteur for the hormonal control
of the menstrual cycle, as a predicate on a trajectory at each time.
-/

@[expose] public section

namespace Domains.Biology.Physiology.MenstrualCycleOvarianHormoneDelays

/-- **State of the Selgrade–Harris–Pasteur menstrual cycle model.** The two pituitary pools, two
blood concentrations and nine ovarian tissue masses. -/
structure State where
  RP_LH : ℝ
  LH : ℝ
  RP_FSH : ℝ
  FSH : ℝ
  MsF : ℝ
  SeF : ℝ
  PrF : ℝ
  Sc₁ : ℝ
  Sc₂ : ℝ
  Lut₁ : ℝ
  Lut₂ : ℝ
  Lut₃ : ℝ
  Lut₄ : ℝ
  nonneg : 0 ≤ RP_LH ∧ 0 ≤ LH ∧ 0 ≤ RP_FSH ∧ 0 ≤ FSH ∧
    0 ≤ MsF ∧ 0 ≤ SeF ∧ 0 ≤ PrF ∧ 0 ≤ Sc₁ ∧ 0 ≤ Sc₂ ∧
    0 ≤ Lut₁ ∧ 0 ≤ Lut₂ ∧ 0 ≤ Lut₃ ∧ 0 ≤ Lut₄

/-- **Parameters of the Selgrade–Harris–Pasteur menstrual cycle model.** Positive rate, gain,
saturation and volume parameters, nonnegative auxiliary coefficients and delays, and real exponents.
-/
structure Parameters where
  V₀_LH : ℝ
  V₁_LH : ℝ
  Km_LH : ℝ
  Ki_LH_P : ℝ
  k_LH : ℝ
  c_LH_P : ℝ
  c_LH_E : ℝ
  a_LH : ℝ
  V_FSH : ℝ
  Ki_FSH_Ih : ℝ
  k_FSH : ℝ
  c_FSH_P : ℝ
  c_FSH_E : ℝ
  a_FSH : ℝ
  v : ℝ
  b : ℝ
  c₁ : ℝ
  c₂ : ℝ
  c₃ : ℝ
  c₄ : ℝ
  c₅ : ℝ
  d₁ : ℝ
  d₂ : ℝ
  k₁ : ℝ
  k₂ : ℝ
  k₃ : ℝ
  k₄ : ℝ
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
  d_E : ℝ
  d_P : ℝ
  d_Ih : ℝ
  α : ℝ
  β : ℝ
  γ : ℝ
  positive : 0 < V₀_LH ∧ 0 < V₁_LH ∧ 0 < Km_LH ∧ 0 < Ki_LH_P ∧
    0 < k_LH ∧ 0 < c_LH_P ∧ 0 < c_LH_E ∧ 0 < a_LH ∧
    0 < V_FSH ∧ 0 < Ki_FSH_Ih ∧ 0 < k_FSH ∧ 0 < c_FSH_P ∧
    0 < c_FSH_E ∧ 0 < a_FSH ∧ 0 < v ∧ 0 < b ∧
    0 < c₁ ∧ 0 < c₂ ∧ 0 < c₃ ∧ 0 < c₄ ∧ 0 < c₅ ∧
    0 < d₁ ∧ 0 < d₂ ∧ 0 < k₁ ∧ 0 < k₂ ∧ 0 < k₃ ∧ 0 < k₄
  auxiliary_nonneg : 0 ≤ e₀ ∧ 0 ≤ e₁ ∧ 0 ≤ e₂ ∧ 0 ≤ e₃ ∧
    0 ≤ p₀ ∧ 0 ≤ p₁ ∧ 0 ≤ p₂ ∧ 0 ≤ h₀ ∧ 0 ≤ h₁ ∧ 0 ≤ h₂ ∧ 0 ≤ h₃
  delay_nonneg : 0 ≤ d_E ∧ 0 ≤ d_P ∧ 0 ≤ d_Ih

/-- **Estradiol in the Selgrade–Harris–Pasteur menstrual cycle model.** Estradiol from secondary and
primary follicles and the fourth luteal stage (A1). -/
noncomputable def estradiol (p : Parameters) (x : State) : ℝ :=
  p.e₀ + p.e₁ * x.SeF + p.e₂ * x.PrF + p.e₃ * x.Lut₄

/-- **Progesterone in the Selgrade–Harris–Pasteur menstrual cycle model.** Progesterone from the
third and fourth luteal stages (A2). -/
noncomputable def progesterone (p : Parameters) (x : State) : ℝ :=
  p.p₀ + p.p₁ * x.Lut₃ + p.p₂ * x.Lut₄

/-- **Inhibin in the Selgrade–Harris–Pasteur menstrual cycle model.** Inhibin from primary follicles
and the third and fourth luteal stages (A3). -/
noncomputable def inhibin (p : Parameters) (x : State) : ℝ :=
  p.h₀ + p.h₁ * x.PrF + p.h₂ * x.Lut₃ + p.h₃ * x.Lut₄

/-- **LH release in the Selgrade–Harris–Pasteur menstrual cycle model.** LH release using current
progesterone and estradiol. -/
noncomputable def lhRelease (p : Parameters) (x : State) : ℝ :=
  p.k_LH * (1 + p.c_LH_P * progesterone p x) * x.RP_LH /
    (1 + p.c_LH_E * estradiol p x)

/-- **FSH release in the Selgrade–Harris–Pasteur menstrual cycle model.** FSH release using current
progesterone and squared estradiol. -/
noncomputable def fshRelease (p : Parameters) (x : State) : ℝ :=
  p.k_FSH * (1 + p.c_FSH_P * progesterone p x) * x.RP_FSH /
    (1 + p.c_FSH_E * estradiol p x ^ 2)

/-- **Menstrual cycle model with ovarian-hormone delays.** A trajectory `x` satisfies the model
at time `t` when all thirteen differential equations (S1)–(S13) hold at `t`, with ovarian hormones
(A1)–(A3) given by `estradiol`, `progesterone` and `inhibin`. Delayed estradiol and
progesterone regulate LH synthesis, and delayed inhibin regulates FSH synthesis;
release fluxes and all ovarian transitions use current values. The exponents `α`, `β`
and `γ` are real and use `Real.rpow`.

The sign assumptions are encoded in `State` and `Parameters`, allowing zero auxiliary
coefficients and zero delays.

Source: J. Selgrade, L. Harris and R. Pasteur, "A model for hormonal control of the
menstrual cycle: Structural consistency but sensitivity with regard to data",
Journal of Theoretical Biology 260(4) (2009), 572–580, Section 2, (S1)–(S13) and
(A1)–(A3), https://doi.org/10.1016/j.jtbi.2009.06.017. -/
def MenstrualCycleModel (p : Parameters) (x : ℝ → State) (t : ℝ) : Prop :=
  HasDerivAt (fun s => (x s).RP_LH)
    ((p.V₀_LH + p.V₁_LH * estradiol p (x (t - p.d_E)) ^ 8 /
        (p.Km_LH ^ 8 + estradiol p (x (t - p.d_E)) ^ 8)) /
      (1 + progesterone p (x (t - p.d_P)) / p.Ki_LH_P) -
      lhRelease p (x t)) t ∧
  HasDerivAt (fun s => (x s).LH)
    (lhRelease p (x t) / p.v - p.a_LH * (x t).LH) t ∧
  HasDerivAt (fun s => (x s).RP_FSH)
    (p.V_FSH / (1 + inhibin p (x (t - p.d_Ih)) / p.Ki_FSH_Ih) -
      fshRelease p (x t)) t ∧
  HasDerivAt (fun s => (x s).FSH)
    (fshRelease p (x t) / p.v - p.a_FSH * (x t).FSH) t ∧
  HasDerivAt (fun s => (x s).MsF)
    (p.b * (x t).FSH +
      (p.c₁ * (x t).FSH - p.c₂ * Real.rpow (x t).LH p.α) * (x t).MsF) t ∧
  HasDerivAt (fun s => (x s).SeF)
    (p.c₂ * Real.rpow (x t).LH p.α * (x t).MsF +
      (p.c₃ * Real.rpow (x t).LH p.β - p.c₄ * (x t).LH) * (x t).SeF) t ∧
  HasDerivAt (fun s => (x s).PrF)
    (p.c₄ * (x t).LH * (x t).SeF -
      p.c₅ * Real.rpow (x t).LH p.γ * (x t).PrF) t ∧
  HasDerivAt (fun s => (x s).Sc₁)
    (p.c₅ * Real.rpow (x t).LH p.γ * (x t).PrF - p.d₁ * (x t).Sc₁) t ∧
  HasDerivAt (fun s => (x s).Sc₂)
    (p.d₁ * (x t).Sc₁ - p.d₂ * (x t).Sc₂) t ∧
  HasDerivAt (fun s => (x s).Lut₁)
    (p.d₂ * (x t).Sc₂ - p.k₁ * (x t).Lut₁) t ∧
  HasDerivAt (fun s => (x s).Lut₂)
    (p.k₁ * (x t).Lut₁ - p.k₂ * (x t).Lut₂) t ∧
  HasDerivAt (fun s => (x s).Lut₃)
    (p.k₂ * (x t).Lut₂ - p.k₃ * (x t).Lut₃) t ∧
  HasDerivAt (fun s => (x s).Lut₄)
    (p.k₃ * (x t).Lut₃ - p.k₄ * (x t).Lut₄) t

end Domains.Biology.Physiology.MenstrualCycleOvarianHormoneDelays
