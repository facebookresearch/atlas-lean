/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs

/-!
# Capillary blood oxygen equation of an alveolated acinus
-/

@[expose] public section

namespace WantedExt.Biology.CapillaryBloodOxygenWanted

/-- The rate of oxygen uptake by whole blood at blood oxygen partial pressure `P`,
`θ(P) = KcPrime σ (1 - S(P)) κ Hb`, for an oxyhemoglobin saturation function `S`, the forward
reaction velocity `KcPrime` of oxygen with deoxyhemoglobin, the solubility `σ` of oxygen in blood,
the oxygen-carrying capacity `κ` of hemoglobin and the hemoglobin concentration `Hb` in whole blood.
Swan and Tawhai (2011), Equation 5, use this empirical expression of Staub and coauthors. Here every
parameter is a real number and `S` is any real function.

Source: A. J. Swan and M. H. Tawhai, "Evidence for minimal oxygen heterogeneity in the healthy human
pulmonary acinus", Journal of Applied Physiology 110(2) (2011), 528–537,
https://doi.org/10.1152/japplphysiol.00888.2010, The Computational Model, "Gas Exchange",
Equation 5. -/
noncomputable def wholeBloodUptake (σ Hb KcPrime κ : ℝ) (S : ℝ → ℝ) (P : ℝ) : ℝ :=
  KcPrime * σ * (1 - S P) * κ * Hb

/-- The transfer factor at blood oxygen partial pressure `P`,
`Tt(P) = (τh / (ρ φ SA) + 1 / (Vb θ(P)))⁻¹`, where `θ = wholeBloodUptake σ Hb KcPrime κ S` is the
rate of oxygen uptake by whole blood: it combines the air–blood barrier term `τh / (ρ φ SA)`, with
harmonic mean barrier thickness `τh`, Krogh's permeation coefficient `ρ`, surface correction factor
`φ` and gas exchange surface area `SA`, and the erythrocyte term `1 / (Vb θ(P))`, with capillary
blood volume `Vb`. Swan and Tawhai (2011), Equation 4, follow Weibel and coauthors. Here every
parameter is a real number, and a quotient with zero denominator, and the inverse of `0`, are read
as `0`.

Source: A. J. Swan and M. H. Tawhai, "Evidence for minimal oxygen heterogeneity in the healthy human
pulmonary acinus", Journal of Applied Physiology 110(2) (2011), 528–537,
https://doi.org/10.1152/japplphysiol.00888.2010, The Computational Model, "Gas Exchange",
Equation 4. -/
noncomputable def capillaryTransferFactor (Vb σ Hb τh ρ φ SA KcPrime κ : ℝ)
    (S : ℝ → ℝ) (P : ℝ) : ℝ :=
  (τh / (ρ * φ * SA) + 1 / (Vb * wholeBloodUptake σ Hb KcPrime κ S P))⁻¹

/-- The capillary blood oxygen model of an alveolated acinus, specified as a predicate on
successive blood-pressure trajectories. All physical parameters, the mixed venous pressure
and the transit time are positive. Saturation is increasing (nondecreasing), continuously
differentiable and takes values in `[0, 1)`; the prescribed air pressure is continuous during
each transit.

Transit `n` uses local time `t ∈ [0, tT]`, corresponding to elapsed time `n * tT + t`, and
fresh blood begins every transit at `Pv`. `PA n` is the prescribed air-side pressure during
that transit. Derivatives are taken within the closed transit interval: right derivatives at
entry, left derivatives at exit and ordinary derivatives in its interior. The pressure ODE
uses `capillaryTransferFactor` and `deriv S`; equivalently, the total dissolved-plus-bound
oxygen `Vb * (σ * P + 4 * Hb * S P)` gains oxygen at the exchange-flux rate. Both forms are
included in the predicate. This specifies the model law without asserting existence or
uniqueness of blood trajectories.

Source: A. J. Swan and M. H. Tawhai, "Evidence for minimal oxygen heterogeneity in the healthy
human pulmonary acinus", Journal of Applied Physiology 110(2) (2011), 528–537,
https://doi.org/10.1152/japplphysiol.00888.2010, Methods, "Gas exchange", Equations 2–5 and
the replacement paragraph after Equation 2; Appendix A, Equations 11–15. -/
public def_wanted capillary_blood_oxygen_model
    (Vb σ Hb τh ρ φ SA KcPrime κ Pv tT : ℝ)
    (S : ℝ → ℝ) (PA : ℕ → ℝ → ℝ)
    (hVb : 0 < Vb) (hσ : 0 < σ) (hHb : 0 < Hb) (hτh : 0 < τh)
    (hρ : 0 < ρ) (hφ : 0 < φ) (hSA : 0 < SA) (hKcPrime : 0 < KcPrime)
    (hκ : 0 < κ) (hPv : 0 < Pv) (htT : 0 < tT)
    (hS_increasing : Monotone S) (hS_smooth : ContDiff ℝ 1 S)
    (hS_range : ∀ P : ℝ, 0 ≤ S P ∧ S P < 1)
    (hPA : ∀ n : ℕ, ContinuousOn (PA n) (Set.Icc 0 tT)) :
    { law : (ℕ → ℝ → ℝ) → Prop // ∀ Pb : ℕ → ℝ → ℝ,
      law Pb ↔ ∀ n : ℕ,
        Pb n 0 = Pv ∧
        ∀ t ∈ Set.Icc (0 : ℝ) tT,
          HasDerivWithinAt (Pb n)
            (capillaryTransferFactor Vb σ Hb τh ρ φ SA KcPrime κ S (Pb n t) / (Vb * σ) *
              (1 + (4 * Hb / σ) * deriv S (Pb n t))⁻¹ * (PA n t - Pb n t))
            (Set.Icc 0 tT) t ∧
          HasDerivWithinAt (fun s => Vb * (σ * Pb n s + 4 * Hb * S (Pb n s)))
            (capillaryTransferFactor Vb σ Hb τh ρ φ SA KcPrime κ S (Pb n t) *
              (PA n t - Pb n t))
            (Set.Icc 0 tT) t }

end WantedExt.Biology.CapillaryBloodOxygenWanted
