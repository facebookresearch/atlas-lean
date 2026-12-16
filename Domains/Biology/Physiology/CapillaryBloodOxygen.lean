/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs

/-!
# Capillary blood oxygen equation of an alveolated acinus

This file defines the rate of oxygen uptake by whole blood, the capillary transfer factor and the
law that the oxygen partial pressure of capillary blood obeys during successive red-cell transits
in a model of oxygen uptake in the pulmonary acinus.

## Main definitions

* `WantedExt.Biology.CapillaryBloodOxygenWanted.wholeBloodUptake` and
  `WantedExt.Biology.CapillaryBloodOxygenWanted.capillaryTransferFactor`: the rate of oxygen uptake
  by whole blood and the transfer factor.
* `WantedExt.Biology.CapillaryBloodOxygenWanted.IsCapillaryBloodOxygenTrajectory`: the law, for any
  parameters, saturation function and air-side pressures.
* `WantedExt.Biology.CapillaryBloodOxygenWanted.capillary_blood_oxygen_model`: the law, with its
  defining condition.

## Implementation notes

The declarations keep the namespace `WantedExt.Biology.CapillaryBloodOxygenWanted`, so their full
names match the wanted statement's page. `capillary_blood_oxygen_model` keeps the fifteen
hypotheses of its statement, the restrictions of its page on the parameters, the saturation and the
air-side pressures. Its value is `IsCapillaryBloodOxygenTrajectory`, which needs none of them.

## References

* [A. J. Swan and M. H. Tawhai, *Evidence for minimal oxygen heterogeneity in the healthy human
  pulmonary acinus*][swan2011evidence]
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

/-- **Capillary blood oxygen trajectories.** Let $V_b$, $\sigma$, $Hb$, $\tau_h$, $\rho$, $\phi$,
$S_A$, $K_c'$, $\kappa$, $P_v$ and $t_T$ be real numbers, let $S$ be a real function, and let
$P_{A,n}(t)$, for $n \in \mathbb{N}$ and real $t$, be the air-side oxygen partial pressures, one
function for each transit $n$. A family $P_{b,n}(t)$ of blood oxygen partial pressures is a
trajectory of the capillary blood oxygen law when, for every transit $n$, $P_{b,n}(0) = P_v$ and,
at every $t \in [0, t_T]$, with $P = P_{b,n}(t)$ and derivatives in $t$ taken within $[0, t_T]$:

- $P_{b,n}$ has derivative
  $\frac{T_t(P)}{V_b \sigma}\bigl(1 + \frac{4 Hb}{\sigma} S'(P)\bigr)^{-1}(P_{A,n}(t) - P)$ at $t$;
- the oxygen content $V_b\bigl(\sigma P_{b,n}(s) + 4 Hb\, S(P_{b,n}(s))\bigr)$, as a function of
  $s$, has derivative $T_t(P)\,(P_{A,n}(t) - P)$ at $t$.

Here $T_t(P) = \bigl(\tau_h / (\rho \phi S_A) + 1 / (V_b \theta(P))\bigr)^{-1}$ is the transfer
factor, with $\theta(P) = K_c' \sigma (1 - S(P)) \kappa Hb$ the rate of oxygen uptake by whole
blood. A quotient with zero denominator and the inverse of $0$ are read as $0$, and the derivative
$S'(P)$ is taken to be $0$ where $S$ is not differentiable. No condition is imposed on the
parameters, on $S$ or on the air-side pressures. When $t_T \le 0$ the derivative conditions
impose nothing (for $t_T = 0$, every number counts as a derivative within the one-point set
$\{0\}$), so the law then asks only $P_{b,n}(0) = P_v$.

Source: introduced here, for the capillary blood oxygen law of [A. J. Swan and M. H. Tawhai,
*Evidence for minimal oxygen heterogeneity in the healthy human pulmonary acinus* (The
Computational Model, "Gas Exchange", Equations 2–5 and the paragraph after Equation 2; Appendix A,
Equations 11–15)][swan2011evidence], which is stated there for the positive parameter values of its
Table 1, a saturation from the Kelman equations and air-side pressures from its coupled air-side
advection–diffusion equation (Equation 1). -/
def IsCapillaryBloodOxygenTrajectory (Vb σ Hb τh ρ φ SA KcPrime κ Pv tT : ℝ)
    (S : ℝ → ℝ) (PA : ℕ → ℝ → ℝ) (Pb : ℕ → ℝ → ℝ) : Prop :=
  ∀ n : ℕ,
    Pb n 0 = Pv ∧
    ∀ t ∈ Set.Icc (0 : ℝ) tT,
      HasDerivWithinAt (Pb n)
        (capillaryTransferFactor Vb σ Hb τh ρ φ SA KcPrime κ S (Pb n t) / (Vb * σ) *
          (1 + (4 * Hb / σ) * deriv S (Pb n t))⁻¹ * (PA n t - Pb n t))
        (Set.Icc 0 tT) t ∧
      HasDerivWithinAt (fun s => Vb * (σ * Pb n s + 4 * Hb * S (Pb n s)))
        (capillaryTransferFactor Vb σ Hb τh ρ φ SA KcPrime κ S (Pb n t) *
          (PA n t - Pb n t))
        (Set.Icc 0 tT) t

-- The value is `IsCapillaryBloodOxygenTrajectory`, which needs none of the hypotheses; the name is
-- the wanted statement's.
set_option linter.unusedVariables false in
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
@[nolint unusedArguments defsWithUnderscore]
public def capillary_blood_oxygen_model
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
            (Set.Icc 0 tT) t } :=
  ⟨IsCapillaryBloodOxygenTrajectory Vb σ Hb τh ρ φ SA KcPrime κ Pv tT S PA, fun _ => Iff.rfl⟩

end WantedExt.Biology.CapillaryBloodOxygenWanted
