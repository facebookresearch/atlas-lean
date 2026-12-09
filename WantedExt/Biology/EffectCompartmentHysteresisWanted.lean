/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Counterclockwise hysteresis of the effect-compartment model

Coupling a unimodal plasma drug concentration profile to a first-order effect
compartment and a strictly increasing response function produces a strictly
counterclockwise hysteresis loop in the concentration–effect plane. The effect
peak lags the plasma peak, and at every plasma level the falling-phase effect
exceeds the rising-phase effect.

Sources: L. B. Sheiner, D. R. Stanski, S. Vozeh, R. D. Miller, and J. Ham,
"Simultaneous modeling of pharmacokinetics and pharmacodynamics: application to
d-tubocurarine", Clinical Pharmacology and Therapeutics 25(3) (1979), 358–371;
J. Gabrielsson and D. Weiner, Pharmacokinetic and Pharmacodynamic Data Analysis:
Concepts and Applications, 5th ed., Swedish Pharmaceutical Press (2016),
Chapter 3 (effect-compartment equilibration and counterclockwise hysteresis).
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Biophysics.Pharmacodynamics.EffectCompartment
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Order.Monotone.Basic

@[expose] public section

namespace WantedExt.Biology.EffectCompartmentHysteresisWanted

open Filter
open scoped Topology
open MathlibExt.Biology.Biophysics.Pharmacodynamics.EffectCompartment

/-- **Counterclockwise hysteresis of the effect-compartment model.** Let `Cp` be a
continuously differentiable unimodal plasma concentration profile with `Cp 0 = 0`,
strictly rising on `[0, tmax]` to a positive peak `Cp tmax` and strictly falling on
`[tmax, ∞)` back to `0`. For any equilibration rate `ke0 > 0`, the effect-compartment
concentration `effectConc ke0 0 Cp` starting from `0` attains its unique maximum at a
delayed time `te > tmax` where it crosses `Cp` from below, and for every level
`c ∈ (0, Cp tmax)` the effect at the falling-phase time exceeds the effect at the
rising-phase time, hence so does any strictly increasing response `E`:
`E (Ce t₁) < E (Ce t₂)` (for instance the Hill response with positive increment).

Sources: Sheiner, Stanski, Vozeh, Miller, and Ham (1979) for the
effect-compartment model; Gabrielsson and Weiner (2016), Chapter 3, for
counterclockwise hysteresis. -/
theorem_wanted counterclockwise_hysteresis (Cp : ℝ → ℝ) (tmax : ℝ)
    (htmax : 0 < tmax)
    (hCp0 : Cp 0 = 0)
    (hCmax : 0 < Cp tmax)
    (hCp_nonneg : ∀ t, 0 ≤ t → 0 ≤ Cp t)
    (hCp_smooth : ContDiffOn ℝ 1 Cp (Set.Ici 0))
    (hCp_up : StrictMonoOn Cp (Set.Icc 0 tmax))
    (hCp_down : StrictAntiOn Cp (Set.Ici tmax))
    (hCp_lim : Tendsto Cp atTop (𝓝 0))
    (ke0 : ℝ) (hke0 : 0 < ke0)
    (E : ℝ → ℝ) (hE : StrictMonoOn E (Set.Ici 0)) :
    (∃ te, tmax < te ∧
      (∀ t, 0 ≤ t → effectConc ke0 0 Cp t ≤ effectConc ke0 0 Cp te) ∧
      (∀ t, 0 ≤ t → effectConc ke0 0 Cp t = effectConc ke0 0 Cp te → t = te) ∧
      effectConc ke0 0 Cp te = Cp te ∧
      effectConc ke0 0 Cp te < Cp tmax ∧
      (∀ t, 0 < t → t < te → effectConc ke0 0 Cp t < Cp t) ∧
      (∀ t, te < t → Cp t < effectConc ke0 0 Cp t)) ∧
    ∀ c, 0 < c → c < Cp tmax →
      (∃! t1, t1 ∈ Set.Ioo 0 tmax ∧ Cp t1 = c) ∧
      (∃! t2, t2 ∈ Set.Ioi tmax ∧ Cp t2 = c) ∧
      ∀ t1 t2, t1 ∈ Set.Ioo 0 tmax → t2 ∈ Set.Ioi tmax →
        Cp t1 = c → Cp t2 = c →
        effectConc ke0 0 Cp t1 < effectConc ke0 0 Cp t2 ∧
        E (effectConc ke0 0 Cp t1) < E (effectConc ke0 0 Cp t2)

end WantedExt.Biology.EffectCompartmentHysteresisWanted
