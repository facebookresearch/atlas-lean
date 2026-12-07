/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Order.Interval.Set.Basic

/-!
# Therapeutic-window feasibility under periodic bolus dosing

In a linear one-compartment periodic bolus regimen, a maintenance dose keeping the
steady-state concentrations inside a prescribed therapeutic window throughout the dosing
interval exists if and only if the interval does not exceed the maximum
`τmax = k⁻¹ ln (Cmax / Cmin)`, with the exact feasible dose interval below.

## References

* M. Rowland and T. N. Tozer, *Clinical Pharmacokinetics and Pharmacodynamics: Concepts
  and Applications*, 4th ed., Lippincott Williams & Wilkins (2011), Chapter 11,
  <https://www.worldcat.org/oclc/641536410>.
* M. Gibaldi and D. Perrier, *Pharmacokinetics*, 2nd ed., Marcel Dekker (1982),
  Chapter 3, <https://www.worldcat.org/oclc/8430431>.
-/

@[expose] public section

open Real Set

namespace WantedExt.Biology.TherapeuticWindowBolus

/-- **Periodic steady-state concentration profile.** In a linear one-compartment periodic
bolus schedule with volume `V`, elimination rate `k`, dosing interval `τ` and maintenance
bolus dose `D`, the steady-state concentration over a dosing cycle `u ∈ [0, τ)` is
`Css(u) = (D / V) / (1 - e^{-kτ}) e^{-ku}`, from the steady-state post-dose limit
(`MathlibExt.Biology.Biophysics.CompartmentKinetics.DoseSteadyState.post_dose_tendsto`)
and steady-state trough (`...trough_tendsto`).

Sources: M. Rowland and T. N. Tozer, *Clinical Pharmacokinetics and Pharmacodynamics*,
4th ed. (2011), Chapter 11, <https://www.worldcat.org/oclc/641536410>; M. Gibaldi and
D. Perrier, *Pharmacokinetics*, 2nd ed. (1982), Chapter 3,
<https://www.worldcat.org/oclc/8430431>. -/
noncomputable def steadyStateConc (V k τ D u : ℝ) : ℝ :=
  (D / V) / (1 - exp (-k * τ)) * exp (-k * u)

/-- **Maximum dosing interval.** `τmax = (1 / k) ln (Cmax / Cmin)`, the largest interval
admitting a maintenance dose that keeps the steady-state profile inside the prescribed
window `[Cmin, Cmax]`.

Sources: M. Rowland and T. N. Tozer, *Clinical Pharmacokinetics and Pharmacodynamics*,
4th ed. (2011), Chapter 11, <https://www.worldcat.org/oclc/641536410>; M. Gibaldi and
D. Perrier, *Pharmacokinetics*, 2nd ed. (1982), Chapter 3,
<https://www.worldcat.org/oclc/8430431>. -/
noncomputable def maxDosingInterval (k Cmin Cmax : ℝ) : ℝ :=
  (1 / k) * log (Cmax / Cmin)

/-- **Therapeutic-window feasibility under periodic bolus dosing.** In a linear
one-compartment periodic bolus schedule with `V > 0`, `k > 0`, `τ > 0` and prescribed
window `0 < Cmin < Cmax`: (1) a positive maintenance dose keeping
`Cmin ≤ Css(u) ≤ Cmax` for all `u ∈ [0, τ)` exists iff `τ ≤ τmax`; (2) whenever
`τ ≤ τmax`, the feasible doses are exactly
`V * Cmin * (e^{kτ} - 1) ≤ D ≤ V * Cmax * (1 - e^{-kτ})`, a nonempty interval;
at `τ = τmax` both ends equal the unique dose `V * (Cmax - Cmin)`.

Sources: M. Rowland and T. N. Tozer, *Clinical Pharmacokinetics and Pharmacodynamics*,
4th ed. (2011), Chapter 11, <https://www.worldcat.org/oclc/641536410>; M. Gibaldi and
D. Perrier, *Pharmacokinetics*, 2nd ed. (1982), Chapter 3,
<https://www.worldcat.org/oclc/8430431>. -/
theorem_wanted therapeuticWindow_bolus_feasibility {V k τ Cmin Cmax : ℝ}
    (hV : 0 < V) (hk : 0 < k) (hτ : 0 < τ)
    (hCmin : 0 < Cmin) (hlt : Cmin < Cmax) :
    ((∃ D : ℝ, 0 < D ∧ ∀ u ∈ Ico 0 τ,
      Cmin ≤ steadyStateConc V k τ D u ∧ steadyStateConc V k τ D u ≤ Cmax)
      ↔ τ ≤ maxDosingInterval k Cmin Cmax)
    ∧ (τ ≤ maxDosingInterval k Cmin Cmax →
      (∀ D : ℝ, 0 < D →
        ((∀ u ∈ Ico 0 τ,
          Cmin ≤ steadyStateConc V k τ D u ∧ steadyStateConc V k τ D u ≤ Cmax)
          ↔ V * Cmin * (exp (k * τ) - 1) ≤ D ∧
            D ≤ V * Cmax * (1 - exp (-k * τ))))
      ∧ V * Cmin * (exp (k * τ) - 1) ≤ V * Cmax * (1 - exp (-k * τ)))
    ∧ (τ = maxDosingInterval k Cmin Cmax →
      V * Cmin * (exp (k * τ) - 1) = V * (Cmax - Cmin) ∧
        V * Cmax * (1 - exp (-k * τ)) = V * (Cmax - Cmin))

end WantedExt.Biology.TherapeuticWindowBolus
