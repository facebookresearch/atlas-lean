/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Deriv.Basic

@[expose] public section

namespace WantedExt.Biology.TwoAndThreeElementWindkesselModelsWanted

/-- **Two- and three-element Windkessel models as predicates on arterial pressure traces.**
For arterial inflow `Q` continuous on `[0, ∞)`, total peripheral resistance `R > 0`, total arterial
compliance `C > 0`, and proximal aortic characteristic impedance `Z_c > 0`,
the models are a pair of predicates specifying admissible pressure traces.
The first predicate holds exactly when the two-element Frank pressure satisfies
`C * P'(t) + P(t) / R = Q(t)` for every `t ≥ 0`.
The second predicate holds exactly when the three-element Westerhof arterial
pressure `P` and chamber pressure `P_c` satisfy
`C * P_c'(t) + P_c(t) / R = Q(t)` and `P(t) = Z_c * Q(t) + P_c(t)`
for every `t ≥ 0`. Pressures are measured relative to venous pressure.
Traces are represented by real functions restricted to nonnegative time.
Derivatives are taken within `[0, ∞)`, so the condition at zero is a right
derivative; in Lean the pressure derivative is `(Q(t) - P(t) / R) / C`,
and likewise for the chamber pressure.

Source: N. Westerhof, J.-W. Lankhaar and B. E. Westerhof,
"The arterial Windkessel", Medical & Biological Engineering & Computing
47(2) (2009), 131–141, Sections 1–2,
https://doi.org/10.1007/s11517-008-0359-2.

Source: J. Keener and J. Sneyd, Mathematical Physiology II: Systems Physiology,
2nd ed., Springer (2009), Chapter 11,
https://doi.org/10.1007/978-0-387-79388-7. -/
public def_wanted twoAndThreeElementWindkesselModels
    (Q : ℝ → ℝ) (R C Z_c : ℝ) (hQ : ContinuousOn Q (Set.Ici 0))
    (hR : 0 < R) (hC : 0 < C) (hZ_c : 0 < Z_c) :
    { models : ((ℝ → ℝ) → Prop) × ((ℝ → ℝ) → (ℝ → ℝ) → Prop) //
      (∀ P : ℝ → ℝ, models.1 P ↔
        ∀ t : ℝ, 0 ≤ t →
          HasDerivWithinAt P ((Q t - P t / R) / C) (Set.Ici 0) t) ∧
      (∀ P P_c : ℝ → ℝ, models.2 P P_c ↔
        ∀ t : ℝ, 0 ≤ t →
          HasDerivWithinAt P_c ((Q t - P_c t / R) / C) (Set.Ici 0) t ∧
          P t = Z_c * Q t + P_c t) }

end WantedExt.Biology.TwoAndThreeElementWindkesselModelsWanted
