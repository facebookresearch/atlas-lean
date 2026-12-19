/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import WantedExt.Economics.OneSidedUnsustainabilityWanted

@[expose] public section

namespace MathlibExt.Economics.GreenNNPPresentValue

open Set Filter MeasureTheory
open scoped Topology
open MathlibExt.Economics.OneSidedUnsustainability

/-- **Green NNP equals the interest-weighted present value of consumption.**
    Work in the economy of one-sided unsustainability tests, with real consumption
    prices `P`, optimal consumption `x.consumption`, green net national product
    `Y = P·C + Q·I` (`greenNNP x P Q`) and constant real interest rate `R > 0`.
    On `[t, ∞)`, `Y` is differentiable with `Ydot = R * (Y - P·C)`, and
    `s ↦ P s ⬝ᵥ x.consumption s` is continuous. Then for every `S ≥ t`,
    `Y(t) - Y(S) * e^(-R*(S-t)) = R * ∫_t^S P(s)·C(s) * e^(-R*(s-t)) ds`;
    if moreover `Y(S) * e^(-R*(S-t)) → 0` as `S → ∞`, the improper integral of
    discounted consumption value exists and equals `Y(t)/R`, so
    `Y(t) = R * ∫_t^∞ P·C * e^(-R*(s-t)) ds` and
    `Y(t)/R = ∫_t^∞ Y(t) * e^(-R*(s-t)) ds = ∫_t^∞ P·C * e^(-R*(s-t)) ds`.

    Improper integrals are limits of interval integrals (`Tendsto` at `atTop`);
    time derivatives are within `[t, ∞)` (right derivatives at `t`).

    Source: J. C. V. Pezzey, "One-sided sustainability tests with amenities, and
    changes in technology, trade and population", Journal of Environmental
    Economics and Management 48(1):613–631 (2004), Section 2.3, Proposition 2
    (equations (15)–(16)), https://doi.org/10.1016/j.jeem.2003.10.002.

    The differential relation is the form used here of Asheim and Weitzman's
    Proposition 3; see G. B. Asheim and M. L. Weitzman, "Does NNP growth indicate
    welfare improvement?", Economics Letters 73:233–239 (2001). -/
public theorem_wanted greenNNP_eq_present_value_of_consumption
    {m n : ℕ}
    (x : EconomicPath m n)
    (P : ℝ → Fin m → ℝ) (Q : ℝ → Fin n → ℝ)
    (Ydot : ℝ → ℝ) (t R : ℝ)
    (h_interest : 0 < R)
    (h_green_derivative : ∀ s ∈ Ici t,
      HasDerivWithinAt (greenNNP x P Q) (Ydot s) (Ici t) s)
    (h_green_identity : ∀ s ∈ Ici t,
      Ydot s = R * (greenNNP x P Q s - P s ⬝ᵥ x.consumption s))
    (h_value_continuous : ContinuousOn
      (fun s => P s ⬝ᵥ x.consumption s) (Ici t)) :
    (∀ S ∈ Ici t, greenNNP x P Q t
        - greenNNP x P Q S * Real.exp (-R * (S - t))
        = R * ∫ s in t..S,
          (P s ⬝ᵥ x.consumption s) * Real.exp (-R * (s - t)))
    ∧ (Tendsto (fun S => greenNNP x P Q S * Real.exp (-R * (S - t)))
          atTop (𝓝 0) →
        Tendsto (fun S => ∫ s in t..S,
            (P s ⬝ᵥ x.consumption s) * Real.exp (-R * (s - t)))
          atTop (𝓝 (greenNNP x P Q t / R))
        ∧ Tendsto (fun S => R * ∫ s in t..S,
            (P s ⬝ᵥ x.consumption s) * Real.exp (-R * (s - t)))
          atTop (𝓝 (greenNNP x P Q t))
        ∧ Tendsto (fun S => ∫ s in t..S,
            greenNNP x P Q t * Real.exp (-R * (s - t)))
          atTop (𝓝 (greenNNP x P Q t / R)))

end MathlibExt.Economics.GreenNNPPresentValue
