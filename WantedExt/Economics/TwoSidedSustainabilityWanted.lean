/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import WantedExt.Economics.OneSidedUnsustainabilityWanted
public import Mathlib.Analysis.Calculus.Deriv.Basic

@[expose] public section

namespace MathlibExt.Economics.TwoSidedSustainability

open Set
open MathlibExt.Economics.OneSidedUnsustainability

def sustainableConsumptionFloors {n : ℕ}
    (S : (Fin n → ℝ) → Set ((Fin 1 → ℝ) × (Fin n → ℝ)))
    (U : (Fin 1 → ℝ) → ℝ) (ρ a : ℝ) (k : Fin n → ℝ) : Set ℝ :=
  {c | ∃ x : EconomicPath 1 n, Feasible S U ρ a k x ∧
    ∀ s ∈ Ici a, c ≤ x.consumption s 0}

/-- **Nonnegative real net investment or nonnegative green NNP growth is equivalent to
    consumption sustainability in a small open economy with one consumption good.**
    Take the economy of one-sided unsustainability tests with a single consumption
    good `C`, used as numeraire (`P = 1`), so green NNP is `Y = C* + Q·I*`. The
    economy is small and open: investment prices `Q` are exogenous world prices and
    the interest rate `R` is constant. `Cm` is maximum sustainable consumption at `t`,
    the greatest consumption floor kept at every `s ≥ t` along some feasible
    continuation from the path's stock at `t` (defined like `Um` with consumption in
    place of utility). Suppose `Cm = Y(t)`; this hypothesis is the source's
    (it derives it from the present-value equivalence of green NNP and the exogeneity
    of prices), and its derivation is not proved here. Then real net investment
    `Q(t)·I*(t) ≥ 0` holds if and only if `C*(t) ≤ Cm`, and the same holds with
    strict inequalities; and if moreover `Ẏ = R·Q·I*` at `t` with `R > 0`, then
    `Ẏ(t) ≥ 0` holds if and only if `C*(t) ≤ Cm`. Time satisfies `t ≥ 0` and the
    derivative of green NNP at `t` is taken within `[0, ∞)`.

    Source: J. C. V. Pezzey, "One-sided sustainability tests with amenities, and
    changes in technology, trade and population", Journal of Environmental
    Economics and Management 48(1):613–631 (2004), Section 2.3, the paragraph after
    Proposition 2 on small open economies with one consumption good,
    https://doi.org/10.1016/j.jeem.2003.10.002. -/
public theorem_wanted consumption_le_maximum_sustainable_iff_nonnegative_tests
    {n : ℕ}
    (S : (Fin n → ℝ) → Set ((Fin 1 → ℝ) × (Fin n → ℝ)))
    (U : (Fin 1 → ℝ) → ℝ) (ρ : ℝ)
    (x : EconomicPath 1 n) (Q : ℝ → Fin n → ℝ)
    (P : ℝ → Fin 1 → ℝ) (Ydot : ℝ → ℝ)
    (R t Cm : ℝ)
    (h_time : 0 ≤ t)
    (h_numeraire : P = fun _ _ => 1)
    (h_maximum : IsGreatest (sustainableConsumptionFloors S U ρ t (x.stocks t)) Cm)
    (h_green_value : Cm = greenNNP x P Q t)
    (h_green_derivative : HasDerivWithinAt (greenNNP x P Q) (Ydot t) (Ici 0) t) :
    (0 ≤ netInvestment x Q t ↔ x.consumption t 0 ≤ Cm) ∧
      (0 < netInvestment x Q t ↔ x.consumption t 0 < Cm) ∧
      ((Ydot t = R * netInvestment x Q t ∧ 0 < R) →
        (0 ≤ Ydot t ↔ x.consumption t 0 ≤ Cm))

end MathlibExt.Economics.TwoSidedSustainability
