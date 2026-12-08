/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Order.Bounds.Basic
public import Mathlib.Order.Interval.Set.Basic
public import MathlibExt.Analysis.Calculus.SmoothEnvelope

namespace MathlibExt.Envelope

/-- **Envelope inequalities at an optimal choice.** Let `V t = valueFunction F U t` be the
value function over the choice set `U`, and let `t ∈ [0, 1]` with `xstar ∈ U` attaining the
supremum (`F (xstar, t) = V t`). Finiteness of `V` on `[0, 1]` is stated as `U` nonempty
(`hU`) together with each fibre bounded above (`hbdd`). If the partial derivative `ft` of
`s ↦ F (xstar, s)` at `t` exists within `[0, 1]` (one-sided at an endpoint), then the
one-sided derivatives of `V` within `[0, 1]` satisfy `V'(t-) ≤ ft` when `0 < t` and
`ft ≤ V'(t+)` when `t < 1`, and at an interior point differentiability of `V` within
`[0, 1]` forces the derivative to equal `ft`.

Source: P. Milgrom and I. Segal, "Envelope Theorems for Arbitrary Choice Sets", Econometrica
70(2) (2002), 583–601, https://doi.org/10.1111/1468-0262.00296, Section 2, Theorem 1
(p. 585). -/
theorem_wanted envelope_inequalities_at_optimal_choice
    {X : Type*} (F : X × ℝ → ℝ) (U : Set X)
    (hU : U.Nonempty)
    (hbdd : ∀ t ∈ Set.Icc (0 : ℝ) 1, BddAbove ((fun x => F (x, t)) '' U))
    (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (xstar : X) (hxU : xstar ∈ U)
    (hopt : F (xstar, t) = valueFunction F U t)
    (ft : ℝ)
    (hft : HasDerivWithinAt (fun s => F (xstar, s)) ft (Set.Icc 0 1) t) :
    (∀ Vl : ℝ, 0 < t →
      HasDerivWithinAt (valueFunction F U) Vl (Set.Icc 0 t) t → Vl ≤ ft) ∧
    (∀ Vr : ℝ, t < 1 →
      HasDerivWithinAt (valueFunction F U) Vr (Set.Icc t 1) t → ft ≤ Vr) ∧
    (∀ v' : ℝ, 0 < t → t < 1 →
      HasDerivWithinAt (valueFunction F U) v' (Set.Icc 0 1) t → v' = ft)

end MathlibExt.Envelope
