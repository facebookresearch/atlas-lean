/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.DL.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Order.Interval.Set.Basic

/-!
# Evolution flows of differential dynamic logic

The continuous part of the dL transition semantics: a flow of an ODE system over a duration
`r ≥ 0` that stays in the evolution domain. The equations are tested within `[0, r]`, so only
the restriction of a flow to that interval matters.

Sources: A. Platzer, Differential Dynamic Logic for Hybrid Systems, Journal of Automated
Reasoning 41(2) (2008) 143–189 (https://symbolaris.com/pub/freedL.pdf), Definition 5.
-/

@[expose] public section

namespace Cslib.DL

universe u

/-- **Evolution flow.** A flow of the ODE system `sys` from `s` to `t` over duration `r`
with evolution domain `Q`: `r ≥ 0`; `φ 0 = s` and `φ r = t`; every `φ tm` with
`tm ∈ [0, r]` lies in `Q`; each variable outside `sys` keeps its initial value along `φ` on
`[0, r]`; and for every equation `x' = e` in `sys` and every `t₀ ∈ [0, r]`, `φ · x` has
derivative `e.eval (φ t₀)` at `t₀` within `[0, r]` (one-sided at `0` and `r`). Only the
restriction of the total path `φ` to `[0, r]` matters. For `r = 0` the derivative condition is
vacuous, so a flow of duration zero exists exactly when `s = t` and `s ∈ Q`. A variable named
twice in `sys` must satisfy both equations (cf. the raw `Cslib.DL.Program.ode` syntax). -/
def IsEvolutionFlow {V : Type u} (sys : List (V × Term V))
    (Q : Set (State V)) (s t : State V) (r : ℝ) (φ : ℝ → State V) : Prop :=
  0 ≤ r ∧
  φ 0 = s ∧
  φ r = t ∧
  (∀ tm ∈ Set.Icc 0 r, φ tm ∈ Q) ∧
  (∀ y, y ∉ sys.unzip.1 → ∀ tm ∈ Set.Icc 0 r, φ tm y = s y) ∧
  ∀ x e, (x, e) ∈ sys → ∀ t₀ ∈ Set.Icc 0 r,
    HasDerivWithinAt (fun tm => φ tm x) (e.eval (φ t₀)) (Set.Icc 0 r) t₀

end Cslib.DL
