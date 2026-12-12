/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# No marker bounce without immune killing under decaying radiation

A tumour of size `x(t) > 0` follows the radiation-only model
`dx/dt = (p₁ - s₁ e^{-lam t}) x` with `x(0) = x₀ > 0`, `p₁ > 0`, `s₁ > 0` and
`lam > 0`, and the serum marker concentration `z(t)` (PSA) follows
`dz/dt = (p + s e^{-lam t}) x - u z` with `z(0) = z₀`, `p, s ≥ 0`,
`p + s > 0` and `u > 0`. Call a bounce a strict local minimum of `z` at some
time `b > 0` followed by a strict local maximum at a later time `a > b`.
Then `z` has no bounce: there is a time `τ* ∈ [0, ∞]` such that every strict
local maximum of `z` in `(0, ∞)` lies in `(0, τ*]` and every strict local
minimum lies in `[τ*, ∞)`. The possible shapes of `z` on `[0, ∞)` are
therefore monotone, fall-then-rise, rise-then-fall, or rise-fall-rise about
ordered turning times, but never fall-rise-fall.

Source: Y. Yamamoto et al., "Tumour and immune cell dynamics explain the PSA
bounce after prostate cancer brachytherapy", British Journal of Cancer (2016),
https://doi.org/10.1038/bjc.2016.171, Materials and methods, "Mathematical
modelling", Equations (1a) and (3), Results, "Model fitting and parameter
comparisons", and Discussion. The source gives an intuitive no-bounce
argument; it does not state the precise separation or shape classification.
-/
module

public import Batteries.Util.ProofWanted
public import WantedExt.Biology.TumourBurdenRadiationWanted
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Order.Monotone.Basic
public import Mathlib.Order.WithBot
public import MathlibExt.Topology.Order.LocalExtr

@[expose] public section

namespace WantedExt.Biology.MarkerNoBounceRadiationWanted

open Set Filter Topology
open scoped Topology

/-- Marker input `h(t) = (p + s e^{-lam t}) x(t)`: production by the tumour at
rate `p x` plus release by radiation-killed cells at rate `s e^{-lam t} x`. -/
noncomputable def markerInput (p s lam : ℝ) (x : ℝ → ℝ) (t : ℝ) : ℝ :=
  (p + s * Real.exp (-lam * t)) * x t

/-- **No marker bounce without immune killing under decaying radiation.** Let
`p₁ > 0`, `s₁ > 0`, `lam > 0` and `x₀ > 0`, and let `x` satisfy `x(0) = x₀`
and `dx/dt = (p₁ - s₁ e^{-lam t}) x` on `[0, ∞)`. Let `p, s ≥ 0` with
`p + s > 0` and `u > 0`, and let `z` satisfy `z(0) = z₀` and
`dz/dt = (p + s e^{-lam t}) x - u z` on `[0, ∞)`. Then there is `τ* ∈ [0, ∞]`
such that every strict local maximum of `z` in `(0, ∞)` lies in `(0, τ*]` and
every strict local minimum lies in `[τ*, ∞)`; in particular no strict local
minimum at `b > 0` is followed by a strict local maximum at `a > b` (no
bounce). Moreover `z` on `[0, ∞)` is monotone, or falls then rises about a
turning time `c ≥ 0`, or rises then falls about a turning time `c ≥ 0`, or
rises, falls and rises again about ordered turning times `0 ≤ c₁ ≤ c₂`;
in particular it never falls, rises and falls again.

Source: Y. Yamamoto et al., British Journal of Cancer (2016),
https://doi.org/10.1038/bjc.2016.171, Equations (1a) and (3) with the immune
term removed, and Discussion (intuitive no-bounce argument). The source does
not state the precise separation or shape classification. -/
public theorem_wanted marker_no_bounce_radiation_only
    (p1 s1 lam x0 : ℝ) (hp1 : 0 < p1) (hs1 : 0 < s1) (hlam : 0 < lam)
    (hx0 : 0 < x0) (p s u z0 : ℝ) (hp : 0 ≤ p) (hs : 0 ≤ s)
    (hps : 0 < p + s) (hu : 0 < u)
    (x z : ℝ → ℝ) (hx0_eq : x 0 = x0)
    (hxODE : ∀ t ∈ Ici (0 : ℝ),
      HasDerivWithinAt x
        (_root_.WantedExt.Biology.TumourBurdenRadiationWanted.rate p1 s1 lam t *
          x t) (Ici 0) t)
    (hz0_eq : z 0 = z0)
    (hzODE : ∀ t ∈ Ici (0 : ℝ),
      HasDerivWithinAt z (markerInput p s lam x t - u * z t) (Ici 0) t) :
    (∃ τstar : WithTop ℝ, (0 : WithTop ℝ) ≤ τstar ∧
      (∀ a : ℝ, 0 < a → _root_.IsStrictLocalMax z a → (a : WithTop ℝ) ≤ τstar) ∧
      (∀ b : ℝ, 0 < b → _root_.IsStrictLocalMin z b → τstar ≤ (b : WithTop ℝ))) ∧
    (∀ b a : ℝ, 0 < b → b < a → _root_.IsStrictLocalMin z b →
      _root_.IsStrictLocalMax z a → False) ∧
    ((MonotoneOn z (Ici (0 : ℝ)) ∨ AntitoneOn z (Ici (0 : ℝ))) ∨
      (∃ c : ℝ, 0 ≤ c ∧ StrictAntiOn z (Icc 0 c) ∧ StrictMonoOn z (Ici c)) ∨
      (∃ c : ℝ, 0 ≤ c ∧ StrictMonoOn z (Icc 0 c) ∧ StrictAntiOn z (Ici c)) ∨
      (∃ c1 c2 : ℝ, 0 ≤ c1 ∧ c1 ≤ c2 ∧ StrictMonoOn z (Icc 0 c1) ∧
        StrictAntiOn z (Icc c1 c2) ∧ StrictMonoOn z (Ici c2)))

end WantedExt.Biology.MarkerNoBounceRadiationWanted
