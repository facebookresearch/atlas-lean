/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Basic.ENNReal.Real
public import Mathlib.Topology.NhdsWithin
public import Mathlib.Tactic.Linarith
public import PhyslibExt.StatisticalMechanics.RandomCluster.IVPressureConvex
import all WantedExt.Biology.TumourBurdenRadiationWanted

@[expose] public section

namespace WantedExt.Biology.MarkerNoBounceRadiationWanted

open Filter Topology Set
open WantedExt.Biology.TumourBurdenRadiationWanted

/-- A strict local minimum: every sufficiently nearby distinct time has a larger value. -/
def IsStrictLocalMinAt (z : ℝ → ℝ) (b : ℝ) : Prop :=
  ∀ᶠ t in 𝓝[≠] b, z b < z t

/-- A strict local maximum: every sufficiently nearby distinct time has a smaller value. -/
def IsStrictLocalMaxAt (z : ℝ → ℝ) (a : ℝ) : Prop :=
  ∀ᶠ t in 𝓝[≠] a, z t < z a

/-- **No marker bounce without immune killing under decaying radiation.**
Let `p₁, s₁, lam, u, x₀ > 0`, `p, s ≥ 0`, and `p + s > 0`. On `[0, ∞)`,
let `x' = (p₁ - s₁ exp(-lam t)) x`, `x(0) = x₀`, and
`z' = (p + s exp(-lam t)) x - u z`, `z(0) = z₀`, with arbitrary real `z₀`.
There is a separating time in `[0, ∞]`: every positive-time strict local
maximum is at or before it, and every positive-time strict local minimum is
at or after it. Thus no strict local minimum precedes a strict local maximum.
The marker is monotone, fall-then-rise, rise-then-fall, or rise-fall-rise;
fall-rise-fall is excluded. The shape clauses use monotonicity on closed
intervals, including their turning points.

The prerequisite hypothesis `hTumour` is the statement recorded by
`tumour_burden_exponential_kill` for these same parameters. The other
prerequisite is `StatMech.FK.ivp2_Kcgf_convexOn`, instantiated with weights
`p, s` and exponents `0, -lam`.

This precise all-times statement is derived by the ATLAS page of the same
title, rather than printed in the cited paper, whose Discussion gives an
intuitive no-bounce argument. Source: Y. Yamamoto et al., "Tumour and immune
cell dynamics explain the PSA bounce after prostate cancer brachytherapy",
British Journal of Cancer (2016), https://doi.org/10.1038/bjc.2016.171,
Equations (1a) and (3) with the immune term removed, and Discussion. -/
public theorem_wanted marker_no_bounce_exponential_kill
    (p1 s1 lam u x0 p s z0 : ℝ)
    (hp1 : 0 < p1) (hs1 : 0 < s1) (hlam : 0 < lam) (hu : 0 < u)
    (hx0 : 0 < x0) (hp : 0 ≤ p) (hs : 0 ≤ s) (hps : 0 < p + s)
    (x z : ℝ → ℝ) (hx_initial : x 0 = x0) (hz_initial : z 0 = z0)
    (hxODE : ∀ t ∈ Ici (0 : ℝ),
      HasDerivWithinAt x (rate p1 s1 lam t * x t) (Ici 0) t)
    (hzODE : ∀ t ∈ Ici (0 : ℝ),
      HasDerivWithinAt z ((p + s * Real.exp (-lam * t)) * x t - u * z t)
        (Ici 0) t)
    (hTumour : ProofWanted.Stmt (tumour_burden_exponential_kill
      p1 s1 lam x0 hp1 hlam hs1.le hx0 x hx_initial hxODE)) :
    let _ := StatMech.FK.ivp2_Kcgf_convexOn
      (fun i : Bool => cond i s p) (fun i : Bool => cond i (-lam) 0)
      (by intro i; cases i <;> assumption)
      (by
        by_cases h : 0 < p
        · exact ⟨false, h⟩
        · exact ⟨true, by change 0 < s; linarith⟩)
    (∃ τ : ENNReal,
      (∀ a : ℝ, 0 < a → IsStrictLocalMaxAt z a → ENNReal.ofReal a ≤ τ) ∧
      (∀ b : ℝ, 0 < b → IsStrictLocalMinAt z b → τ ≤ ENNReal.ofReal b)) ∧
    (¬ ∃ b a : ℝ, 0 < b ∧ b < a ∧
      IsStrictLocalMinAt z b ∧ IsStrictLocalMaxAt z a) ∧
    ((MonotoneOn z (Ici (0 : ℝ)) ∨ AntitoneOn z (Ici (0 : ℝ))) ∨
      (∃ b : ℝ, 0 < b ∧ AntitoneOn z (Icc 0 b) ∧ MonotoneOn z (Ici b)) ∨
      (∃ a : ℝ, 0 < a ∧ MonotoneOn z (Icc 0 a) ∧ AntitoneOn z (Ici a)) ∨
      (∃ a b : ℝ, 0 < a ∧ a < b ∧ MonotoneOn z (Icc 0 a) ∧
        AntitoneOn z (Icc a b) ∧ MonotoneOn z (Ici b)))

end WantedExt.Biology.MarkerNoBounceRadiationWanted
