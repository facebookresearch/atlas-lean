/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# No limit cycles under same-sign self-regulation

Two species with densities `x, y ≥ 0` follow `ẋ = x f(x,y)`, `ẏ = y g(x,y)` with `f, g`
of class `C¹` on the open quadrant `{x > 0, y > 0}`; no sign is imposed on the
interspecific effects `∂f/∂y`, `∂g/∂x`. If `∂f/∂x` and `∂g/∂y` are both nonpositive
everywhere, or both nonnegative everywhere, in the open quadrant, and are not both
identically zero there, then the system has no limit cycle in the open quadrant.

Recorded here: the proposition with a limit cycle rendered as an isolated closed orbit:
a nonconstant periodic solution staying in the open quadrant, with some period `T > 0`,
for which there is `ε > 0` such that every nonconstant periodic solution staying in the
open quadrant whose range lies within distance `ε` of its range has the same range. The
source defines a limit cycle as an isolated closed trajectory (Remark 4.1) and proves the
claim with a Dulac function.

Sources: Chloe Mian, Sylvain Billiard, Violaine Llaurens, Charline Smadi, "Dynamics of
Two Species with Density-Dependent Interactions and Application to Mutualism", Bulletin of
Mathematical Biology 88(9) (2026), 152, Proposition 4.8 (Section 4),
https://doi.org/10.1007/s11538-026-01724-1 (preprint arXiv:2509.06062).
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.MetricSpace.Basic

@[expose] public section

namespace WantedExt.Biology.SameSignSelfRegulationWanted

/-- The open (strictly positive) quadrant `{x > 0, y > 0}`. -/
def openQuadrant : Set (ℝ × ℝ) := {p | 0 < p.1 ∧ 0 < p.2}

/-- The vector field `(x f(x, y), y g(x, y))` of system (1) at `p = (x, y)`. -/
def field (f g : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1 * f p, p.2 * g p)

/-- A solution of system (1) on all of `ℝ`: `z'(t) = field (z t)` for every `t`. -/
def IsSolution (f g : ℝ × ℝ → ℝ) (z : ℝ → ℝ × ℝ) : Prop :=
  ∀ t : ℝ, HasDerivAt z (field f g (z t)) t

/-- A closed orbit of system (1) in the open quadrant: a nonconstant periodic solution
staying in the open quadrant, with some period `T > 0`. -/
def IsClosedOrbitIn (f g : ℝ × ℝ → ℝ) (c : ℝ → ℝ × ℝ) : Prop :=
  IsSolution f g c ∧ (∀ t : ℝ, c t ∈ openQuadrant) ∧
    ∃ T : ℝ, 0 < T ∧ (∀ t : ℝ, c (t + T) = c t) ∧ ∃ t : ℝ, c t ≠ c 0

/-- A limit cycle of system (1) in the open quadrant: an isolated closed orbit, i.e. a
closed orbit for which there is some `ε > 0` such that every closed orbit whose range
lies within distance `ε` of its range has the same range. -/
def IsLimitCycleIn (f g : ℝ × ℝ → ℝ) (c : ℝ → ℝ × ℝ) : Prop :=
  IsClosedOrbitIn f g c ∧
    ∃ ε : ℝ, 0 < ε ∧ ∀ d : ℝ → ℝ × ℝ, IsClosedOrbitIn f g d →
      (∀ q ∈ Set.range d, ∃ p ∈ Set.range c, dist q p < ε) → Set.range d = Set.range c

/-- **No limit cycles under same-sign self-regulation.** Let `f, g` be `C¹` on the open
quadrant. If the self-regulation terms `∂f/∂x` and `∂g/∂y` are both nonpositive everywhere,
or both nonnegative everywhere, in the open quadrant, and are not both identically zero
there, then system (1) has no limit cycle in the open quadrant (no isolated nonconstant
periodic solution there).

Source: Mian et al. (2026), Proposition 4.8. -/
public theorem_wanted no_limit_cycle_of_same_sign_self_regulation
    (f g : ℝ × ℝ → ℝ)
    (hf : ContDiffOn ℝ 1 f openQuadrant)
    (hg : ContDiffOn ℝ 1 g openQuadrant)
    (hsign : (∀ p ∈ openQuadrant, deriv (fun u : ℝ => f (u, p.2)) p.1 ≤ 0 ∧
        ∀ p ∈ openQuadrant, deriv (fun v : ℝ => g (p.1, v)) p.2 ≤ 0) ∨
      (∀ p ∈ openQuadrant, 0 ≤ deriv (fun u : ℝ => f (u, p.2)) p.1 ∧
        ∀ p ∈ openQuadrant, 0 ≤ deriv (fun v : ℝ => g (p.1, v)) p.2))
    (hnontriv : ¬ ((∀ p ∈ openQuadrant, deriv (fun u : ℝ => f (u, p.2)) p.1 = 0) ∧
        (∀ p ∈ openQuadrant, deriv (fun v : ℝ => g (p.1, v)) p.2 = 0))) :
    ¬ ∃ c : ℝ → ℝ × ℝ, IsLimitCycleIn f g c

end WantedExt.Biology.SameSignSelfRegulationWanted
