/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Algebra.Ring.Real

/-!
# Transient tolerance in the plane

The strict comparison defining tolerance uses a common time. The graph order, in contrast,
compares two possibly different, strictly positive times.
-/

@[expose] public section

namespace TransientCompetition

/-- The pre-conditioned trajectory `ψ` exhibits tolerance relative to the reference trajectory
`φ` if its first coordinate is strictly smaller at some common time `t > 0`.

Sources: Day, Rubin and Chow, *Competition between transients in the rate of approach to a
fixed point*, arXiv:0804.0248v1, Definition 2.3. -/
def ExhibitsTolerance (φ ψ : ℝ → ℝ × ℝ) : Prop :=
  ∃ t > 0, (ψ t).1 < (φ t).1

/-- The graph of `ψ` is bounded below by that of `φ` if at every pair of positive times `s,t`
with equal first coordinates, the second coordinate of `ψ t` is greater than that of `φ s`.

Sources: Day, Rubin and Chow, *Competition between transients in the rate of approach to a
fixed point*, arXiv:0804.0248v1, Definition 3.13. -/
def GraphBoundedBelow (φ ψ : ℝ → ℝ × ℝ) : Prop :=
  ∀ s > 0, ∀ t > 0, (φ s).1 = (ψ t).1 → (φ s).2 < (ψ t).2

/-- In a region of inhibition `Ω` in the closed first quadrant, the first velocity `f` is
nonincreasing in the second coordinate on every vertical slice of `Ω`.

Sources: Day, Rubin and Chow, *Competition between transients in the rate of approach to a
fixed point*, arXiv:0804.0248v1, Definition 3.12 (weak monotonicity). -/
def IsInhibitionRegion (f : ℝ × ℝ → ℝ) (Ω : Set (ℝ × ℝ)) : Prop :=
  (∀ p ∈ Ω, 0 ≤ p.1 ∧ 0 ≤ p.2) ∧ ∀ p ∈ Ω, ∀ q ∈ Ω,
    p.1 = q.1 → p.2 ≤ q.2 → f q ≤ f p

/-- For continuous reference and pre-conditioned trajectories `φ,ψ`, the set of positive
common times at which the first coordinate of `ψ` is strictly below that of `φ` is open.

Sources: Day, Rubin and Chow, *Competition between transients in the rate of approach to a
fixed point*, arXiv:0804.0248v1, openness assertion of Proposition 2.5. -/
theorem isOpen_toleranceTimes {φ ψ : ℝ → ℝ × ℝ} (hφ : Continuous φ) (hψ : Continuous ψ) :
    IsOpen {t : ℝ | 0 < t ∧ (ψ t).1 < (φ t).1} :=
  isOpen_Ioi.inter (isOpen_lt hψ.fst hφ.fst)

/-- If `φ t = ψ (t + δ)` for all nonnegative times, with `δ > 0`, and the first coordinate
of `ψ` is nonincreasing on nonnegative times, `ψ` cannot exhibit tolerance relative to `φ`.

Sources: Day, Rubin and Chow, *Competition between transients in the rate of approach to a
fixed point*, arXiv:0804.0248v1, Proposition 3.1, expressed using its forward time shift. -/
theorem not_exhibitsTolerance_of_timeShift {φ ψ : ℝ → ℝ × ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hshift : ∀ t ≥ 0, φ t = ψ (t + δ)) (hψ : AntitoneOn (fun t => (ψ t).1) (Set.Ici 0)) :
    ¬ ExhibitsTolerance φ ψ := by
  rintro ⟨t, ht, hlt⟩
  rw [hshift t ht.le] at hlt
  exact hlt.not_ge (hψ ht.le (add_nonneg ht.le hδ.le) (le_add_of_nonneg_right hδ.le))

end TransientCompetition
