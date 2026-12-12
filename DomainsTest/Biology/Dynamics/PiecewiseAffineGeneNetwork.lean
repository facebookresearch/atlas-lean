/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Dynamics.PiecewiseAffineGeneNetwork
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for piecewise-affine (Glass) gene network models

The two-gene negative feedback loop `ẋ₁ = (3/2) s⁻(x₂, 1) - x₁`, `ẋ₂ = (3/2) s⁺(x₁, 1) - x₂`
on `[0, 2]²` cycles through the four regular domains `00 → 10 → 11 → 01 → 00`. The cycle
satisfies every hypothesis of Farcot and Gouzé's Theorem 2 (unique exit directions, crossings,
transparent walls, aligned focal points, every variable switching), with a single threshold
crossed in each direction.

Source: Etienne Farcot and Jean-Luc Gouzé, *Limit cycles in piecewise-affine gene network models
with multiple interaction loops*, International Journal of Systems Science 41 (2010), 119–130;
arXiv:0903.1969, Theorem 2 and Section 4.1.
-/

namespace DomainsTest.Biology.Dynamics.PiecewiseAffineGeneNetwork

open Domains.Biology.Dynamics.PiecewiseAffineGeneNetwork

noncomputable section

/-- The two-gene negative feedback loop, with thresholds `1` and bounds `2`. -/
abbrev loop : GlassNetwork 2 where
  q := fun _ => 2
  q_pos := fun _ => by norm_num
  θ := fun _ k => (k : ℝ)
  θ_zero := fun _ => by simp
  θ_strictMono := fun _ a b h => show ((a : ℕ) : ℝ) < ((b : ℕ) : ℝ) from Nat.cast_lt.mpr h
  γ := fun _ => 1
  γ_pos := fun _ => one_pos
  κ := fun a i =>
    if i = 0 then (if a 1 = 0 then 3 / 2 else 0) else (if a 0 = 1 then 3 / 2 else 0)
  κ_nonneg := fun a i => by split_ifs <;> norm_num
  focal_le := fun a i => by
    simp only [Fin.val_last, Nat.cast_ofNat, div_one]
    split_ifs <;> norm_num
  focal_ne_threshold := fun a i k hk0 hklast => by
    have hk : k = 1 := by
      fin_cases k
      · exact absurd rfl hk0
      · rfl
      · exact absurd rfl hklast
    subst hk
    simp only [div_one, Fin.isValue, Fin.val_one, Nat.cast_one]
    split_ifs <;> norm_num

/-- The regular domain with segment `u` on the first axis and `v` on the second. -/
abbrev dom (u v : Fin 2) : loop.Domain := fun i => if i = 0 then u else v

/-- The domains `00, 10, 11, 01` with exit directions `1, 2, 1, 2` (counted from `0` here). -/
abbrev cycle : loop.DomainCycle 4 where
  a := ![dom 0 0, dom 1 0, dom 1 1, dom 0 1]
  s := ![0, 1, 0, 1]

example : ∀ i, loop.exitDirections (cycle.a i) = {cycle.s i} := by
  intro i
  ext j
  fin_cases i <;> fin_cases j <;>
    simp [GlassNetwork.exitDirections, GlassNetwork.focal, GlassNetwork.lower,
      GlassNetwork.upper, loop, dom] <;> norm_num

example : ∀ i, loop.CrossesInto (cycle.a i) (cycle.a (i + 1)) (cycle.s i) := by
  intro i
  fin_cases i
  · refine ⟨fun j hj => ?_, Or.inl ⟨?_, ?_⟩⟩
    · fin_cases j <;> simp_all [dom]
    · norm_num [GlassNetwork.focal, GlassNetwork.upper, loop, cycle, dom]
    · simp [cycle, dom]
  · refine ⟨fun j hj => ?_, Or.inl ⟨?_, ?_⟩⟩
    · fin_cases j <;> simp_all [dom]
    · norm_num [GlassNetwork.focal, GlassNetwork.upper, loop, cycle, dom]
    · simp [cycle, dom]
  · refine ⟨fun j hj => ?_, Or.inr ⟨?_, ?_⟩⟩
    · fin_cases j <;> simp_all [dom]
    · norm_num [GlassNetwork.focal, GlassNetwork.lower, loop, cycle, dom]
    · simp [cycle, dom]
  · refine ⟨fun j hj => ?_, Or.inr ⟨?_, ?_⟩⟩
    · fin_cases j <;> simp_all [dom]
    · norm_num [GlassNetwork.focal, GlassNetwork.lower, loop, cycle, dom]
    · simp [cycle, dom]

example : ∀ i, loop.IsTransparentWall (cycle.a i) (cycle.a (i + 1)) (cycle.s i) := by
  intro i
  fin_cases i <;>
    simp [GlassNetwork.IsTransparentWall, GlassNetwork.focal, GlassNetwork.lower,
      GlassNetwork.upper, loop, cycle, dom] <;> norm_num

example : ∀ i j, j ≠ cycle.s (i + 1) →
    loop.focal (cycle.a (i + 1)) j = loop.focal (cycle.a i) j := by
  intro i j hj
  fin_cases i <;> fin_cases j <;> simp_all [GlassNetwork.focal, loop, dom]

example : ∀ j, ∃ i, cycle.s i = j := by
  intro j
  fin_cases j
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩

example : ¬ cycle.TwoThresholdsCrossed := by
  rintro ⟨i, k, hs, hθ⟩
  fin_cases i <;> fin_cases k <;>
    simp_all [GlassNetwork.DomainCycle.threshold, GlassNetwork.exitThreshold,
      GlassNetwork.focal, GlassNetwork.lower, GlassNetwork.upper, loop, cycle, dom] <;>
    norm_num at hθ

/-- The transition map out of `00` sends the entry point `(0, 1/2)` to `(1, 1/6)`. -/
example : loop.transitionMap (cycle.a 0) (cycle.s 0) ![0, 1 / 2] = ![1, 1 / 6] := by
  funext j
  fin_cases j <;>
    simp [GlassNetwork.transitionMap, GlassNetwork.exitThreshold, GlassNetwork.focal,
      GlassNetwork.lower, GlassNetwork.upper, loop, cycle, dom] <;> norm_num

end

end DomainsTest.Biology.Dynamics.PiecewiseAffineGeneNetwork
