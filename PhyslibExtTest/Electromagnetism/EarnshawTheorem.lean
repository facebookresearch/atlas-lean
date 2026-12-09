/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.Electromagnetism.EarnshawTheorem

/-!
# Tests for Earnshaw's theorem

The nonconstant potential given by the first coordinate on the open unit ball has no strict
minimum or maximum, and its energies for charges `2` and `-3` have no strict minimum.
The squared norm provides a strict minimum and therefore cannot be harmonic on that ball.

Source: Earnshaw's theorem of electrostatics, as in R. P. Feynman, R. B. Leighton and M. Sands,
*The Feynman Lectures on Physics*, Volume II, New Millennium Edition, Section 5-2.
-/

open Filter Topology InnerProductSpace

namespace MathlibExtTest.Physics.EarnshawTheorem

private def potential : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
  PiLp.proj 2 (fun _ : Fin 3 => ℝ) 0

private theorem potential_harmonic :
    HarmonicOnNhd potential (Set.univ : Set (EuclideanSpace ℝ (Fin 3))) := by
  intro x _
  refine ⟨potential.contDiff.contDiffAt, ?_⟩
  have hd : fderiv ℝ potential = fun _ => potential :=
    funext fun _ => potential.fderiv
  filter_upwards with y
  simp [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis, iteratedFDeriv_two_apply, hd]

example : ¬ ∀ᶠ x in 𝓝[≠] (0 : EuclideanSpace ℝ (Fin 3)), potential 0 < potential x := by
  exact (MathlibExt.Physics.earnshaw_theorem (Metric.ball 0 1) Metric.isOpen_ball potential
    (potential_harmonic.mono (Set.subset_univ _))).1 0 (Metric.mem_ball_self zero_lt_one)

example : ¬ ∀ᶠ x in 𝓝[≠] (0 : EuclideanSpace ℝ (Fin 3)), potential x < potential 0 := by
  exact (MathlibExt.Physics.earnshaw_theorem (Metric.ball 0 1) Metric.isOpen_ball potential
    (potential_harmonic.mono (Set.subset_univ _))).2.1 0 (Metric.mem_ball_self zero_lt_one)

example : ¬ ∀ᶠ x in 𝓝[≠] (0 : EuclideanSpace ℝ (Fin 3)),
    (2 : ℝ) * potential 0 < 2 * potential x := by
  exact (MathlibExt.Physics.earnshaw_theorem (Metric.ball 0 1) Metric.isOpen_ball potential
    (potential_harmonic.mono (Set.subset_univ _))).2.2 2 (by norm_num) 0
    (Metric.mem_ball_self zero_lt_one)

example : ¬ ∀ᶠ x in 𝓝[≠] (0 : EuclideanSpace ℝ (Fin 3)),
    (-3 : ℝ) * potential 0 < -3 * potential x := by
  exact (MathlibExt.Physics.earnshaw_theorem (Metric.ball 0 1) Metric.isOpen_ball potential
    (potential_harmonic.mono (Set.subset_univ _))).2.2 (-3) (by norm_num) 0
    (Metric.mem_ball_self zero_lt_one)

example : ¬ HarmonicOnNhd (fun x : EuclideanSpace ℝ (Fin 3) => ‖x‖ ^ 2)
    (Metric.ball 0 1) := by
  intro h
  apply (MathlibExt.Physics.earnshaw_theorem (Metric.ball 0 1) Metric.isOpen_ball _ h).1 0
    (Metric.mem_ball_self zero_lt_one)
  filter_upwards [eventually_mem_nhdsWithin] with x hx
  have hxne : x ≠ 0 := hx
  simpa using sq_pos_of_pos (norm_pos_iff.mpr hxne)

end MathlibExtTest.Physics.EarnshawTheorem
