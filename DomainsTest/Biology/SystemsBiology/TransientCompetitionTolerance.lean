/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.SystemsBiology.TransientCompetitionTolerance
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# An initial equality with strictly ordered positive-time graphs

For `x' = y - x`, `y' = -2y`, take reference initial point `(1,4)` and pre-conditioned
initial point `(1,1)`. The matrix is triangular with distinct eigenvalues `-1,-2`.
The trajectories solve the ODE, remain in the quadrant, converge to zero, and exhibit
tolerance. Their graphs have the specified order at all positive equal-abscissa pairs,
but no such pair is in a region of inhibition, even if times zero are allowed in the conclusion.
-/

open Filter Topology TransientCompetition

namespace TransientCompetitionTest

private noncomputable def orbit (x y t : ℝ) : ℝ × ℝ :=
  let u := Real.exp (-t)
  ((x + y) * u - y * (u * u), y * (u * u))

private theorem orbit_zero (x y : ℝ) : orbit x y 0 = (x, y) := by simp [orbit]

private theorem orbit_solves (x y t : ℝ) :
    HasDerivAt (orbit x y) ((orbit x y t).2 - (orbit x y t).1, -2 * (orbit x y t).2) t := by
  have hu : HasDerivAt (fun s : ℝ => Real.exp (-s)) (-Real.exp (-t)) t := by
    simpa using (hasDerivAt_id t).neg.exp
  have hs := (hu.mul hu).const_mul y
  have h := (((hu.const_mul (x + y)).sub hs).prodMk hs)
  convert h using 1
  · funext s
    rfl
  · apply Prod.ext <;> dsimp [orbit] <;> ring

private theorem orbit_tendsto (x y : ℝ) : Tendsto (orbit x y) atTop (𝓝 (0, 0)) := by
  have hu := Real.tendsto_exp_neg_atTop_nhds_zero
  have hs := (hu.mul hu).const_mul y
  unfold orbit
  simpa using (((hu.const_mul (x + y)).sub hs).prodMk_nhds hs)

private theorem orbit_nonneg {x y t : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (ht : 0 ≤ t) :
    0 ≤ (orbit x y t).1 ∧ 0 ≤ (orbit x y t).2 := by
  let u := Real.exp (-t)
  have hu : 0 < u := Real.exp_pos _
  have hu' : u ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)
  change 0 ≤ (x + y) * u - y * (u * u) ∧ 0 ≤ y * (u * u)
  constructor
  · nlinarith [mul_nonneg hx hu.le, mul_nonneg (mul_nonneg hy hu.le) (sub_nonneg.mpr hu')]
  · exact mul_nonneg hy (mul_nonneg hu.le hu.le)

private theorem strict_comparison {t : ℝ} (ht : 0 < t) : (orbit 1 1 t).1 < (orbit 1 4 t).1 := by
  let u := Real.exp (-t)
  have hu : 0 < u := Real.exp_pos _
  have hu' : u < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht)
  change (1 + 1) * u - 1 * (u * u) < (1 + 4) * u - 4 * (u * u)
  nlinarith [mul_pos hu (sub_pos.mpr hu')]

private theorem graph_order : GraphBoundedBelow (orbit 1 4) (orbit 1 1) := by
  intro s hs t ht heq
  let u := Real.exp (-t)
  let v := Real.exp (-s)
  have hu : u < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht)
  have hv : v < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hs)
  have hv₀ : 0 < v := Real.exp_pos _
  change (1 + 4) * v - 4 * (v * v) = (1 + 1) * u - 1 * (u * u) at heq
  have hv₄ : 4 * v < 1 := by
    by_contra! hn
    nlinarith [mul_nonneg (sub_nonneg.mpr hv.le) (sub_nonneg.mpr hn),
      mul_pos (sub_pos.mpr hu) (sub_pos.mpr hu)]
  have hsep : 2 * v < u := by
    by_contra! hn
    have hpos : 0 ≤ 2 - u - 2 * v := by linarith
    nlinarith [mul_nonneg (sub_nonneg.mpr hn) hpos]
  change 4 * (v * v) < 1 * (u * u)
  nlinarith [mul_pos (sub_pos.mpr hsep) (show 0 < u + 2 * v by linarith)]

private theorem no_region {s t : ℝ} {Ω : Set (ℝ × ℝ)}
    (hΩ : IsInhibitionRegion (fun p => p.2 - p.1) Ω) (hr : orbit 1 4 s ∈ Ω)
    (hp : orbit 1 1 t ∈ Ω) (heq : (orbit 1 4 s).1 = (orbit 1 1 t).1) : False := by
  have hy : (orbit 1 4 s).2 = (orbit 1 1 t).2 := by
    rcases le_total (orbit 1 4 s).2 (orbit 1 1 t).2 with h | h
    · have h' := hΩ.2 _ hr _ hp heq h
      dsimp only at h'
      linarith
    · have h' := hΩ.2 _ hp _ hr heq.symm h
      dsimp only at h'
      linarith
  let u := Real.exp (-t)
  let v := Real.exp (-s)
  have hu : 0 < u := Real.exp_pos _
  have hv : 0 < v := Real.exp_pos _
  change 4 * (v * v) = 1 * (u * u) at hy
  change (1 + 4) * v - 4 * (v * v) = (1 + 1) * u - 1 * (u * u) at heq
  have hz : (u - 2 * v) * (u + 2 * v) = 0 := by nlinarith
  rcases mul_eq_zero.mp hz with h | h <;> linarith

private theorem equalInitialCounterexample : (orbit 1 4 0).1 = (orbit 1 1 0).1 ∧
    ExhibitsTolerance (orbit 1 4) (orbit 1 1) ∧ GraphBoundedBelow (orbit 1 4) (orbit 1 1) ∧
    ¬ ∃ (Ω : Set (ℝ × ℝ)) (s t : ℝ), IsInhibitionRegion (fun p => p.2 - p.1) Ω ∧
      orbit 1 4 s ∈ Ω ∧ orbit 1 1 t ∈ Ω ∧ (orbit 1 4 s).1 = (orbit 1 1 t).1 := by
  refine ⟨by simp [orbit_zero], ⟨1, zero_lt_one, strict_comparison zero_lt_one⟩, graph_order, ?_⟩
  rintro ⟨Ω, s, t, hΩ, hr, hp, heq⟩
  exact no_region hΩ hr hp heq

#print axioms orbit_solves
#print axioms orbit_tendsto
#print axioms orbit_nonneg
#print axioms strict_comparison
#print axioms equalInitialCounterexample

end TransientCompetitionTest
