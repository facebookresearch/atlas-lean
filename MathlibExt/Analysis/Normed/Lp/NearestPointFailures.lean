/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Analysis.Convex.Basic

/-!
# Failures of unique nearest points outside the closed convex Hilbert setting

In a Hilbert space every nonempty closed convex set has a unique nearest point to each point.
Two exercises from Axler's §8B show that neither hypothesis can be dropped.

* In $\ell^2$, the closed set of points $(1+1/(k+1))e_k$ has distance $1$ from the origin, but
  no point of it is at distance $1$.
* For the max norm on $\mathbb R^2$, the closed convex half-plane $x\le0$ has infinitely many
  points nearest to $(1,0)$.
-/

public section

open Metric Set

namespace NearestPointFailures

/-- The scaled standard vector `(1 + 1 / (k + 1)) e_k` in `ℓ²`. -/
private noncomputable def u (𝕜 : Type*) [RCLike 𝕜] (k : ℕ) : lp (fun _ : ℕ ↦ 𝕜) 2 :=
  lp.single 2 k (((1 + 1 / ((k : ℝ) + 1) : ℝ)) : 𝕜)

private theorem norm_u (𝕜 : Type*) [RCLike 𝕜] (k : ℕ) : ‖u 𝕜 k‖ = 1 + 1 / ((k : ℝ) + 1) := by
  rw [u, lp.norm_single (by norm_num), RCLike.norm_ofReal, abs_of_pos (by positivity)]

private theorem one_le_dist_u (𝕜 : Type*) [RCLike 𝕜] {j k : ℕ} (hjk : j ≠ k) :
    1 ≤ dist (u 𝕜 j) (u 𝕜 k) := by
  rw [dist_eq_norm]
  refine le_trans ?_ (lp.norm_apply_le_norm (by norm_num) (u 𝕜 j - u 𝕜 k) j)
  rw [lp.coeFn_sub, Pi.sub_apply, u, u, lp.single_apply_self, lp.single_apply_ne 2 k _ hjk,
    sub_zero, RCLike.norm_ofReal, abs_of_pos (by positivity)]
  have : (0 : ℝ) ≤ 1 / ((j : ℝ) + 1) := by positivity
  linarith

/-- **A closed set in $\ell^2$ with no point nearest to the origin.** Over $\mathbb R$ or
$\mathbb C$, there is a nonempty closed subset $U$ of $\ell^2$ and a point $a\in\ell^2$ such that no
$b\in U$ satisfies $\|a-b\|=\operatorname{dist}(a,U)$. One may take $a=0$ and
$U=\{(1+1/(k+1))e_k : k\ge0\}$: distinct points of $U$ are at distance at least $1$, so $U$ is
closed, and the norms of its points decrease strictly towards $1$.

Source: Sheldon Axler, *Measure, Integration & Real Analysis*, GTM 282, §8B, Exercise 12,
p. 235, https://measure.axler.net/. -/
theorem exists_isClosed_not_exists_nearest (𝕜 : Type*) [RCLike 𝕜] :
    ∃ U : Set (lp (fun _ : ℕ ↦ 𝕜) 2), U.Nonempty ∧ IsClosed U ∧
      ∃ a, ¬ ∃ b ∈ U, ‖a - b‖ = infDist a U := by
  refine ⟨range (u 𝕜), range_nonempty _, ?_, 0, ?_⟩
  · refine isClosed_of_pairwise_le_dist one_pos ?_
    rintro _ ⟨j, rfl⟩ _ ⟨k, rfl⟩ hne
    exact one_le_dist_u 𝕜 fun h ↦ hne (h ▸ rfl)
  · rintro ⟨_, ⟨k, rfl⟩, hk⟩
    have hle : infDist (0 : lp (fun _ : ℕ ↦ 𝕜) 2) (range (u 𝕜)) ≤ ‖u 𝕜 (k + 1)‖ := by
      simpa using infDist_le_dist_of_mem (x := (0 : lp (fun _ : ℕ ↦ 𝕜) 2)) (mem_range_self (k + 1))
    rw [zero_sub, norm_neg] at hk
    rw [← hk, norm_u, norm_u] at hle
    have h1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have h2 : 1 / ((((k + 1 : ℕ)) : ℝ) + 1) < 1 / ((k : ℝ) + 1) := by
      apply one_div_lt_one_div_of_lt h1
      push_cast
      linarith
    linarith

/-- **For the max norm a closed convex set can have infinitely many nearest points.** In
$\mathbb R^2$ with the norm $\|(x,y)\|_\infty=\max\{|x|,|y|\}$ there are a closed convex set
$U$ and a point $z$ such that infinitely many $w\in U$ satisfy
$\|z-w\|_\infty=\operatorname{dist}(z,U)$. One may take the half-plane $U=\{(x,y):x\le0\}$
and $z=(1,0)$: the distance is $1$, attained at every $(0,t)$ with $|t|\le1$.

Source: Sheldon Axler, *Measure, Integration & Real Analysis*, GTM 282, §8B, Exercise 13,
p. 235, https://measure.axler.net/. -/
theorem exists_isClosed_convex_infinite_nearest :
    ∃ U : Set (ℝ × ℝ), IsClosed U ∧ Convex ℝ U ∧
      ∃ z, {w ∈ U | ‖z - w‖ = infDist z U}.Infinite := by
  refine ⟨Prod.fst ⁻¹' Iic 0, isClosed_Iic.preimage continuous_fst,
    (convex_Iic 0).linear_preimage (LinearMap.fst ℝ ℝ ℝ), ((1 : ℝ), (0 : ℝ)), ?_⟩
  have hU : (Prod.fst ⁻¹' Iic (0 : ℝ) : Set (ℝ × ℝ)).Nonempty := ⟨(0, 0), by simp⟩
  have hdist : infDist ((1 : ℝ), (0 : ℝ)) (Prod.fst ⁻¹' Iic 0) = 1 := by
    refine le_antisymm ?_ ((le_infDist hU).mpr fun p hp ↦ ?_)
    · have := infDist_le_dist_of_mem (x := ((1 : ℝ), (0 : ℝ)))
        (show ((0 : ℝ), (0 : ℝ)) ∈ (Prod.fst ⁻¹' Iic 0 : Set (ℝ × ℝ)) by simp)
      simpa [Prod.dist_eq, Real.dist_eq] using this
    · rw [Prod.dist_eq, Real.dist_eq]
      have hp' : p.1 ≤ 0 := hp
      exact le_max_of_le_left (by rw [abs_of_pos (by linarith)]; linarith)
  have hinj : InjOn (fun t : ℝ ↦ ((0 : ℝ), t)) (Icc (-1) 1) := fun s _ t _ h ↦
    (Prod.mk.inj h).2
  refine ((Icc_infinite (by norm_num : (-1 : ℝ) < 1)).image hinj).mono ?_
  rintro _ ⟨t, ht, rfl⟩
  refine ⟨show ((0 : ℝ), t).1 ∈ Iic 0 from le_rfl, ?_⟩
  rw [hdist, Prod.norm_def]
  simp only [Prod.fst_sub, Prod.snd_sub, sub_zero, zero_sub, norm_one, norm_neg,
    Real.norm_eq_abs]
  exact max_eq_left (abs_le.mpr ht)

end NearestPointFailures
