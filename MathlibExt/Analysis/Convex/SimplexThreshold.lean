/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Convex.StdSimplex
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Euclidean projection onto a probability simplex by a common threshold -/

@[expose] public section

open Finset Set

namespace EuclideanSpace

/-- For a finite real vector of total mass one (negative entries are allowed), there is a
nonnegative threshold `c` at which the positive parts of `x i - c` sum to one.
Sources: Casanellas, Fernández-Sánchez and Garrote-López, *Distance to the stochastic part of
phylogenetic varieties*, arXiv:1912.02138, §3 (threshold formulation derived here). -/
theorem exists_simplex_threshold {ι : Type*} [Fintype ι] (x : ι → ℝ) (hx : ∑ i, x i = 1) :
    ∃ c : ℝ, 0 ≤ c ∧ ∑ i, max (x i - c) 0 = 1 := by
  let b := ∑ i, |x i|
  let F := fun c : ℝ => ∑ i, max (x i - c) 0
  have hb : 0 ≤ b := sum_nonneg fun _ _ => abs_nonneg _
  have hF : Continuous F := by unfold F; fun_prop
  have h0 : 1 ≤ F 0 := by
    rw [← hx]
    exact sum_le_sum fun i _ => by simp [le_max_left]
  have hB : F b = 0 := sum_eq_zero fun i _ => max_eq_right <| sub_nonpos.mpr <|
    (le_abs_self _).trans (single_le_sum (f := fun j => |x j|) (fun j _ => abs_nonneg _) (mem_univ i))
  obtain ⟨c, hc, he⟩ := intermediate_value_Icc' hb hF.continuousOn
    (show (1 : ℝ) ∈ Icc (F b) (F 0) from ⟨by rw [hB]; norm_num, h0⟩)
  exact ⟨c, hc.1, he⟩

/-- If clipping `x i - c` at zero gives a vector `y` of total mass one, then for every
probability vector `z`, the squared Euclidean distance from `x` to `z` dominates the sum of
the squared distances from `x` to `y` and from `y` to `z`. In particular `y` is the unique
closest probability vector. There is no sign or normalization hypothesis on `x` or `c`.
Sources: Casanellas, Fernández-Sánchez and Garrote-López, *Distance to the stochastic part of
phylogenetic varieties*, arXiv:1912.02138, §3 (squared-distance bound derived here). -/
theorem dist_sq_add_le_of_simplex_threshold {ι : Type*} [Fintype ι]
    (x y z : EuclideanSpace ℝ ι) (c : ℝ) (hy : ∀ i, y i = max (x i - c) 0)
    (hys : ∑ i, y i = 1) (hz : WithLp.ofLp z ∈ stdSimplex ℝ ι) :
    dist x y ^ 2 + dist y z ^ 2 ≤ dist x z ^ 2 := by
  have hzs : ∑ i, z i = 1 := hz.2
  have hpoint (i : ι) : (x i - y i)^2 + (y i - z i)^2 ≤
      (x i - z i)^2 + (2 * c) * (z i - y i) := by
    have hzi : 0 ≤ z i := hz.1 i
    rcases le_total (x i - c) 0 with h | h
    · rw [hy i, max_eq_right h]
      nlinarith [mul_nonneg (sub_nonneg.mpr (show x i ≤ c by linarith)) hzi]
    · rw [hy i, max_eq_left h]
      linarith only [show (x i - (x i - c))^2 + (x i - c - z i)^2 =
        (x i - z i)^2 + 2*c*(z i - (x i - c)) by ring]
  have h := sum_le_sum (s := univ) (fun i _ => hpoint i)
  simp only [sum_add_distrib, ← mul_sum, sum_sub_distrib, hys, hzs, sub_self, mul_zero,
    add_zero] at h
  simpa only [EuclideanSpace.dist_sq_eq, Real.dist_eq, sq_abs] using h

end EuclideanSpace
