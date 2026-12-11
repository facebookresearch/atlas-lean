/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.MetricSpace.Pseudo.Pi

/-!
# A separately continuous quotient and its image near the origin

On a line of slope $m$ the quotient is constant away from the origin, with value
$m/(1+m^2)$. The slopes from $-1$ to $1$ already realize the whole range.
-/

public section

open Set Metric Topology

namespace Real

/-- **The product divided by the sum of squares on the real plane.**
The real function $Q$ on the plane takes the value $xy/(x^2+y^2)$ at $(x,y)\ne(0,0)$
and the value zero at the origin.

Source: Jiří Lebl, *Basic Analysis I*, v6.3, §7.5, Exercise 7.5.2, p. 293,
https://www.jirka.org/ra/. -/
@[expose] noncomputable def productOverSumSquares (p : ℝ × ℝ) : ℝ :=
  p.1 * p.2 / (p.1 ^ 2 + p.2 ^ 2)

/-- **Continuity of all axis-parallel sections of the plane quotient.**
For every fixed real $x$, the function $y\mapsto Q(x,y)$ is continuous on the real
line. For every fixed real $y$, the function $x\mapsto Q(x,y)$ is also continuous.

Source: Posed as an exercise in Jiří Lebl, *Basic Analysis I*, v6.3, §7.5,
Exercise 7.5.2(a), p. 293, https://www.jirka.org/ra/. -/
theorem continuous_productOverSumSquares_sections :
    (∀ x : ℝ, Continuous (fun y : ℝ ↦ productOverSumSquares (x, y))) ∧
      ∀ y : ℝ, Continuous (fun x : ℝ ↦ productOverSumSquares (x, y)) := by
  constructor
  · intro x
    by_cases hx : x = 0
    · simp [hx, productOverSumSquares, continuous_const]
    · apply Continuous.div (by fun_prop : Continuous (fun y : ℝ ↦ x * y)) (by fun_prop)
      intro y
      positivity
  · intro y
    by_cases hy : y = 0
    · simp [hy, productOverSumSquares, continuous_const]
    · apply Continuous.div (by fun_prop : Continuous (fun x : ℝ ↦ x * y)) (by fun_prop)
      intro x
      positivity

private theorem quotient_mem_interval (p : ℝ × ℝ) :
    productOverSumSquares p ∈ Icc (-(1 / 2 : ℝ)) (1 / 2) := by
  rcases p with ⟨x, y⟩
  change -(1 / 2 : ℝ) ≤ x * y / (x ^ 2 + y ^ 2) ∧ x * y / (x ^ 2 + y ^ 2) ≤ 1 / 2
  by_cases h : x ^ 2 + y ^ 2 = 0
  · simp [h]
  have hp : 0 < x ^ 2 + y ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm h)
  constructor
  · apply (le_div_iff₀ hp).mpr
    nlinarith [sq_nonneg (x + y)]
  · apply (div_le_iff₀ hp).mpr
    nlinarith [sq_nonneg (x - y)]

/-- **The full interval of quotient values occurs in every punctured ball.**
For each $r>0$, the image under $Q$ of the open ball of radius $r$ about the origin
in the real plane with the maximum metric, with its center removed, is exactly
$[-1/2,1/2]$.

Source: Noncontinuity is posed as an exercise in Jiří Lebl, *Basic Analysis I*, v6.3,
§7.5, Exercise 7.5.2(b), p. 293, https://www.jirka.org/ra/. The image of every
punctured ball, including its exact endpoints, is derived here. -/
theorem image_productOverSumSquares_punctured_ball (r : ℝ) (hr : 0 < r) :
    productOverSumSquares '' (ball (0, 0) r \ {(0, 0)}) = Icc (-(1 / 2 : ℝ)) (1 / 2) := by
  apply Subset.antisymm
  · rintro _ ⟨p, _, rfl⟩
    exact quotient_mem_interval p
  intro c hc
  let F (m : ℝ) := m / (1 + m ^ 2)
  have hF : Continuous F := by
    apply continuous_id.div (by fun_prop : Continuous (fun m : ℝ ↦ 1 + m ^ 2))
    intro m
    positivity
  have hmem : c ∈ Icc (F (-1)) (F 1) := by norm_num [F] at *; exact hc
  obtain ⟨m, hm, hmc⟩ := intermediate_value_Icc (by norm_num : (-1 : ℝ) ≤ 1) hF.continuousOn hmem
  let t := r / 2
  have ht : 0 < t := by dsimp [t]; positivity
  have hlt : t < r := by dsimp [t]; linarith
  refine ⟨(t, m * t), ⟨?_, ?_⟩, ?_⟩
  · simp only [mem_ball, Prod.dist_eq, Real.dist_eq, sub_zero, max_lt_iff, abs_mul, abs_of_pos ht]
    have ha : |m| ≤ 1 := abs_le.mpr hm
    exact ⟨hlt, lt_of_le_of_lt (by simpa using mul_le_mul_of_nonneg_right ha ht.le) hlt⟩
  · intro he
    exact ht.ne' (congrArg Prod.fst (show (t, m * t) = (0, 0) from he))
  · rw [← hmc]
    change t * (m * t) / (t ^ 2 + (m * t) ^ 2) = m / (1 + m ^ 2)
    have hd : t ^ 2 + (m * t) ^ 2 ≠ 0 := by positivity
    have hd' : 1 + m ^ 2 ≠ 0 := by positivity
    field_simp

/-- **Failure of continuity of the plane quotient.**
The function $Q:\mathbb R^2\to\mathbb R$ is not continuous.

Source: Posed as an exercise in Jiří Lebl, *Basic Analysis I*, v6.3, §7.5,
Exercise 7.5.2(b), p. 293, https://www.jirka.org/ra/. -/
theorem not_continuous_productOverSumSquares : ¬ Continuous productOverSumSquares := by
  intro h
  obtain ⟨δ, hδ, hbound⟩ := Metric.continuousAt_iff.mp
    (h.continuousAt (x := (0, 0))) (1 / 2) (by norm_num)
  have hmem : (1 / 2 : ℝ) ∈ productOverSumSquares '' (ball (0, 0) δ \ {(0, 0)}) := by
    rw [image_productOverSumSquares_punctured_ball δ hδ]
    norm_num
  obtain ⟨p, hp, he⟩ := hmem
  have hb := hbound (mem_ball.mp hp.1)
  rw [he] at hb
  norm_num [productOverSumSquares, Real.dist_eq] at hb

end Real
