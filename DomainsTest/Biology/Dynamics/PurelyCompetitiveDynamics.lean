/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Dynamics.PurelyCompetitiveDynamics
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Tests for the purely competitive dynamics of three-strategy games

Two payoff matrices with positive entries and unequal opposite entries, so that both hypotheses
of the main theorem hold:

* Veller and Rajpaul's example `[[2, 6, 7], [4, 8, 8], [3, 2, 5]]`, in which type `0` is
  dominant (`ũ_01 = 3/5`, `ũ_02 = 7/10`) although strategy `0` is strictly dominated in the
  static game. Its pure state `e_0` is evolutionarily stable and the others are not; the
  uniform state is attracted to `e_0`; and the state `(0, 1/2, 1/2)`, which is no fixed point,
  is not, so a dominant pure state does not attract every state other than the other fixed
  points.
* A cyclic matrix `[[1, 3, 2], [1, 1, 3], [3, 1, 1]]` (`ũ_01 = 3/4`, `ũ_12 = 3/4`, `ũ_02 = 2/5`)
  with no dominant type. Its fixed point `(5/12, 1/6, 5/12)` is checked by hand; by the theorem it
  is the only fixed point of the simplex other than the pure states, and it is unstable.
-/

open Filter
open scoped Topology

namespace DomainsTest.Biology.Dynamics.PurelyCompetitiveDynamics

open Domains.Biology.Dynamics.PurelyCompetitive MathlibExt.Dynamics.FixedPointStability

/-! ### A dominant type -/

-- Veller and Rajpaul's example.
private def Udom : Matrix (Fin 3) (Fin 3) ℝ := !![2, 6, 7; 4, 8, 8; 3, 2, 5]

private theorem Udom_pos : ∀ i j, 0 < Udom i j := by
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [Udom]

private theorem Udom_ne : ∀ i j, i ≠ j → Udom i j ≠ Udom j i := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | norm_num [Udom]

example : normalizedPayoff Udom 0 1 = 3 / 5 ∧ normalizedPayoff Udom 0 2 = 7 / 10 ∧
    normalizedPayoff Udom 1 2 = 4 / 5 := by
  norm_num [normalizedPayoff_apply, Udom]

-- In the static game, strategy `1` strictly dominates strategy `0`.
example : ∀ j, Udom 0 j < Udom 1 j := by
  intro j
  fin_cases j <;> norm_num [Udom]

private theorem Udom_isDominant : IsDominant Udom 0 := by
  intro j hj
  fin_cases j
  · exact absurd rfl hj
  · norm_num [normalizedPayoff_apply, Udom]
  · norm_num [normalizedPayoff_apply, Udom]

-- The pure state of the dominant type is evolutionarily stable, and the other two are not.
example : IsLocallyAttractingOn (competitiveMap Udom) simplex (EuclideanSpace.single 0 1) ∧
    ¬ IsLocallyAttractingOn (competitiveMap Udom) simplex (EuclideanSpace.single 1 1) ∧
    ¬ IsLocallyAttractingOn (competitiveMap Udom) simplex (EuclideanSpace.single 2 1) := by
  have h := (fixedPoints_dominance_instability Udom_pos Udom_ne).2.1
  refine ⟨(h 0).2.1.2 Udom_isDominant, fun h1 => ?_, fun h2 => ?_⟩
  · have hd := (h 1).2.1.1 h1 0 (by decide)
    norm_num [normalizedPayoff_apply, Udom] at hd
  · have hd := (h 2).2.1.1 h2 0 (by decide)
    norm_num [normalizedPayoff_apply, Udom] at hd

-- The uniform state is attracted to `e_0`.
example : Tendsto (fun n => (competitiveMap Udom)^[n] (WithLp.toLp 2 ![1 / 3, 1 / 3, 1 / 3]))
    atTop (𝓝 (EuclideanSpace.single 0 1)) := by
  have h := ((fixedPoints_dominance_instability Udom_pos Udom_ne).2.1 0).2.2 Udom_isDominant
  refine (h.2 _ ⟨fun i => ?_, ?_⟩).2 (by norm_num)
  · fin_cases i <;> norm_num
  · simp [Fin.sum_univ_three]
    norm_num

-- The state `(0, 1/2, 1/2)` is no fixed point, and its orbit does not converge to `e_0`.
example : ¬ Function.IsFixedPt (competitiveMap Udom) (WithLp.toLp 2 ![0, 1 / 2, 1 / 2]) ∧
    ¬ Tendsto (fun n => (competitiveMap Udom)^[n] (WithLp.toLp 2 ![0, 1 / 2, 1 / 2])) atTop
      (𝓝 (EuclideanSpace.single 0 1)) := by
  have h := ((fixedPoints_dominance_instability Udom_pos Udom_ne).2.1 0).2.2 Udom_isDominant
  have hS : (WithLp.toLp 2 ![0, 1 / 2, 1 / 2] : EuclideanSpace ℝ (Fin 3)) ∈ simplex := by
    refine ⟨fun i => ?_, ?_⟩
    · fin_cases i <;> norm_num
    · simp [Fin.sum_univ_three]
      norm_num
  refine ⟨fun hfix => ?_, fun ht => ?_⟩
  · obtain ⟨j, hj⟩ := (h.1 _ hS).1 hfix
    have h1 := congrArg (fun q : EuclideanSpace ℝ (Fin 3) => q 1) hj
    fin_cases j <;> norm_num [PiLp.single_apply] at h1
  · have := (h.2 _ hS).1 ht
    norm_num at this

/-! ### No dominant type -/

-- A cyclic game: type `0` beats `1`, `1` beats `2`, `2` beats `0`.
private def Ucyc : Matrix (Fin 3) (Fin 3) ℝ := !![1, 3, 2; 1, 1, 3; 3, 1, 1]

private theorem Ucyc_pos : ∀ i j, 0 < Ucyc i j := by
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [Ucyc]

private theorem Ucyc_ne : ∀ i j, i ≠ j → Ucyc i j ≠ Ucyc j i := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | norm_num [Ucyc]

private theorem Ucyc_not_isDominant : ∀ i, ¬ IsDominant Ucyc i := by
  intro i hd
  fin_cases i
  · have := hd 2 (by decide)
    norm_num [normalizedPayoff_apply, Ucyc] at this
  · have := hd 0 (by decide)
    norm_num [normalizedPayoff_apply, Ucyc] at this
  · have := hd 1 (by decide)
    norm_num [normalizedPayoff_apply, Ucyc] at this

-- The interior fixed point, checked by hand.
private theorem Ucyc_isFixedPt :
    Function.IsFixedPt (competitiveMap Ucyc) (WithLp.toLp 2 ![5 / 12, 1 / 6, 5 / 12]) := by
  ext i
  fin_cases i <;>
    norm_num [competitiveMap_apply, Fin.sum_univ_three, normalizedPayoff_apply, Ucyc]

private theorem Ucyc_point_mem :
    (WithLp.toLp 2 ![5 / 12, 1 / 6, 5 / 12] : EuclideanSpace ℝ (Fin 3)) ∈ simplex := by
  refine ⟨fun i => ?_, ?_⟩
  · fin_cases i <;> norm_num
  · simp [Fin.sum_univ_three]
    norm_num

private theorem Ucyc_point_pos :
    ∀ i, 0 < (WithLp.toLp 2 ![5 / 12, 1 / 6, 5 / 12] : EuclideanSpace ℝ (Fin 3)) i := by
  intro i
  fin_cases i <;> norm_num

-- It is the only fixed point of the simplex other than the pure states, and it is unstable.
example : (∀ p ∈ simplex, (∀ i, p ≠ EuclideanSpace.single i 1) →
      Function.IsFixedPt (competitiveMap Ucyc) p → p = WithLp.toLp 2 ![5 / 12, 1 / 6, 5 / 12]) ∧
    ∀ ε > 0, ∃ q ∈ simplex, dist q (WithLp.toLp 2 ![5 / 12, 1 / 6, 5 / 12]) < ε ∧
      ¬ Tendsto (fun n => (competitiveMap Ucyc)^[n] q) atTop
        (𝓝 (WithLp.toLp 2 ![5 / 12, 1 / 6, 5 / 12])) := by
  obtain ⟨-, -, h3, h4⟩ := fixedPoints_dominance_instability Ucyc_pos Ucyc_ne
  obtain ⟨⟨p, -, huniq⟩, -⟩ := h3 Ucyc_not_isDominant
  have hnp : ∀ i, (WithLp.toLp 2 ![5 / 12, 1 / 6, 5 / 12] : EuclideanSpace ℝ (Fin 3)) ≠
      EuclideanSpace.single i 1 := by
    intro i h
    have h1 := congrArg (fun q : EuclideanSpace ℝ (Fin 3) => q 1) h
    fin_cases i <;> norm_num [PiLp.single_apply] at h1
  have hp := huniq _ ⟨Ucyc_point_mem, hnp, Ucyc_isFixedPt⟩
  refine ⟨fun q hq hnq hfix => (huniq q ⟨hq, hnq, hfix⟩).trans hp.symm, ?_⟩
  exact h4 _ Ucyc_point_mem Ucyc_point_pos Ucyc_isFixedPt

end DomainsTest.Biology.Dynamics.PurelyCompetitiveDynamics
