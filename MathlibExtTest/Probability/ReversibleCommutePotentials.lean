/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.ReversibleCommutePotentials
import Mathlib.Tactic

/-! # Series path with unequal conductances and a holding loop

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012, Theorem 2.49 p. 35 and Problem 2.9(4) pp. 43–44 supply hitting and
energy context. These exact weighted first moments and the loop-count convention are tested here. -/

open Matrix Finset MathlibExt.Probability.ReversibleCommute EndpointMapMultigraph

private def C : Matrix (Fin 3) (Fin 3) ℝ := !![3, 2, 0; 2, 0, 1; 0, 1, 0]
private lemma net : Network C := by
  refine ⟨?_, fun i j ↦ ?_, fun i ↦ ?_, fun i j ↦ ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> rfl
  · fin_cases i <;> fin_cases j <;> norm_num [C, Matrix.of_apply]
  · fin_cases i <;> norm_num [C, Fin.sum_univ_three]
  · apply Relation.ReflTransGen.trans (b := (1 : Fin 3))
    · fin_cases i <;> first | exact .refl | apply Relation.ReflTransGen.single; norm_num [C]
    · fin_cases j <;> first | exact .refl | apply Relation.ReflTransGen.single; norm_num [C]

private lemma outward : hit C 0 2 = 21 / 2 := by
  let f : Fin 3 → ℝ := ![21 / 2, 8, 0]
  have e := (hitting_potential C net 2).2 f (by simp [f]) (by
    intro i hi; fin_cases i <;> norm_num [C, f, walk, mulVec, dotProduct, Fin.sum_univ_three] at *)
  exact (congrFun e 0).symm

private lemma inward : hit C 2 0 = 3 := by
  let f : Fin 3 → ℝ := ![0, 2, 3]
  have e := (hitting_potential C net 0).2 f (by simp [f]) (by
    intro i hi; fin_cases i <;> norm_num [C, f, walk, mulVec, dotProduct, Fin.sum_univ_three] at *)
  exact (congrFun e 2).symm

-- Volume 9 counts the loop once; the two series edge resistances are 1/2 and 1.
example : effectiveResistance Prod.fst Prod.snd (fun e : Fin 3 × Fin 3 ↦ C e.1 e.2 / 2) 0 2 =
    1 / 2 + 1 := by
  have e := commute C net 0 2
  rw [outward, inward] at e
  have vol : (∑ x, ∑ y, C x y) = 9 := by norm_num [C, Fin.sum_univ_three]
  rw [vol] at e; linarith

-- The canonical survival-sum hitting time agrees with `hit`.
example : Matrix.expectedHittingTime (walk C) {2} 0 = ENNReal.ofReal (21 / 2) := by
  rw [(expectedHittingTime_walk C net 2 0).2, outward]

-- Coincident endpoints: zero hitting time.
example : hit C 1 1 = 0 := (first_visit C net 1).2.1

-- The grounded unit-current voltage `(3/2, 1, 0)`, checked directly, gives the outward mean.
example : hit C 0 2 = 21 / 2 := by
  let v : Fin 3 → ℝ := ![3 / 2, 1, 0]
  have hv : laplacian Prod.fst Prod.snd (fun e : Fin 3 × Fin 3 ↦ C e.1 e.2 / 2) *ᵥ v =
      Pi.single 0 1 - Pi.single 2 1 := by
    funext i
    fin_cases i <;> simp [laplacian_mulVec_apply, weightedDegree, neighbourSum,
      Fintype.sum_prod_type, Fin.sum_univ_three, C, v] <;> norm_num
  rw [voltage C net 0 2 v (by simp [v]) hv]
  norm_num [C, v, Fin.sum_univ_three]
