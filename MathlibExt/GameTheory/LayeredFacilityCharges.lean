/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.IntersectionGames
import Mathlib.Tactic

/-! # Shapley charges for shared service layers -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.LayeredFacilityCharges

open Finset MathlibExt.GameTheory.ShapleyValue

/-- **Layer-by-layer pricing formula.** Given finitely many possibly overlapping nonempty
user sets $T_k$, the coalition cost is the sum of $c_k$ over the layers it activates. Its
Shapley charge to $i$ is the sum of $c_k/|T_k|$ over precisely the layers used by $i$.
For nested requirements this gives incremental pricing for the largest requirement in the
coalition. The linear identity permits arbitrary real layer coefficients, including zero.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Theorem 12.3.5, p. 208, characterizes Shapley
value by the axioms and arrival formula. The summed layer rule is derived here from the
single-layer value `shapleyFormula_intersectionGame`. -/
theorem layers {I K : Type*} [Fintype I] [DecidableEq I] [Fintype K] (T : K → Finset I)
    (c : K → ℝ) (active : ∀ k, (T k).Nonempty) (i : I) :
    shapleyFormula (∑ k, c k • intersectionGame (T k)) i =
      ∑ k, if i ∈ T k then c k / (T k).card else 0 := by
  rw [map_sum]; simp only [Finset.sum_apply, LinearMap.map_smul, Pi.smul_apply, smul_eq_mul]
  apply sum_congr rfl; intro k _
  rw [shapleyFormula_intersectionGame (active k)]; split_ifs <;> ring

end MathlibExt.GameTheory.LayeredFacilityCharges
