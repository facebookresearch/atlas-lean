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
The linear identity permits arbitrary real layer coefficients, including zero.

Source's version: for a cluster system $\mathcal C$, a nonempty set of nonempty subsets of a
nonempty finite set $X$, and every weighting $\omega : \mathcal C \to \mathbb R$, the fair
proportion index $x \mapsto \sum_{C \ni x} \omega(C)/|C|$ is the Shapley value of
$\sum_{C \in \mathcal C} \omega(C) g_C$, where $g_C$ is the game of the coalitions meeting $C$.
Here the layers form an indexed family, which may repeat a set; the proof is the same, from
additivity and the single-layer value `shapleyFormula_intersectionGame`.

Sources:
- V. Moulton, A. Spillner and K. Wicke, "Phylogenetic Diversity Indices from an Affine and
  Projective Viewpoint", Bulletin of Mathematical Biology 86 (2024), 103, Corollary 4.4.
- Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
  authors' 13 December 2016 edition, Theorem 12.3.5, p. 208, characterizes the Shapley value
  by the axioms and arrival formula. -/
theorem layers {I K : Type*} [Fintype I] [DecidableEq I] [Fintype K] (T : K → Finset I)
    (c : K → ℝ) (active : ∀ k, (T k).Nonempty) (i : I) :
    shapleyFormula (∑ k, c k • intersectionGame (T k)) i =
      ∑ k, if i ∈ T k then c k / (T k).card else 0 := by
  rw [map_sum]; simp only [Finset.sum_apply, LinearMap.map_smul, Pi.smul_apply, smul_eq_mul]
  apply sum_congr rfl; intro k _
  rw [shapleyFormula_intersectionGame (active k)]; split_ifs <;> ring

end MathlibExt.GameTheory.LayeredFacilityCharges
