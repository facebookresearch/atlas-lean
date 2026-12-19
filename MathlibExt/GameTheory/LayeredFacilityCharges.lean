/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.ShapleyValueAxioms
import Mathlib.Tactic

/-! # Shapley charges for shared service layers -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.LayeredFacilityCharges

open Finset MathlibExt.GameTheory.ShapleyValue

/-- **Activation cost of one service layer.** A fixed set $T$ of users requires the layer.
Its unit cost is incurred by a coalition if at least one of those users belongs to it.
All other users make zero marginal contribution. This is the game of a shared requirement,
not a unanimity game requiring all the users to be present.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Theorem 12.3.5, p. 208, gives the random-arrival
formula for Shapley value. The activation cost game to which it applies is defined here. -/
def activation {I : Type*} (T : Finset I) : CoopGame I := by
  classical
  exact ⟨fun S => if ∃ j ∈ T, j ∈ S then 1 else 0, by simp⟩

/-- **The single-layer charge is split only among users.** If a nonempty finite set of users
triggers cost one, its Shapley charge is $1/|T|$ at every user and zero elsewhere in the
finite population. This holds irrespective of the number of nonusers. A null user must not
be counted in the divisor even when the grand coalition contains everybody.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Theorem 12.3.5 and Remark 12.3.6, p. 208, give
Shapley value in terms of marginal contributions. This layer charge is proved here. -/
theorem single_layer {I : Type*} [Fintype I] [DecidableEq I] (T : Finset I) (ne : T.Nonempty)
    (i : I) : shapleyFormula (activation T) i = if i ∈ T then 1 / (T.card : ℝ) else 0 := by
  classical
  let G := activation T
  have outside (k : I) (hk : k ∉ T) : shapleyFormula G k = 0 := by
    apply shapleyFormula_satisfiesNullPlayerAxiom; intro S _; dsimp [G, activation]
    have eq : (∃ j ∈ T, j ∈ insert k S) ↔ ∃ j ∈ T, j ∈ S := by
      constructor
      · rintro ⟨j, hj, e|e⟩
        · exact False.elim (hk (e ▸ hj))
        · exact ⟨j, hj, e⟩
      · rintro ⟨j, hj, js⟩; exact ⟨j, hj, Set.mem_insert_of_mem _ js⟩
    simp only [eq]
  have same (a b : I) (aa : a ∈ T) (bb : b ∈ T) : shapleyFormula G a = shapleyFormula G b := by
    apply shapleyFormula_eq_of_areInterchangeable; intro S _ _
    have one (u : I) (hu : u ∈ T) : G.charFun (insert u S) = 1 := by
      dsimp [G, activation]; exact ite_eq_left ⟨u, hu, Set.mem_insert ..⟩
    rw [one a aa, one b bb]
  by_cases mem : i ∈ T
  · rw [ite_eq_left mem]; have eff := shapleyFormula_isEfficient G
    have eq (j : I) : shapleyFormula G j = if j ∈ T then shapleyFormula G i else 0 := by
      by_cases m : j ∈ T
      · rw [ite_eq_left m]; exact same j i m mem
      · rw [ite_eq_right m]; exact outside j m
    have gval : G.charFun Set.univ = 1 := by
      obtain ⟨j, hj⟩ := ne; dsimp [G, activation]; exact ite_eq_left ⟨j, hj, Set.mem_univ _⟩
    rw [gval] at eff; conv at eff => lhs; arg 2; intro j; rw [eq j]
    rw [← sum_filter] at eff; simp at eff
    apply (eq_div_iff (Nat.cast_ne_zero.mpr ne.card_pos.ne')).2; linarith
  · rw [ite_eq_right mem]; exact outside i mem

/-- **Layer-by-layer pricing formula.** Given finitely many possibly overlapping nonempty
user sets $T_k$, the coalition cost is the sum of $c_k$ over the layers it activates. Its
Shapley charge to $i$ is the sum of $c_k/|T_k|$ over precisely the layers used by $i$.
For nested requirements this gives incremental pricing for the largest requirement in the
coalition. The linear identity permits arbitrary real layer coefficients, including zero.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Theorem 12.3.5, p. 208, characterizes Shapley
value by the axioms and arrival formula. The summed activation-layer rule is derived here. -/
theorem layers {I K : Type*} [Fintype I] [DecidableEq I] [Fintype K] (T : K → Finset I)
    (c : K → ℝ) (active : ∀ k, (T k).Nonempty) (i : I) :
    shapleyFormula (∑ k, c k • activation (T k)) i =
      ∑ k, if i ∈ T k then c k / (T k).card else 0 := by
  rw [map_sum]; simp only [Finset.sum_apply, LinearMap.map_smul, Pi.smul_apply, smul_eq_mul]
  apply sum_congr rfl; intro k _; rw [single_layer (T k) (active k)]; split_ifs <;> ring

end MathlibExt.GameTheory.LayeredFacilityCharges
