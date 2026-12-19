/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.ShapleyRandomOrder
public import MathlibExt.GameTheory.ShapleyValueAxioms
import Mathlib.Tactic

/-! # Joint pivot probabilities in the same random arrival order -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.PairedUnanimityMoments

open Finset MathlibExt.GameTheory.ShapleyValue

/-- **Mean over uniformly ordered players.** Sample one permutation of a finite population.
Average a statistic over all orders, using the same order for every layer of a cooperative
game. In particular, a product of marginal credits means that the two credits are evaluated
on one realized order, not on independent orders or on a random conditional mean.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Theorem 12.3.5, p. 208, averages arrival-order
marginals. The notation for arbitrary order statistics is defined here. -/
def avg {I : Type*} [Fintype I] [DecidableEq I] (f : (Fin (Fintype.card I) ≃ I) → ℝ) :=
  (∑ e, f e) / (Fintype.card I).factorial

private theorem mean {I : Type*} [Fintype I] [DecidableEq I] (T : Finset I) (i : I) (hi : i ∈ T) :
    avg (fun e => marginalVector (unanimity T) e i) = 1 / (T.card : ℝ) := by
  have m := shapleyFormula_eq_average_marginal (unanimity T) i
  rw [shapleyFormula_unanimity ⟨i, hi⟩, ite_eq_left hi] at m; exact m.symm

private theorem indicator {I : Type*} [Fintype I] [DecidableEq I] (T : Finset I) (i : I)
    (hi : i ∈ T) (e : Fin (Fintype.card I) ≃ I) : marginalVector (unanimity T) e i =
      if T ⊆ insert i (predecessors e i) then 1 else 0 := by
  classical
  have ne : T ≠ ∅ := (show T.Nonempty from ⟨i, hi⟩).ne_empty
  have no : ¬T ⊆ predecessors e i := fun h => notMem_predecessors_self e i (h hi)
  simp only [marginalVector, unanimity_charFun ne, Finset.coe_subset, ite_eq_right no, sub_zero]

/-- **Joint pivotality and covariance for two unanimity groups.** Fix a player belonging
to both nonempty groups $T,U$. In one random order, the product of its two marginal credits
is its unanimity credit for $T∪U$. The joint mean is $1/|T∪U|$ and the covariance is
$1/|T∪U|-1/(|T||U|)≥0$. This applies to coincident, nested or partially overlapping groups.
The single-player population is allowed.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, equation (12.2) and Theorem 12.3.5, p. 208, give
the marginal and its order average. The common-order joint moment is proved here. -/
theorem joint {I : Type*} [Fintype I] [DecidableEq I] (T U : Finset I) (i : I)
    (it : i ∈ T) (iu : i ∈ U) : let X := fun A e => marginalVector (unanimity A) e i
    (∀ e, X T e * X U e = X (T ∪ U) e) ∧ avg (fun e => X T e * X U e) = 1 / ((T ∪ U).card : ℝ) ∧
      0 ≤ avg (fun e => X T e * X U e) - avg (X T) * avg (X U) := by
  classical
  intro X; have un : i ∈ T ∪ U := mem_union_left _ it
  have id (e) : X T e * X U e = X (T ∪ U) e := by
    dsimp [X]; rw [indicator T i it, indicator U i iu, indicator _ i un]
    simp only [union_subset_iff]; split_ifs <;> grind
  have both : avg (fun e => X T e * X U e) = 1 / ((T ∪ U).card : ℝ) := by
    simp_rw [id]; exact mean _ _ un
  refine ⟨id, both, ?_⟩; rw [both]; dsimp only [X]; rw [mean _ _ it, mean _ _ iu, div_mul_div_comm]
  have ht : 1 ≤ T.card := card_pos.mpr ⟨i, it⟩; have hu : 1 ≤ U.card := card_pos.mpr ⟨i, iu⟩
  have meet : 1 ≤ (T ∩ U).card := card_pos.mpr ⟨i, mem_inter.mpr ⟨it, iu⟩⟩
  have bound : (T ∪ U).card ≤ T.card * U.card := by
    have s := card_union_add_card_inter T U
    nlinarith [Nat.sub_add_cancel ht, Nat.sub_add_cancel hu,
      Nat.zero_le ((T.card - 1) * (U.card - 1))]
  simp only [one_mul]; apply sub_nonneg.mpr; apply one_div_le_one_div_of_le
  · exact_mod_cast (card_pos.mpr ⟨i, un⟩ : 0 < (T ∪ U).card)
  · exact_mod_cast bound

/-- **Second moment of a weighted portfolio of unanimity credits.** For a fixed member of
all groups, take its realized sum of marginal credits with real layer coefficients $c_j$.
The uniform-order second moment is the double sum of $c_jc_k/|T_j∪T_k|$ over ordered pairs.
Coefficients may be signed. The formula depends on overlap, not just the individual group
sizes, and does not assume the layer contributions are independent.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Theorem 12.3.5, p. 208, gives mean random-order
credit. The portfolio's realized second moment is proved here. -/
theorem portfolio {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] (T : J → Finset I)
    (i : I) (c : J → ℝ) (member : ∀ j, i ∈ T j) :
    avg (fun e => (∑ j, c j * marginalVector (unanimity (T j)) e i) ^ 2) =
      ∑ j,∑ k, c j * c k / ((T j ∪ T k).card : ℝ) := by
  let X := fun j e => marginalVector (unanimity (T j)) e i
  have arr (e : Fin (Fintype.card I) ≃ I) : (∑ j, c j * X j e) ^ 2 =
      ∑ j,∑ k, (c j * c k) * (X j e * X k e) := by
    rw [sq, sum_mul_sum]; apply sum_congr rfl; intro j _; apply sum_congr rfl; intro k _; ring
  change avg (fun e => (∑ j, c j * X j e) ^ 2) = _; dsimp [avg]; simp_rw [arr]
  rw [sum_comm]; simp_rw [sum_div]; apply sum_congr rfl; intro j _
  rw [sum_comm]; apply sum_congr rfl; intro k _
  rw [← sum_div,← mul_sum]; have m := (joint (T j) (T k) i (member j) (member k)).2.1
  change (∑ e, X j e * X k e) / (Fintype.card I).factorial = _ at m
  rw [mul_div_assoc, m]; ring

end MathlibExt.GameTheory.PairedUnanimityMoments
