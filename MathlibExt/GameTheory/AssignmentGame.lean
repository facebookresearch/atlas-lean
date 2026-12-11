/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.CombinatorialAuctionMatching
import MathlibExt.Analysis.Convex.LinearProgrammingFiniteIndices
import MathlibExt.Combinatorics.SquareAssignment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Transferable-utility assignment games with zero outside options -/

@[expose] public section

namespace MathlibExt.GameTheory.AssignmentGame

open Finset Matrix
open MathlibExt.GameTheory.MechanismDesign.CombinatorialAuction (IsMatching matchingWeight)
open MathlibExt.Combinatorics.SquareAssignment

variable {ι : Type*} [Fintype ι]

/-- **Outcome of a two-sided assignment game.** For equally many buyers and sellers with values
$v_{ij}$ and zero outside options, match at most one seller to each buyer and vice versa. A
matched pair splits its value between a nonnegative buyer utility and a nonnegative seller price;
every unmatched agent gets zero.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors’ version of 13 December 2016, Definition 17.5.1, p. 306, for the split and zero payments to
unmatched agents. The book assumes nonnegative values (§17.1, p. 299); the outcome predicate
is defined here for arbitrary real values, retaining nonnegative utilities and prices. -/
structure Outcome (v : ι → ι → ℝ) (M : ι → Finset ι) (u p : ι → ℝ) : Prop where
  matching : IsMatching M
  buyer_nonneg : ∀ i, 0 ≤ u i
  price_nonneg : ∀ j, 0 ≤ p j
  split : ∀ i j, j ∈ M i → u i + p j = v i j
  buyer_zero : ∀ i, M i = ∅ → u i = 0
  seller_zero : ∀ j, (∀ i, j ∉ M i) → p j = 0

-- No buyer–seller pair can improve on its total payoff.
def Stable (v : ι → ι → ℝ) (u p : ι → ℝ) : Prop := ∀ i j, v i j ≤ u i + p j

def Cover (v : ι → ι → ℝ) (u p : ι → ℝ) : Prop :=
  (∀ i, 0 ≤ u i) ∧ (∀ j, 0 ≤ p j) ∧ Stable v u p

def MinimumCover (v : ι → ι → ℝ) (u p : ι → ℝ) : Prop :=
  Cover v u p ∧ ∀ u' p', Cover v u' p' → ∑ i, u i + ∑ j, p j ≤ ∑ i, u' i + ∑ j, p' j

def MaximumMatching (v : ι → ι → ℝ) (M : ι → Finset ι) : Prop :=
  IsMatching M ∧ ∀ N, IsMatching N → matchingWeight v N ≤ matchingWeight v M

private theorem split_sum [DecidableEq ι] (M : ι → Finset ι) (hM : IsMatching M) (u p : ι → ℝ) :
    (∑ i, ∑ j ∈ M i, (u i + p j)) =
      (∑ i, if (M i).Nonempty then u i else 0) + ∑ j ∈ univ.biUnion M, p j := by
  rw [sum_biUnion (by simpa using hM.1)]
  simp only [sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro i _
  rcases (M i).eq_empty_or_nonempty with he | hn
  · simp [he]
  obtain ⟨j, hj⟩ := card_eq_one.mp ((hM.2 i).antisymm (Nat.succ_le_of_lt (card_pos.mpr hn)))
  simp [hj]

private theorem accounting {v : ι → ι → ℝ} {M : ι → Finset ι} {u p : ι → ℝ}
    (hM : IsMatching M) (hc : Cover v u p) : matchingWeight v M ≤ ∑ i, u i + ∑ j, p j ∧
    (matchingWeight v M = ∑ i, u i + ∑ j, p j → Outcome v M u p) := by
  classical
  let T := univ.biUnion M
  have edge i (j : ι) (_ : j ∈ M i) := hc.2.2 i j
  have row (i : ι) := sum_le_sum (edge i)
  have order := sum_le_sum (s := (univ : Finset ι)) (fun i _ => row i)
  have hu (i : ι) : (if (M i).Nonempty then u i else 0) ≤ u i := by split <;> simp [hc.1]
  have buyer := sum_le_sum (s := (univ : Finset ι)) (fun i _ => hu i)
  have hp (j : ι) : (if j ∈ T then p j else 0) ≤ p j := by split <;> simp [hc.2.1]
  have seller := sum_le_sum (s := (univ : Finset ι)) (fun j _ => hp j)
  have eqT : (∑ j ∈ T, p j) = ∑ j, if j ∈ T then p j else 0 := by rw [← sum_filter]; simp
  change (∑ i, ∑ j ∈ M i, v i j) ≤ _ at order
  have split := split_sum M hM u p
  change _ = _ + ∑ j ∈ T, p j at split
  rw [eqT] at split
  constructor
  · unfold matchingWeight; linarith
  intro he
  unfold matchingWeight at he
  have eqE := (sum_eq_sum_iff_of_le (s := univ) (fun i _ => row i)).mp (by linarith)
  have eqU := (sum_eq_sum_iff_of_le (s := univ) (fun i _ => hu i)).mp (by linarith)
  have eqP := (sum_eq_sum_iff_of_le (s := univ) (fun j _ => hp j)).mp (by linarith)
  refine ⟨hM, hc.1, hc.2.1, fun i j hj => ?_, fun i h => ?_, fun j h => ?_⟩
  · exact ((sum_eq_sum_iff_of_le (edge i)).mp (eqE i (mem_univ _)) j hj).symm
  · simpa [h] using (eqU i (mem_univ _)).symm
  · have hn : j ∉ T := by simpa [T] using h
    simpa [hn] using (eqP j (mem_univ _)).symm

private theorem Outcome.weight_eq {v : ι → ι → ℝ} {M : ι → Finset ι} {u p : ι → ℝ}
    (ho : Outcome v M u p) : matchingWeight v M = ∑ i, u i + ∑ j, p j := by
  classical
  change (∑ i, ∑ j ∈ M i, v i j) = _
  calc
    _ = ∑ i, ∑ j ∈ M i, (u i + p j) := sum_congr rfl fun i _ =>
      sum_congr rfl fun j hj => (ho.split i j hj).symm
    _ = _ := by
      rw [split_sum M ho.matching]
      congr 1
      · apply sum_congr rfl; intro i _; split_ifs with h
        · rfl
        · exact (ho.buyer_zero i (not_nonempty_iff_eq_empty.mp h)).symm
      · exact sum_subset (subset_univ _) fun j _ hj => ho.seller_zero j (by simpa using hj)

/-- **Stability and optimality in the assignment game.** Let finitely many buyers $i$ and
equally many sellers $j$ have values $v_{ij} \ge 0$, and let $(M, u, p)$ be an outcome: $M$
matches each buyer to at most one seller and each seller to at most one buyer, the utilities
$u_i$ and prices $p_j$ are nonnegative, $u_i + p_j = v_{ij}$ for every matched pair $(i, j)$, and
every unmatched agent gets zero. Then $v_{ij} \le u_i + p_j$ for every buyer $i$ and seller $j$
(the outcome is stable) if and only if $M$ has the largest total value $\sum_{(i, j) \in M} v_{ij}$
among all such matchings and $(u, p)$ is a minimum cover. Here a cover is a pair of nonnegative
vectors $(u', p')$ with $v_{ij} \le u'_i + p'_j$ for all $i$ and $j$, and a minimum cover is a
cover whose total $\sum_i u_i + \sum_j p_j$ is at most that of every cover. The equivalence for a
given outcome does not use the signs of the values.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors’ version of 13 December 2016, Proposition 17.5.2, p. 306, for nonnegative values and zero
outside options. The observation that the equivalence proof for a given outcome need not use
the sign of the values is ours; the theorem stated here retains the sign hypothesis. -/
theorem stable_iff {v : ι → ι → ℝ} (_hv : ∀ i j, 0 ≤ v i j) {M : ι → Finset ι} {u p : ι → ℝ}
    (ho : Outcome v M u p) :
    Stable v u p ↔ MaximumMatching v M ∧ MinimumCover v u p := by
  refine ⟨fun hs => ?_, fun h => h.2.1.2.2⟩
  have hc : Cover v u p := ⟨ho.buyer_nonneg, ho.price_nonneg, hs⟩
  exact ⟨⟨ho.matching, fun N hN => ho.weight_eq ▸ (accounting hN hc).1⟩,
    hc, fun _ _ hc' => ho.weight_eq ▸ (accounting ho.matching hc').1⟩

-- Complete any fractional partial matching to a doubly stochastic matrix by distributing
-- the row deficits proportionally among the column deficits.
private theorem fractional_bound (v X : Matrix ι ι ℝ) (hv : ∀ i j, 0 ≤ v i j)
    (hx : ∀ i j, 0 ≤ X i j) (hr : ∀ i, ∑ j, X i j ≤ 1) (hc : ∀ j, ∑ i, X i j ≤ 1) :
    ∃ N : ι → Finset ι, IsMatching N ∧ assignmentValue v X ≤ matchingWeight v N := by
  classical
  let r i := 1 - ∑ j, X i j
  let c j := 1 - ∑ i, X i j
  let D := ∑ i, r i
  have hr0 i : 0 ≤ r i := sub_nonneg.mpr (hr i)
  have hc0 j : 0 ≤ c j := sub_nonneg.mpr (hc j)
  have hD : ∑ j, c j = D := by simp [D, r, c, sum_sub_distrib, sum_comm]
  let Y : Matrix ι ι ℝ := fun i j => X i j + r i * c j / D
  have add0 i j : 0 ≤ r i * c j / D :=
    div_nonneg (mul_nonneg (hr0 _) (hc0 _)) (sum_nonneg fun i _ => hr0 i)
  have hY : Y ∈ doublyStochastic ℝ ι := by
    refine mem_doublyStochastic_iff_sum.mpr ⟨fun i j => add_nonneg (hx i j) (add0 i j), ?_, ?_⟩
    · intro i
      by_cases h : D = 0
      · have hi := (sum_eq_zero_iff_of_nonneg (fun k _ => hr0 k)).mp h i (mem_univ _)
        simpa [Y, h, r] using sub_eq_zero.mp hi |>.symm
      · simp only [Y, sum_add_distrib, ← sum_div, ← mul_sum, hD, mul_div_cancel_right₀ _ h, r]
        ring
    · intro j
      by_cases h : D = 0
      · have hj := (sum_eq_zero_iff_of_nonneg (fun k _ => hc0 k)).mp (hD.trans h) j (mem_univ _)
        simpa [Y, h, c] using sub_eq_zero.mp hj |>.symm
      · simp only [Y, sum_add_distrib, ← sum_div, ← sum_mul]
        change (∑ i, X i j) + D * c j / D = 1
        rw [mul_comm D, mul_div_cancel_right₀ _ h]; dsimp [c]; ring
  obtain ⟨σ, hσ⟩ := exists_perm_assignmentValue_le v hY
  refine ⟨fun i => {σ i}, ⟨fun i _ k _ h => by simpa using σ.injective.ne h, by simp⟩, ?_⟩
  apply le_trans (b := assignmentValue v Y)
  · exact sum_le_sum fun i _ => sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (add0 i j)) (hv i j)
  · simpa [matchingWeight, permValue] using hσ

private def incidence [DecidableEq ι] (a : ι ⊕ ι) (e : ι × ι) : ℝ :=
  Sum.elim (fun i => if i = e.1 then 1 else 0) (fun j => if j = e.2 then 1 else 0) a

/-- **Every maximum-weight matching supports a stable outcome.** For finitely many buyers and
equally many sellers with nonnegative real pair values and zero outside options, every matching
maximizing total value admits nonnegative buyer utilities and seller prices that split its matched
values, pay zero to unmatched agents, and cover the value of every possible pair.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
Proposition 17.5.2 (in particular), using Theorem 17.1.1. -/
theorem exists_stable_of_maximum {v : ι → ι → ℝ} (hv : ∀ i j, 0 ≤ v i j) {M : ι → Finset ι}
    (hM : MaximumMatching v M) : ∃ u p, Outcome v M u p ∧ Stable v u p := by
  classical
  let A : Matrix (ι ⊕ ι) (ι × ι) ℝ := incidence
  let w : ι × ι → ℝ := Function.uncurry v
  have row (x : ι × ι → ℝ) (i : ι) : (A *ᵥ x) (.inl i) = ∑ j, x (i, j) := by
    change (∑ e : ι × ι, incidence (.inl i) e * x e) = _
    rw [Fintype.sum_prod_type, sum_comm]
    simp [incidence, ite_mul]
  have col (x : ι × ι → ℝ) (j : ι) : (A *ᵥ x) (.inr j) = ∑ i, x (i, j) := by
    simp [A, incidence, mulVec, dotProduct, Fintype.sum_prod_type, ite_mul]
  have dual (y : ι ⊕ ι → ℝ) (i j : ι) : (Aᵀ *ᵥ y) (i, j) = y (.inl i) + y (.inr j) := by
    change (∑ z : ι ⊕ ι, incidence z (i, j) * y z) = _
    simp [Fintype.sum_sum_type, incidence, ite_mul]
  have bound (x : ι × ι → ℝ) (hx : ∀ e, 0 ≤ x e) (hAx : ∀ r, (A *ᵥ x) r ≤ 1) :
      w ⬝ᵥ x ≤ matchingWeight v M := by
    obtain ⟨N, hN, h⟩ := fractional_bound v (Function.curry x) hv (fun i j => hx (i,j))
      (fun i => row x i ▸ hAx (.inl i)) (fun j => col x j ▸ hAx (.inr j))
    simpa [assignmentValue, w, dotProduct, Fintype.sum_prod_type, Function.uncurry] using
      h.trans (hM.2 N hN)
  obtain ⟨x, y, hx, hAx, hy, hdual, he⟩ :=
    MathlibExt.Analysis.Convex.LPDuality.strong_linear_programming_duality_of_fintype A
      (fun _ => 1) w ⟨0, by simp, by simp⟩ ⟨_, bound⟩
  have hc : Cover v (y ∘ Sum.inl) (y ∘ Sum.inr) :=
    ⟨fun i => hy _, fun j => hy _, fun i j => dual y i j ▸ hdual (i,j)⟩
  refine ⟨_, _, (accounting hM.1 hc).2 ((accounting hM.1 hc).1.antisymm ?_), hc.2.2⟩
  have hle := bound x hx hAx
  rw [he] at hle
  simpa [dotProduct, Fintype.sum_sum_type, Function.comp_def] using hle

end MathlibExt.GameTheory.AssignmentGame
