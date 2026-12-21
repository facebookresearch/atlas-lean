/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Worst second moment of dependent inclusion tickets

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Computational Problem 2.23 and Algorithm 2.24, p. 24; §3.5.4, variance expansion, pp.
68–69. Vadhan controls averaging variance under independence conditions. The extremum here allows
arbitrary dependence while keeping the inclusion frequencies fixed.
-/

@[expose] public section
namespace MathlibExt.Probability.NestedTicketVarianceMaximum
open Finset
variable {I : Type*} [Fintype I] {n : ℕ}

/-- **Second-moment numerator of an inclusion design.** For each item give the tickets
on which it is included. Sum over tickets the squared total weight selected. Division by
the positive ticket count gives the second moment; no independence is assumed.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Computational Problem 2.23 and Algorithm 2.24, p. 24; §3.5.4, variance expansion, pp.
68–69. Vadhan analyzes averages of random observations. This statistic tracks the cost of
arbitrary dependence in an inclusion design. -/
noncomputable def moment (A : I → Finset (Fin n)) (w : I → ℝ) :=
  ∑ t : Fin n,(∑ i,if t ∈ A i then w i else 0)^2

/-- **Nested ticket sets of assigned sizes.** Give an item with quota $d$ exactly the
first $d$ tickets. Quotas are at most the ticket count. Since every pair of these initial
segments is nested, their intersection has the largest possible size for those marginals.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Computational Problem 2.23 and Algorithm 2.24, p. 24; §3.5.4, variance expansion, pp.
68–69. The book specifies independence conditions on samples. This intentionally dependent
construction is for finding a worst case at fixed marginal counts. -/
def initial (n d : ℕ) := (univ : Finset (Fin n)).filter (fun t ↦ t.val<d)

/-- **Sharp worst second moment and its equality cases.** For nonnegative item weights, comparing an
arbitrary uniform-ticket inclusion design with the nested one having its quotas gives an exact
deficit: for each ordered pair of the finitely many items, its weight product times the missing
intersection count. In particular the second moment of the arbitrary design is at most that of the
nested one, whose pairwise intersections all have the largest possible size $\min(|A_i|,|A_j|)$.
Equality holds just when every pair with positive weight product attains full possible overlap;
zero-weight items are irrelevant.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Computational Problem 2.23 and Algorithm 2.24, p. 24; §3.5.4, variance expansion, pp.
68–69. Vadhan derives a variance bound from pairwise independence. The sharp opposite extremum
with unrestricted dependence is derived here. -/
theorem maximum (A : I → Finset (Fin n)) (w : I → ℝ) (pos : ∀ i, 0 ≤ w i) :
    let B := fun i ↦ initial n (A i).card
    (∀ i,(B i).card=(A i).card) ∧
      moment B w-moment A w=
        (∑ i,∑ j,(w i*w j)*((min (A i).card (A j).card:ℕ)-(↑(A i ∩ A j).card:ℝ))) ∧
      moment A w ≤ moment B w ∧
      (moment B w=moment A w ↔ ∀ i j,0<w i → 0<w j →
        (A i ∩ A j).card=min (A i).card (A j).card) := by
  classical
  intro B
  have card d (le : d ≤ n) : (initial n d).card=d := by
    apply (card_bij (t := range d) (fun x _ ↦ x.val) ?_ ?_ ?_).trans (card_range d)
    · intro x h; exact mem_range.mpr (mem_filter.mp h).2
    · intro x _ y _ e; exact Fin.ext e
    · intro k hk; have h := mem_range.mp hk; exact ⟨⟨k,by omega⟩,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩
  have cap i : (A i).card ≤ n := by simpa using card_le_univ (A i)
  have cross i j : (B i ∩ B j).card=min (A i).card (A j).card := by
    rw [show B i ∩ B j=initial n (min (A i).card (A j).card) by ext t; simp [B,initial,lt_min_iff]]
    exact card _ ((min_le_left ..).trans (cap i))
  have expand (T : I → Finset (Fin n)) : moment T w=∑ i,∑ j,(w i*w j)*(T i ∩ T j).card := by
    unfold moment; simp_rw [sq,sum_mul,mul_sum]; rw [sum_comm]; apply sum_congr rfl; intro i _
    rw [sum_comm]; apply sum_congr rfl; intro j _
    have eq t : (if t ∈ T i then w i else 0)*(if t ∈ T j then w j else 0)=
        if t ∈ T i ∩ T j then w i*w j else 0 := by
          by_cases a : t ∈ T i <;> by_cases b : t ∈ T j <;> simp [a,b]
    simp_rw [eq,← sum_filter]; rw [filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,mul_comm]
  let delta := fun i j ↦ (w i*w j)*((min (A i).card (A j).card:ℕ)-(↑(A i ∩ A j).card:ℝ))
  have diff : moment B w-moment A w=∑ i,∑ j,delta i j := by
    rw [expand,expand]; dsimp [delta]; simp_rw [cross,mul_sub,sum_sub_distrib]
  have le i j : (A i ∩ A j).card ≤ min (A i).card (A j).card :=
    le_min (card_le_card inter_subset_left) (card_le_card inter_subset_right)
  have non i j : 0 ≤ delta i j := mul_nonneg (mul_nonneg (pos i) (pos j))
    (sub_nonneg.mpr (by exact_mod_cast le i j))
  have hle : moment A w ≤ moment B w := by
    rw [← sub_nonneg, diff]; exact sum_nonneg fun i _ ↦ sum_nonneg fun j _ ↦ non i j
  refine ⟨fun i ↦ card _ (cap i),diff,hle,⟨?_,?_⟩⟩
  · intro h i j hi hj; rw [h,sub_self] at diff
    have row := (sum_eq_zero_iff_of_nonneg (fun i _ ↦ sum_nonneg (fun j _ ↦ non i j))).mp
      diff.symm i (mem_univ _)
    have z := (sum_eq_zero_iff_of_nonneg (fun j _ ↦ non i j)).mp row j (mem_univ _)
    have eq := (mul_eq_zero.mp z).resolve_left (mul_pos hi hj).ne'
    exact_mod_cast (sub_eq_zero.mp eq).symm
  · intro eq; apply sub_eq_zero.mp; rw [diff]; apply sum_eq_zero; intro i _
    apply sum_eq_zero; intro j _
    by_cases hi : w i=0; · simp [delta,hi]
    by_cases hj : w j=0; · simp [delta,hj]
    simp [delta,eq i j (lt_of_le_of_ne (pos i) (Ne.symm hi)) (lt_of_le_of_ne (pos j) (Ne.symm hj))]

end MathlibExt.Probability.NestedTicketVarianceMaximum
