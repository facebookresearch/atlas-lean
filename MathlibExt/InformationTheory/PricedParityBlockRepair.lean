/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Minimum-price correction of disjoint parity blocks

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.5, Problem 5.5, pp. 161–162. Vadhan asks about decoding codes defined by parity checks on an
expanding graph. This exact soft-cost optimization is for disjoint checks, not overlapping LDPC
neighborhoods.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.PricedParityBlockRepair
open Finset
variable {I J : Type*} [DecidableEq I] [Fintype J] [DecidableEq J]

/-- **Legal changes for a parity syndrome.** Work block by block with disjoint groups
of binary coordinates. An odd number of flips is required exactly at a failed check. The
coordinate type can be shared between blocks by treating occurrences as separately tagged;
no coupled edit is allowed across blocks.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.5, Problem 5.5, pp. 161–162. Vadhan asks about binary parity checks. These finite families
specialize to independently editable parity blocks. -/
def legal (S : J → Finset I) (failed : J → Bool) (D : J → Finset I) :=
  ∀ j,D j ⊆ S j ∧ (D j).card%2=if failed j then 1 else 0

/-- **Exact soft-cost optimum and tie multiplicity.** Assume strictly positive prices
in finite, nonempty blocks and choose a cheapest witness per block.
The empty edit is the only optimum
for a satisfied check. For a failed check, flip any one cheapest coordinate: positivity
rules out all larger sets at the same cost. The total optimum is the sum of these prices
across failed checks. All optima form independent local choices counted by a product.
This is a radius for disjoint constraints, not an iterative decoding guarantee.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.5, Problem 5.5, pp. 161–162. The LDPC exercise asks about expansion and correction. The
minimum-price lists here follow from the disjoint block structure alone. -/
theorem optimum (S : J → Finset I) (f : J → Bool) (w : J → I → ℝ) (v : J → I)
    (hv : ∀ j, v j ∈ S j) (pos : ∀ j i, i ∈ S j → 0 < w j i)
    (cheap : ∀ j i, i ∈ S j → w j (v j) ≤ w j i) :
    let C := fun j ↦ (S j).filter (fun i ↦ w j i=w j (v j))
    let opts := fun j ↦ if f j then (C j).image (fun i ↦ {i}) else {∅}
    (∀ D,legal S f D → (∑ j,if f j then w j (v j) else 0) ≤ ∑ j,∑ i ∈ D j,w j i) ∧
      (∀ D,legal S f D → ((∑ j,∑ i ∈ D j,w j i)=(∑ j,if f j then w j (v j) else 0) ↔
        D ∈ Fintype.piFinset opts)) ∧
      (Fintype.piFinset opts).card=(∏ j,if f j then (C j).card else 1) ∧
      ∃ D, legal S f D ∧ D ∈ Fintype.piFinset opts := by
  classical
  intro C opts
  have localOpt (j : J) (D : Finset I) (sub : D ⊆ S j) (par : D.card%2=if f j then 1 else 0) :
      (if f j then w j (v j) else 0) ≤ ∑ i ∈ D,w j i ∧
        ((∑ i ∈ D,w j i)=(if f j then w j (v j) else 0) ↔ D ∈ opts j) := by
    have positive i (hi : i ∈ D) := pos j i (sub hi)
    cases h : f j with
    | false =>
      simp only [opts,h,Bool.false_eq_true,ite_false,mem_singleton]; constructor
      · exact sum_nonneg fun i hi ↦ (positive i hi).le
      · constructor
        · intro e; by_contra ne; exact (sum_pos positive (nonempty_iff_ne_empty.mpr ne)).ne' e
        · rintro rfl; simp
    | true =>
      have ne : D.Nonempty := by by_contra! z; simp [z,h] at par
      obtain ⟨i,hi⟩ := ne; have le := single_le_sum (fun k hk ↦ (positive k hk).le) hi
      simp only [opts,h,ite_true,mem_image]; refine ⟨(cheap j i (sub hi)).trans le,⟨?_,?_⟩⟩
      · intro eq; have wi : w j i=w j (v j) := le_antisymm (le.trans_eq eq) (cheap j i (sub hi))
        have z := sum_erase_add D (w j) hi
        have emp : D.erase i=∅ := by
          by_contra no
          have gt := sum_pos (fun k hk ↦ positive k (mem_of_mem_erase hk))
            (nonempty_iff_ne_empty.mpr no); linarith
        exact ⟨i,mem_filter.mpr ⟨sub hi,wi⟩,by rw [← insert_erase hi,emp]; simp⟩
      · rintro ⟨k,hk,rfl⟩; simpa using (mem_filter.mp hk).2
  have loc D (h : legal S f D) j := localOpt j (D j) (h j).1 (h j).2
  refine ⟨fun D h ↦ sum_le_sum (fun j _ ↦ (loc D h j).1),?_,?_,?_⟩
  · intro D h; rw [Fintype.mem_piFinset]; constructor
    · intro eq j
      have zero : (∑ i,((∑ t ∈ D i,w i t)-(if f i then w i (v i) else 0)))=0 := by
        rw [sum_sub_distrib,eq,sub_self]
      have x := (sum_eq_zero_iff_of_nonneg (fun i _ ↦ sub_nonneg.mpr (loc D h i).1)).mp
        zero j (mem_univ _)
      exact (loc D h j).2.mp (sub_eq_zero.mp x)
    · intro m; exact sum_congr rfl fun j _ ↦ (loc D h j).2.mpr (m j)
  · rw [Fintype.card_piFinset]; apply prod_congr rfl; intro j _
    have inj : Function.Injective (fun i : I ↦ ({i}:Finset I)) := by intro a b e; simpa using e
    cases h : f j <;> simp [opts,h,card_image_of_injective _ inj]
  · refine ⟨fun j ↦ if f j then {v j} else ∅,?_,?_⟩
    · intro j; cases h : f j <;> simp [h,hv]
    · apply Fintype.mem_piFinset.mpr; intro j; cases h : f j <;> simp [opts,h,C,hv]

end MathlibExt.InformationTheory.PricedParityBlockRepair
