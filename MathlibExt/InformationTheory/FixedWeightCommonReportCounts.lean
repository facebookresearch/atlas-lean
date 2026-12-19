/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# Common binary reports with a prescribed weight

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1.1, Definitions 5.2–5.4 and Proposition 5.5, pp. 133–134. Vadhan uses ordinary Hamming balls
on unrestricted received words. The four-cell count and constrained intersection here use closed
integer budgets and a fixed-weight output.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.FixedWeightCommonReportCounts
open Finset
variable {I : Type*} [Fintype I] [DecidableEq I]
private abbrev C := Bool × Bool

/-- **Parent-pair cell.** Partition a finite set of coordinates into four disjoint cells
according to the ordered pair of parent bits. A report is represented by its set of one
positions, so its restriction to a cell is an ordinary subset of coordinates.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1.1, Definitions 5.2–5.4 and Proposition 5.5, pp. 133–134. Vadhan measures coordinate
agreement with a received word. This four-cell partition uses two specified binary parents. -/
def cell (x y : I → Bool) (S : Finset I) (c : Bool × Bool) :=
  S.filter (fun i ↦ (x i,y i)=c)

/-- **Cell profile.** For each parent bit pair record the number of ones in that cell of
a report. Counts are bounded by the full block length, which gives a finite set of possible
profiles even when some of the four cells are empty.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1.1, Definitions 5.2–5.4 and Proposition 5.5, pp. 133–134. The source treats ordinary Hamming
balls. The report profile here also retains output weight information. -/
def profile (x y : I → Bool) (S : Finset I) (c : Bool × Bool) : Fin (Fintype.card I + 1) :=
  ⟨(cell x y S c).card,Nat.lt_succ_of_le (card_le_univ _)⟩

omit [DecidableEq I] in
/-- **Conditional profile multiplicity.** For finite binary words, any prescribed four
counts occur for a number of reports equal to the product of the four cell binomials. An
oversized count makes its factor zero. This is a raw count, not a probability under a
channel model.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1.1, Definitions 5.2–5.4 and Proposition 5.5, pp. 133–134. The book counts codewords in
Hamming balls. The profile-to-report bijection conditioning on both parents is derived here. -/
theorem multiplicity (x y : I → Bool) (h : (Bool × Bool) → Fin (Fintype.card I + 1)) :
    #{S : Finset I | profile x y S=h} = ∏ c,(cell x y univ c).card.choose (h c).val := by
  classical
  let U := fun c ↦ (cell x y univ c).powersetCard (h c).val
  have slice (f : C → Finset I) (hf : f ∈ Fintype.piFinset U) (c : C) :
      cell x y (univ.biUnion f) c=f c := by
    have sub k := (mem_powersetCard.mp (Fintype.mem_piFinset.mp hf k)).1
    ext i; simp only [cell,mem_filter,mem_biUnion,mem_univ,true_and]; constructor
    · rintro ⟨⟨k,hi⟩,eq⟩; have key := (mem_filter.mp (sub k hi)).2
      exact (key.symm.trans eq) ▸ hi
    · intro hi; exact ⟨⟨c,hi⟩,(mem_filter.mp (sub c hi)).2⟩
  rw [← show (Fintype.piFinset U).card=∏ c,(cell x y univ c).card.choose (h c).val by
    rw [Fintype.card_piFinset]; simp [U]]
  apply card_bij (fun S _ ↦ cell x y S)
  · intro S hs; have eq := (mem_filter.mp hs).2; apply Fintype.mem_piFinset.mpr; intro c
    refine mem_powersetCard.mpr ⟨?_,congrArg Fin.val (congrFun eq c)⟩
    intro i hi; exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2⟩
  · intro S _ T _ eq; ext i; have z := congrArg (fun f : C → Finset I ↦ i ∈ f (x i,y i)) eq
    simpa [cell] using z
  · intro f hf; refine ⟨univ.biUnion f,mem_filter.mpr ⟨mem_univ _,?_⟩,funext (slice f hf)⟩
    funext c; apply Fin.ext; change (cell x y _ c).card=_; rw [slice f hf]
    exact (mem_powersetCard.mp (Fintype.mem_piFinset.mp hf c)).2

/-- **Count reports of bounded distances and prescribed output weight.** For finite
binary parents and closed integer mismatch budgets, the exact intersection with a fixed
weight layer is the sum of binomial products over the feasible four-cell profiles. In a
cell whose parent bit is false the mismatches equal the chosen ones; for a true parent bit
they equal the unchosen positions. No independence between the two distance constraints
is assumed.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1.1, Definitions 5.2–5.4 and Proposition 5.5, pp. 133–134. Proposition 5.5 analyzes ordinary
distance-based ambiguity. The fixed-weight intersection formula for the joint cell constraints is
derived here. -/
theorem intersection (x y : I → Bool) (k a b : ℕ) :
    let n := fun c ↦ (cell x y univ c).card
    let cost := fun (f : Bool × Bool → Bool) (h : Bool × Bool → Fin (Fintype.card I+1)) ↦
      ∑ c, if f c then n c-(h c).val else (h c).val
    let feasible := fun h : Bool × Bool → Fin (Fintype.card I+1) ↦ (∑ c,(h c).val)=k ∧
      cost Prod.fst h ≤ a ∧ cost Prod.snd h ≤ b
    #{S : Finset I | S.card=k ∧ #{i | x i ≠ decide (i ∈ S)} ≤ a ∧ #{i | y i ≠ decide (i ∈ S)} ≤ b} =
      ∑ h with feasible h, ∏ c,(n c).choose (h c).val := by
  classical
  intro n cost feasible
  have wt S : S.card=∑ c : C,(profile x y S c).val :=
    card_eq_sum_card_fiberwise (fun i _ ↦ mem_univ (x i,y i))
  have dist (f : C → Bool) (S : Finset I) :
      #{i | f (x i,y i) ≠ decide (i ∈ S)}=cost f (profile x y S) := by
    rw [card_eq_sum_card_fiberwise (f := fun i ↦ (x i,y i)) (fun i _ ↦ mem_univ (x i,y i))]
    apply sum_congr rfl; intro c _
    have sub : cell x y S c ⊆ cell x y univ c := by
      intro i hi; exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2⟩
    by_cases bit : f c=true
    · simp only [bit,ite_true]; change _ = (cell x y univ c).card-(cell x y S c).card
      rw [← card_sdiff_of_subset sub]; congr 1; ext i
      by_cases e : (x i,y i)=c <;> simp [cell,e,bit]
    · have fb : f c=false := Bool.eq_false_of_not_eq_true bit
      simp only [fb,Bool.false_eq_true,ite_false]; congr 1; ext i
      by_cases e : (x i,y i)=c <;> simp [cell,e,fb]
  have eq S : (S.card=k ∧ #{i | x i ≠ decide (i ∈ S)} ≤ a ∧ #{i | y i ≠ decide (i ∈ S)} ≤ b) ↔
      feasible (profile x y S) := by rw [wt,dist Prod.fst,dist Prod.snd]
  let P := univ.filter (fun S : Finset I ↦ feasible (profile x y S))
  have changeSet : univ.filter (fun S : Finset I ↦ S.card=k ∧
      #{i | x i ≠ decide (i ∈ S)} ≤ a ∧ #{i | y i ≠ decide (i ∈ S)} ≤ b) = P := by
    ext S; simp only [P,mem_filter,mem_univ,true_and]; exact eq S
  rw [changeSet]
  have maps : Set.MapsTo (profile x y) ↑P ↑(univ.filter feasible) := by
    intro S hs; exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hs).2⟩
  rw [card_eq_sum_card_fiberwise maps]; apply sum_congr rfl; intro h hh
  have same : P.filter (fun S ↦ profile x y S=h) = univ.filter (fun S ↦ profile x y S=h) := by
    ext S; simp only [P,mem_filter,mem_univ,true_and]; exact and_iff_right_of_imp
      (fun e ↦ e.symm ▸ (mem_filter.mp hh).2)
  rw [same]; exact multiplicity x y h

end MathlibExt.InformationTheory.FixedWeightCommonReportCounts
