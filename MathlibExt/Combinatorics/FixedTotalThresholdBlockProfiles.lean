/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic

/-!
# Attainable threshold-block profiles with a fixed total

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, majority amplification, pp. 22–23; §3.6, Problem 3.6(4), pp. 75–76. Vadhan discusses
repeated votes and amplified estimation. The fixed-total combinatorial feasibility result for
threshold blocks is proved here.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.FixedTotalThresholdBlockProfiles
open Finset
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- **Passing blocks.** Each block has a fixed number of labelled slots. Its
nominal threshold is compared to the number of marked slots, including equality.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, majority amplification, pp. 22–23; §3.6, Problem 3.6(4), pp. 75–76. Vadhan analyzes
majority amplification by repetitions. The fixed-total block profile is the readout considered
here. -/
def passing (c t : I → ℕ) (a : ∀ i, Finset (Fin (c i))) := univ.filter (fun i ↦ t i≤(a i).card)

omit [Fintype I] [DecidableEq I] in
private theorem fill (S : Finset I) (h : I → ℕ) (m : ℕ) (room : m ≤ ∑ i ∈ S, h i) :
    ∃ f : I → ℕ,(∀ i ∈ S,f i≤h i) ∧ (∑ i ∈ S,f i)=m := by
  classical
  induction S using Finset.induction_on generalizing m with
  | empty => exact ⟨fun _ ↦ 0,by simp,by simp at room; simp [room]⟩
  | @insert i S ni ih =>
    rw [sum_insert ni] at room; let v := min m (h i)
    obtain ⟨g,gb,gs⟩ := ih (m-v) (by dsimp [v]; omega)
    let f := fun j ↦ if j=i then v else g j
    refine ⟨f,?_,?_⟩
    · intro j hj; rcases mem_insert.mp hj with eq|ins
      · subst j; simp [f,v]
      · simp [f,ne_of_mem_of_not_mem ins ni,gb j ins]
    · rw [sum_insert ni]; have eq : (∑ j ∈ S,f j)=m-v := by
        rw [← gs]; exact sum_congr rfl (fun j hj ↦ ite_eq_right (ne_of_mem_of_not_mem hj ni))
      rw [eq]; simp [f,v]

/-- **All local verdicts attainable at fixed total.** Give each block a positive
threshold no larger than its capacity. A specified passing set is realized at a given
total number of successes exactly between its least compulsory total and its greatest
permitted total, inclusive. For equal capacities and equal thresholds, a prescribed
number of passing blocks is possible exactly when it fits the number of blocks and the
two stated count inequalities. The criterion concerns arbitrary placements, not an
independence hypothesis or a particular distribution on arrangements.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, majority amplification, pp. 22–23; §3.6, Problem 3.6(4), pp. 75–76. Vadhan uses majority
tests and asks about repeated amplification. The exact finite total-versus-profile feasibility
envelope is proved here. -/
theorem realize (c t : I → ℕ) (positive : ∀ i, 0 < t i) (valid : ∀ i, t i ≤ c i) :
    let ok := fun P m ↦ ∃ a : ∀ i,Finset (Fin (c i)),passing c t a=P ∧ (∑ i,(a i).card)=m
    (∀ (P : Finset I) m,ok P m ↔ (∑ i,if i ∈ P then t i else 0)≤m ∧
      m≤∑ i,if i ∈ P then c i else t i-1) ∧
      ∀ C T : ℕ,(∀ i,c i=C) → (∀ i,t i=T) → ∀ b m,(∃ P : Finset I,P.card=b ∧ ok P m) ↔
        b≤Fintype.card I ∧ b*T≤m ∧ m≤b*C+(Fintype.card I-b)*(T-1) := by
  classical
  intro ok
  have profile (P : Finset I) m : ok P m ↔ (∑ i,if i ∈ P then t i else 0)≤m ∧
      m≤∑ i,if i ∈ P then c i else t i-1 := by
    let l := fun i ↦ if i ∈ P then t i else 0
    let u := fun i ↦ if i ∈ P then c i else t i-1
    have box i : l i≤u i ∧ u i≤c i := by dsimp [l,u]; split_ifs <;> have := valid i <;> omega
    constructor
    · rintro ⟨a,eq,rfl⟩; have each i : l i≤(a i).card ∧ (a i).card≤u i := by
        have state : i ∈ P ↔ t i≤(a i).card := by rw [← eq]; simp [passing]
        have cap := card_le_univ (a i); simp only [Fintype.card_fin] at cap
        dsimp only [l,u]; by_cases p : i ∈ P <;> simp [p] <;> grind
      exact ⟨sum_le_sum fun i _ ↦ (each i).1,sum_le_sum fun i _ ↦ (each i).2⟩
    · rintro ⟨low,high⟩; change (∑ i,l i)≤m at low; change m≤∑ i,u i at high
      have eq : (∑ i,(u i-l i))+(∑ i,l i)=∑ i,u i := by
        rw [← sum_add_distrib]; exact sum_congr rfl fun i _ ↦ Nat.sub_add_cancel (box i).1
      obtain ⟨d,db,ds⟩ := fill univ (fun i ↦ u i-l i) (m-∑ i,l i) (by omega)
      have rng i : l i≤l i+d i ∧ l i+d i≤u i := by
        have bound := db i (mem_univ _); have lu := (box i).1; omega
      have arr i : ∃ a : Finset (Fin (c i)),a.card=l i+d i := by
        obtain ⟨a,_,sz⟩ := exists_subset_card_eq (s := (univ : Finset (Fin (c i))))
          (by simpa using (rng i).2.trans (box i).2)
        exact ⟨a,sz⟩
      choose a sz using arr; refine ⟨a,?_,?_⟩
      · ext i; have h := rng i; have p := positive i
        simp only [passing,mem_filter,mem_univ,true_and,sz]
        by_cases m : i ∈ P <;> simp [l,u,m] at h ⊢; omega
      · simp_rw [sz,sum_add_distrib,ds]; omega
  refine ⟨profile,?_⟩; intro C T hc ht b m
  have const (P : Finset I) : ok P m ↔ P.card*T≤m ∧ m≤P.card*C+(Fintype.card I-P.card)*(T-1) := by
    have compl : univ.filter (fun i ↦ i ∉ P)=Pᶜ := by ext; simp
    rw [profile]; simp_rw [hc,ht]; simp [sum_ite,compl,card_compl]
  constructor
  · rintro ⟨P,rfl,h⟩; exact ⟨card_le_univ _,(const _).mp h⟩
  · rintro ⟨bound,rest⟩
    obtain ⟨P,_,sz⟩ := exists_subset_card_eq (s := (univ : Finset I)) (by simpa using bound)
    exact ⟨P,sz,(const P).mpr (sz ▸ rest)⟩

end MathlibExt.Combinatorics.FixedTotalThresholdBlockProfiles
