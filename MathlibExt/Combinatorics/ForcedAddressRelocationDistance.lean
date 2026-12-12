/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-!
# Shortest forced evacuation of a hash address

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, hash-table storage, pp. 66–67. Vadhan describes dictionary storage in hash tables. The
two-address evacuation problem and its optimal move count are proved here.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.ForcedAddressRelocationDistance
open Finset
variable {B : Type*} [DecidableEq B]

/-- **Valid evacuation of an address.** Each occupied slot names its resident
key. Assign that key either its old slot or its sole alternative, injectively, while
leaving the requested address free. Values on unoccupied slots carry no information.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, hash-table storage, pp. 66–67. Vadhan discusses dictionary placement at hash addresses.
Here an existing table is modified to reserve one address. -/
def valid (O : Finset B) (next : B → B) (s : B) (f : B → B) :=
  Set.InjOn f O ∧ ∀ i ∈ O,f i≠s ∧ (f i=i ∨ f i=next i)

/-- **Exact price of following the forced displacement chain.** Iterate the
alternative-address map from the slot to reserve. A valid evacuation exists exactly
when this orbit visits a vacancy. If its first vacancy occurs at index $k$, the first
$k$ resident slots must all be moved, and moving precisely those keys one step forward
is valid. Thus the minimum move count is $k$, also when the requested slot was empty.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, hash-table storage, pp. 66–67. Vadhan models dictionary storage by bucket addresses. The
two-address evacuation criterion and sharp relocation count are proved here. -/
theorem distance (O : Finset B) (next : B → B) (s : B) :
    let x := fun n ↦ (next^[n]) s
    let moves := fun f : B → B ↦ O.filter (fun i ↦ f i≠i)
    ((∃ f,valid O next s f) ↔ ∃ k,x k ∉ O) ∧ ∀ k,x k ∉ O → (∀ i<k,x i ∈ O) →
      (∀ f,valid O next s f → (range k).image x ⊆ moves f) ∧
        ∃ f,valid O next s f ∧ moves f=(range k).image x ∧ (moves f).card=k := by
  classical
  intro x moves; have step n : x (n+1)=next (x n) := Function.iterate_succ_apply' ..
  have force f (h : valid O next s f) n (occ : ∀ i≤n,x i ∈ O) : f (x n)≠x n ∧ f (x n)=x (n+1) := by
    induction n with
    | zero =>
      have atStart := h.2 s (occ 0 le_rfl)
      exact ⟨atStart.1,atStart.2.resolve_left atStart.1⟩
    | succ n ih =>
      obtain ⟨ne,eq⟩ := ih (fun i hi ↦ occ i (by omega)); have mem := occ (n+1) le_rfl
      have bad : f (x (n+1))≠x (n+1) := by
        intro old; exact ne (eq.trans (h.1 (occ n (by omega)) mem (eq.trans old.symm)).symm)
      exact ⟨bad,((h.2 _ mem).2.resolve_left bad).trans (step _).symm⟩
  have finish k (vac : x k ∉ O) (occ : ∀ i<k,x i ∈ O) :
      (∀ f,valid O next s f → (range k).image x ⊆ moves f) ∧
        ∃ f,valid O next s f ∧ moves f=(range k).image x ∧ (moves f).card=k := by
    have distinct i j (lt : i<j) (le : j≤k) : x i≠x j := by
      intro eq; have shift t : x (i+t)=x (j+t) := by induction t with
        | zero => exact eq
        | succ t ih => simpa only [Nat.add_succ,step] using congrArg next ih
      have endeq := shift (k-j); rw [Nat.add_sub_of_le le] at endeq
      exact vac (endeq ▸ occ _ (by omega))
    have inj i j (a : i≤k) (b : j≤k) (eq : x i=x j) : i=j := by
      rcases lt_trichotomy i j with lt|lt|lt; · exact False.elim (distinct i j lt b eq)
      · exact lt
      · exact False.elim (distinct j i lt a eq.symm)
    let S := (range k).image x; let f := fun i ↦ if i ∈ S then next i else i
    have sub : S ⊆ O := by
      intro i hi; obtain ⟨j,hj,rfl⟩ := mem_image.mp hi; exact occ _ (mem_range.mp hj)
    have fx i (lt : i<k) : f (x i)=x (i+1) := by
      have mem : x i ∈ S := mem_image.mpr ⟨i,mem_range.mpr lt,rfl⟩
      simp only [f,ite_eq_left mem,step]
    have out i (lt : i<k) : x (i+1) ∈ S ∨ x (i+1) ∉ O := by
      by_cases h : i+1<k; · exact Or.inl (mem_image.mpr ⟨i+1,mem_range.mpr h,rfl⟩)
      have eq : i+1=k := by omega
      exact Or.inr (eq ▸ vac)
    have meq : moves f=S := by
      ext i; by_cases h : i ∈ S
      · obtain ⟨j,hj,rfl⟩ := mem_image.mp h; have lt := mem_range.mp hj
        have ne : f (x j)≠x j := by rw [fx j lt]; exact Ne.symm (distinct j (j+1) (by omega) lt)
        exact iff_of_true (mem_filter.mpr ⟨occ j lt,ne⟩) (mem_image.mpr ⟨j,hj,rfl⟩)
      · simp [moves,f,h]
    refine ⟨?_,f,⟨?_,?_⟩,?_,?_⟩
    · intro g h i hi; obtain ⟨j,hj,rfl⟩ := mem_image.mp hi; have lt := mem_range.mp hj
      exact mem_filter.mpr ⟨occ _ lt,(force _ h j (fun a ha ↦ occ a (by omega))).1⟩
    · intro a ha b hb eq; by_cases A : a ∈ S <;> by_cases B' : b ∈ S
      · obtain ⟨i,hi,rfl⟩ := mem_image.mp A; obtain ⟨j,hj,rfl⟩ := mem_image.mp B'
        have h := inj _ _ (mem_range.mp hi) (mem_range.mp hj)
          (((fx i (mem_range.mp hi)).symm.trans eq).trans (fx j (mem_range.mp hj)))
        exact congrArg x (Nat.succ.inj h)
      · obtain ⟨i,hi,rfl⟩ := mem_image.mp A
        rw [fx _ (mem_range.mp hi),show f b=b by simp [f,B']] at eq
        rcases out i (mem_range.mp hi) with yes|no <;> grind
      · obtain ⟨j,hj,rfl⟩ := mem_image.mp B'
        rw [fx _ (mem_range.mp hj),show f a=a by simp [f,A]] at eq
        rcases out j (mem_range.mp hj) with yes|no <;> grind
      · simpa [f,A,B'] using eq
    · intro i hi; by_cases mem : i ∈ S
      · obtain ⟨j,hj,rfl⟩ := mem_image.mp mem; rw [fx _ (mem_range.mp hj)]
        exact ⟨Ne.symm (distinct 0 (j+1) (by omega) (mem_range.mp hj)),Or.inr (step j)⟩
      · have ns : i≠s := by
          rintro rfl; by_cases h : 0<k; · exact mem (mem_image.mpr ⟨0,mem_range.mpr h,rfl⟩)
          have eq : k=0 := by omega
          subst k; exact vac hi
        simp [f,mem,ns]
    · exact meq
    · rw [meq]; dsimp only [S]; rw [card_image_iff.mpr]
      · simp
      · intro i hi j hj eq; exact inj _ _ (mem_range.mp hi).le (mem_range.mp hj).le eq
  refine ⟨⟨?_,?_⟩,finish⟩
  · rintro ⟨f,h⟩; by_contra! trapped
    have closed : ∃ T : Finset B,s ∈ T ∧ T ⊆ O ∧ ∀ a ∈ T,f a ∈ T := by
      let T := O.filter (fun a ↦ ∃ n,x n=a)
      refine ⟨T,mem_filter.mpr ⟨trapped 0,0,rfl⟩,filter_subset ..,?_⟩
      intro a ha; obtain ⟨n,rfl⟩ := (mem_filter.mp ha).2; rw [(force f h n (fun i _ ↦ trapped i)).2]
      exact mem_filter.mpr ⟨trapped _,_,rfl⟩
    obtain ⟨T,st,sub,cl⟩ := closed
    have same : T.image f=T := eq_of_subset_of_card_le (by
      intro i hi; obtain ⟨j,hj,rfl⟩ := mem_image.mp hi; exact cl _ hj)
      (by rw [card_image_iff.mpr (h.1.mono sub)])
    obtain ⟨i,hi,eq⟩ := mem_image.mp (show s ∈ T.image f by rw [same]; exact st)
    exact (h.2 _ (sub hi)).1 eq
  · rintro ⟨k,h⟩; have ex : ∃ j,x j ∉ O := ⟨k,h⟩
    obtain ⟨f,h,_,_⟩ := (finish (Nat.find ex) (Nat.find_spec ex)
      (fun i hi ↦ by simpa using Nat.find_min ex hi)).2
    exact ⟨f,h⟩

end MathlibExt.Combinatorics.ForcedAddressRelocationDistance
