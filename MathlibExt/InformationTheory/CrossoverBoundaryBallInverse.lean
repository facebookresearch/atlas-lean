/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Card
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic

/-!
# Identifying a crossover boundary signature

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.5, Problem 5.7, two-secret answers, pp. 162–163. Vadhan asks about an oracle that may choose
either secret. The switch-budget support experiment and its inverse are proved here.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.CrossoverBoundaryBallInverse
open Finset

/-- **Observable changes between consecutive bits.** On $n+1$ ordered active sites,
record each of the $n$ boundaries at which the answer changes. The starting bit is free.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.5, Problem 5.7, two-secret answers, pp. 162–163. Vadhan asks about two possible secret owners
of an answer. The ordered binary change signature is defined here. -/
def changes (n : ℕ) (x : ℕ → Bool) := (range n).filter (fun i ↦ x (i+1)≠x i)

private def decode (T : Finset ℕ) : ℕ → Bool
  | 0 => false
  | i+1 => if i∈T then !(decode T i) else decode T i

private theorem realizes {T : Finset ℕ} {n : ℕ} (sub : T ⊆ range n) : changes n (decode T)=T := by
  ext i; simp only [changes,mem_filter]; by_cases h : i∈T
  · simp [decode,h,sub h]
  · simp [decode,h]

private theorem far {U A B : Finset ℕ} (a : A ⊆ U) (b : B ⊆ U) (k : ℕ) :
    ∃ T ⊆ U,(symmDiff T A).card ≤ k ∧ min U.card ((symmDiff A B).card+k)=(symmDiff T B).card := by
  let D := symmDiff A B
  have du : D ⊆ U := by
    intro i hi; rcases mem_symmDiff.mp hi with h|h
    · exact a h.1
    · exact b h.1
  let m := min k (U\D).card
  obtain ⟨R,sub,sz⟩ := exists_subset_card_eq (min_le_right k (U\D).card)
  let T := symmDiff A R
  have tr : symmDiff T A=R := by ext i; simp only [T,mem_symmDiff]; tauto
  have gap : symmDiff T B=D∪R := by
    ext i; have ex : i∈R → i∉D := fun h ↦ (mem_sdiff.mp (sub h)).2
    dsimp only [D] at ex; simp only [mem_symmDiff] at ex
    simp only [T,D,mem_union,mem_symmDiff]; tauto
  have tu : T ⊆ U := by
    intro i hi; rcases mem_symmDiff.mp hi with h|h
    · exact a h.1
    · exact (mem_sdiff.mp (sub h.1)).1
  refine ⟨T,tu,by rw [tr,sz]; exact min_le_left ..,?_⟩
  rw [gap,card_union_of_disjoint (disjoint_left.mpr (fun i h r ↦ (mem_sdiff.mp (sub r)).2 h)),sz,
    card_sdiff_of_subset du]; change min U.card (D.card+k)=D.card+min k (U.card-D.card)
  have := card_le_card du; omega

/-- **A bounded-switch support determines its parental signature until saturation.**
One parent is $x$ and the other its bitwise complement on the ordered active sites. Relative
to $x$, an answer chooses its parent by its exclusive-or with $x$. Given another pair
represented by $y$, their sets of possible answers coincide exactly when the caps truncated
to $n$ agree and, unless saturated, the parental change signatures coincide. This permits
exchanging the names of the parents and also handles an empty boundary set.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.5, Problem 5.7, two-secret answers, pp. 162–163. Vadhan considers answers supplied by either
of two secrets. The exact inverse from all reports with a switch cap is proved here. -/
theorem fibers (n k l : ℕ) (x y : ℕ → Bool) :
    let cost := fun (p r : ℕ → Bool) ↦ (changes n (fun i ↦ xor (p i) (r i))).card
    (∀ r,cost x r ≤ k ↔ cost y r ≤ l) ↔ min k n=min l n ∧ (n ≤ k ∨ changes n x=changes n y) := by
  intro cost
  have alg (p r : ℕ → Bool) : changes n (fun i ↦ xor (p i) (r i))=
      symmDiff (changes n r) (changes n p) := by
    ext i; simp only [changes,mem_symmDiff,mem_filter,mem_range]; by_cases hi : i<n <;>
      cases p i <;> cases p (i+1) <;> cases r i <;> cases r (i+1) <;> simp [hi]
  have bound p r : cost p r ≤ n := (card_le_card (filter_subset ..)).trans_eq (card_range _)
  have cap (p q : ℕ → Bool) (s t : ℕ) (sub : ∀ r,cost p r ≤ s → cost q r ≤ t) :
      min n ((symmDiff (changes n p) (changes n q)).card+s) ≤ t := by
    obtain ⟨T,tu,a,b⟩ := far (filter_subset (fun i ↦ p (i+1)≠p i) (range n))
      (filter_subset (fun i ↦ q (i+1)≠q i) (range n)) s
    have e := realizes tu; have z := sub (decode T); dsimp only [cost] at z
    rw [alg,alg,e] at z; rw [card_range] at b; exact b.trans_le (z a)
  constructor
  · intro h; have a := cap x y k l (fun r ↦ (h r).mp); have b := cap y x l k (fun r ↦ (h r).mpr)
    rw [symmDiff_comm (changes n y)] at b; refine ⟨by omega,?_⟩; by_cases full : n ≤ k
    · exact Or.inl full
    · right; have z : (symmDiff (changes n x) (changes n y)).card=0 := by omega
      exact symmDiff_eq_empty.mp (card_eq_zero.mp z)
  · rintro ⟨same,full|eq⟩ r
    · have u := bound x r; have v := bound y r; omega
    · have c : cost x r=cost y r := by dsimp only [cost]; rw [alg,alg,eq]
      have u := bound x r; omega

end MathlibExt.InformationTheory.CrossoverBoundaryBallInverse
