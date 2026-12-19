/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Finset.Max
import Mathlib.Tactic

/-!
# Substitutions after global alphabet relabeling

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1.1, Definitions 5.2–5.4 and Proposition 5.5, pp. 133–134. Vadhan uses ordinary relative
Hamming distance and open balls. The assignment formula and noisy orbit criterion use closed
integer budgets and are derived here.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.RelabelledWordErrorDistance
open Finset Equiv
variable {I A : Type*} [Fintype I] [Fintype A] [DecidableEq A]

/-- **Raw Hamming count.** Count coordinates whose symbols disagree. The block length is
finite; these are integer counts rather than relative distances.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1.1, Definitions 5.2–5.4 and Proposition 5.5, pp. 133–134. Definition 5.2 divides the
disagreement count by block length. The normalization here is the count itself. -/
def err (x y : I → A) := #{i | x i ≠ y i}

/-- **Relabelled distance.** Before comparing the two words, permit one permutation of the
entire finite alphabet applied uniformly across coordinates. Minimize raw disagreement over
all such relabelings, not over independent permutations at individual sites.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1.1, Definitions 5.2–5.4 and Proposition 5.5, pp. 133–134. Vadhan gives ordinary Hamming
distance. Minimization over a single global relabeling is the extension here. -/
def dist (x y : I → A) := univ.inf' univ_nonempty (fun σ : Perm A ↦ err (σ ∘ x) y)

/-- **Assignment on symbol counts.** For two words of finite length over a finite alphabet,
the effective distance is the length minus the maximum sum of matched cell counts in their
symbol contingency table. Each row symbol must select a different column symbol, including
unused alphabet symbols. This is a value characterization, not a runtime claim.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1.1, Definitions 5.2–5.4 and Proposition 5.5, pp. 133–134. The textbook's Hamming count is the
source quantity. This finite assignment formula accounts for the unknown alphabet convention. -/
theorem assignment (x y : I → A) :
    let C := fun a b ↦ #{i | x i=a ∧ y i=b}
    dist x y = Fintype.card I - univ.sup' univ_nonempty (fun σ : Perm A ↦ ∑ a, C a (σ a)) := by
  intro C
  have row σ : err (σ ∘ x) y + (∑ a, C a (σ a)) = Fintype.card I := by
    dsimp [err,C]; simp only [card_filter]; rw [sum_comm (s := (univ : Finset A)),← sum_add_distrib]
    have e i : (∑ a, if x i=a ∧ y i=σ a then 1 else 0) = if y i=σ (x i) then (1:ℕ) else 0 := by
      rw [sum_eq_single (x i)]; · simp
      · intro j _ ne; simp [Ne.symm ne]
      · simp
    simp_rw [e]
    convert (sum_const (s := (univ : Finset I)) (1:ℕ)) using 1
    · apply sum_congr rfl; intro i _; by_cases h : σ (x i)=y i
      · simp [h]
      · simp [h,Ne.symm h]
    · simp
  obtain ⟨a,_,ea⟩ := exists_mem_eq_inf' (univ_nonempty (α := Perm A)) (fun σ ↦ err (σ ∘ x) y)
  obtain ⟨b,_,eb⟩ := exists_mem_eq_sup' (univ_nonempty (α := Perm A)) (fun σ ↦ ∑ a, C a (σ a))
  change dist x y = _ at ea
  have lb : dist x y ≤ err (b ∘ x) y := inf'_le _ (mem_univ b)
  have ub := le_sup' (fun σ : Perm A ↦ ∑ a, C a (σ a)) (mem_univ a)
  have ra := row (a : A → A); have rb := row (b : A → A); omega

omit [Fintype A] in
private lemma midpoint (x y : I → A) (a b : ℕ) :
    (∃ z, err x z ≤ a ∧ err y z ≤ b) ↔ err x y ≤ a+b := by
  classical
  let D := univ.filter (fun i ↦ x i ≠ y i)
  constructor
  · rintro ⟨z,s,t⟩
    have sub : D ⊆ univ.filter (fun i ↦ x i ≠ z i) ∪ univ.filter (fun i ↦ y i ≠ z i) := by
      intro i h; simp [D] at h ⊢; grind
    exact (card_le_card sub).trans ((card_union_le ..).trans (Nat.add_le_add s t))
  · intro h; obtain ⟨B,sub,card⟩ := D.exists_subset_card_eq (min_le_right a D.card)
    let z := fun i ↦ if i ∈ B then y i else x i
    have first : univ.filter (fun i ↦ x i ≠ z i) = B := by
      ext i; by_cases v : i ∈ B
      · simp [z,v,(mem_filter.mp (sub v)).2]
      · simp [z,v]
    have second : univ.filter (fun i ↦ y i ≠ z i) = D \ B := by
      ext i; by_cases v : i ∈ B <;> simp [z,D,v,ne_comm]
    refine ⟨z,?_,?_⟩ <;> unfold err; · rw [first,card]; exact min_le_left ..
    · rw [second,card_sdiff_of_subset sub,card]; change D.card ≤ a+b at h; omega

/-- **Exact ambiguity with two substitution budgets.** For finite words over a finite
alphabet, permit an unknown global permutation followed by up to the given number of symbol
substitutions. The two possible parents have a common received word iff their relabelled
distance is at most the sum of their budgets. In particular a zero-error orbit criterion does
not suffice once substitutions are allowed.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1.1, Definitions 5.2–5.4 and Proposition 5.5, pp. 133–134. Proposition 5.5 treats ordinary
open balls. The separate closed budgets and unknown symbol convention are derived here. -/
theorem confusion (x y : I → A) (a b : ℕ) :
    (∃ (σ τ : Perm A) (z : I → A), err (σ ∘ x) z ≤ a ∧ err (τ ∘ y) z ≤ b) ↔ dist x y ≤ a+b := by
  constructor
  · rintro ⟨σ,τ,z,h,k⟩; have d := (midpoint _ _ a b).mp ⟨z,h,k⟩
    let e := σ.trans τ.symm
    have same : err (e ∘ x) y = err (σ ∘ x) (τ ∘ y) := by
      unfold err; congr 1; ext i; simp [e,Equiv.symm_apply_eq]
    exact (inf'_le _ (mem_univ e)).trans (same ▸ d)
  · intro h
    obtain ⟨e,_,eq⟩ := exists_mem_eq_inf' (univ_nonempty (α := Perm A)) (fun t ↦ err (t ∘ x) y)
    obtain ⟨z,s,t⟩ := (midpoint (e ∘ x) y a b).mpr (eq ▸ h); exact ⟨e,Equiv.refl _,z,s,t⟩

end MathlibExt.InformationTheory.RelabelledWordErrorDistance
