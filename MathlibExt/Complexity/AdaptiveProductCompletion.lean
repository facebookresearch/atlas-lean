/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.Complexity
open Finset
open scoped BigOperators

/-- **An adaptively stopped word has the product law after its missing coordinates are sampled.**
A leaf records a set of queried coordinates and their answers. Assume these records
partition all complete words: each word is consistent with exactly one leaf. With
independent finite-alphabet marginals, the leaf probability is the product of the masses
of its recorded answers. Filling unqueried positions independently recovers the original
word probabilities. Conditional on any positive-mass leaf, the chance of a specified
completion is precisely the product over its unqueried coordinates. One more query at
a fresh coordinate multiplies the leaf mass by that answer’s marginal probability.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 8.42, p. 242, referring to the decision-tree sampling process
in Definition 8.70, pp. 234–235. It asks for the original product law of the generated word.
Working with the leaf-cylinder partition of a read-once tree, the exact stopped-history
factorization and conditional law of the unqueried coordinates are proved here for finite
alphabets with possibly different coordinate distributions. -/
theorem adaptive_product_completion {ι A L : Type*} [Fintype ι] [DecidableEq ι] [Fintype A]
    [DecidableEq A] [Fintype L] (p : ι → A → ℝ) (nn : ∀ i a, 0 ≤ p i a)
    (total : ∀ i, ∑ a, p i a = 1) (seen : L → Finset ι) (answer : L → ι → A) :
    let hit := fun l (x : ι → A) => ∀ i ∈ seen l, x i = answer l i
    (∀ x, ∃! l, hit l x) →
      let mass := fun l => ∏ i ∈ seen l, p i (answer l i)
      let word := fun (x : ι → A) => ∏ i, p i (x i)
      let fill := fun l (x : ι → A) => if hit l x then ∏ i ∈ (seen l)ᶜ, p i (x i) else 0
      (∀ l, 0 ≤ mass l) ∧ (∀ l, (∑ x with hit l x, word x) = mass l) ∧ (∑ l, mass l) = 1 ∧
        (∀ x, (∑ l, mass l * fill l x) = word x) ∧
        (∀ l, 0 < mass l → ∀ x, (if hit l x then word x else 0)/mass l = fill l x) ∧
        ∀ l i, i ∉ seen l → ∀ a, (∑ x with hit l x ∧ x i = a, word x) = mass l * p i a := by
  intro hit part mass word fill
  have point l x : mass l*fill l x = if hit l x then word x else 0 := by
    dsimp only [fill]; split_ifs with h
    · dsimp only [mass,word]; rw [prod_congr rfl (fun i hi => congrArg (p i) (h i hi).symm)]
      exact prod_mul_prod_compl ..
    · ring
  have cylinder (S : Finset ι) (v : ι → A) :
      (∑ x with (∀ j ∈ S, x j = v j), word x)=∏ j ∈ S,p j (v j) := by
    let w (i : ι) (a : A) := if i∈S then (if a=v i then p i a else 0) else p i a
    have e x : (if ∀ j∈S,x j=v j then word x else 0) = ∏ i,w i (x i) := by
      by_cases h : ∀ j∈S,x j=v j
      · rw [ite_eq_left h]; exact prod_congr rfl fun i _ => by
          by_cases hi : i∈S <;> simp [w,hi,h i]
      · rw [ite_eq_right h]; symm; push Not at h; obtain ⟨i,hi,ne⟩ := h
        exact prod_eq_zero (mem_univ i) (by simp [w,hi,ne])
    rw [sum_filter]; simp_rw [e]; rw [← Fintype.prod_sum]
    have vals i : (∑ a,w i a)=if i∈S then p i (v i) else 1 := by
      by_cases h : i∈S <;> simp [w,h,total]
    simp_rw [vals]; simp
  have marginal l : (∑ x with hit l x,word x)=mass l := cylinder (seen l) (answer l)
  have mix x : (∑ l,mass l*fill l x)=word x := by
    simp_rw [point]; obtain ⟨l,hl,uniq⟩ := part x
    rw [sum_eq_single l,ite_eq_left hl]; · intro j _ ne; exact ite_eq_right (fun h => ne (uniq _ h))
    · simp
  have law : (∑ x,word x)=1 := by dsimp [word]; rw [← Fintype.prod_sum]; simp [total]
  refine ⟨fun l => prod_nonneg (fun i _ => nn i _),marginal,?_,mix,?_,?_⟩
  · simp_rw [← marginal,sum_filter]; rw [sum_comm,← law]; apply sum_congr rfl; intro x _
    simpa only [point] using mix x
  · intro l pos x; rw [← point,mul_div_cancel_left₀ _ pos.ne']
  · intro l i hi a; let v := Function.update (answer l) i a
    have same j (hj : j ∈ seen l) : v j = answer l j := by
      have ne : j≠i := by rintro rfl; exact hi hj
      simp [v,ne]
    have pred x : (hit l x ∧ x i=a) ↔ ∀ j ∈ insert i (seen l),x j=v j := by
      rw [forall_mem_insert]; simp only [v,Function.update_self]; constructor
      · rintro ⟨h,e⟩; exact ⟨e,fun j hj => (h j hj).trans (same j hj).symm⟩
      · rintro ⟨e,h⟩; exact ⟨fun j hj => (h j hj).trans (same j hj),e⟩
    simp_rw [pred]
    rw [cylinder,prod_insert hi,prod_congr rfl (fun j hj => congrArg (p j) (same j hj))]
    simp [v,mass,mul_comm]

end MathlibExt.Complexity
