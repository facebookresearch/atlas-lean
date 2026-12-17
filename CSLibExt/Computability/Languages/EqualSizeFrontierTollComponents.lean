/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-! # Frontier toll comparisons at fixed expansion size -/

@[expose] public section
namespace FrontierContrast
open Finset

/-- **A legal expansion set contains all prerequisites of each expanded fork.**
For a fixed parse these are its internal ancestors; the order may also describe a
shared prerequisite system.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture gives
binary forks. The finite expansion predicate is local. Defined here. -/
def Ideal {V : Type*} [PartialOrder V] (S : Finset V) := ∀ x ∈ S,∀ y,y ≤ x → y ∈ S

/-- **Equal-size frontier contrasts determine tolls up to constants on incomparability components.**
On a finite prerequisite order, an expansion adds a signed toll, the change in bill when a
frontier fork is replaced
by its two children. All feasible prefixes of the prerequisite order are available,
but only differences within a fixed expansion count are measured. The invisible
changes are precisely those agreeing at every incomparable pair. One anchored
toll per connected component of such pairs removes the residual ambiguity.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source supplies
ordered parses. The within-layer toll kernel and anchor test are local. Proved here. -/
theorem invisible {V : Type*} [PartialOrder V] [Finite V] (w v : V → ℤ) :
    let bill := fun (f : V → ℤ) (S : Finset V) => ∑ i ∈ S,f i
    let inc := fun a b : V => ¬a ≤ b ∧ ¬b ≤ a
    let same := ∀ S T,Ideal S → Ideal T → S.card=T.card → bill w S-bill w T=bill v S-bill v T
    (same ↔ ∀ a b,inc a b → w a-v a=w b-v b) ∧
      (∀ M : V → Prop,(∀ i,∃ j,M j ∧ Relation.EqvGen inc i j) → same →
        (∀ j,M j → w j=v j) → w=v) := by
  classical
  let := Fintype.ofFinite V
  intro bill inc same
  have eqbill (S : Finset V) : bill w S-bill v S=∑ i ∈ S,(w i-v i) := by simp [bill,sum_sub_distrib]
  have iff' : same ↔ ∀ a b,inc a b → w a-v a=w b-v b := by
    constructor
    · intro obs a b h
      let U := univ.filter (fun i => i < a ∨ i < b)
      have base : Ideal U := by
        intro i m j le; rcases (mem_filter.mp m).2 with l|l <;> apply mem_filter.mpr <;>
          exact ⟨mem_univ _,by grind [le_trans,lt_of_le_of_lt]⟩
      have af : a ∉ U := fun m => h.1 (((mem_filter.mp m).2.resolve_left (lt_irrefl a)).le)
      have bf : b ∉ U := fun m => h.2 (((mem_filter.mp m).2.resolve_right (lt_irrefl b)).le)
      have close x (which : x=a ∨ x=b) : Ideal (insert x U) := by
        intro i m j le; rcases mem_insert.mp m with eqi|m
        · subst i; by_cases eq : j=x; · simp [eq]
          apply mem_insert_of_mem; apply mem_filter.mpr; refine ⟨mem_univ _,?_⟩
          have lt := lt_of_le_of_ne le eq; rcases which with rfl|rfl <;> tauto
        · exact mem_insert_of_mem (base i m j le)
      have e := obs (insert a U) (insert b U) (close a (Or.inl rfl)) (close b (Or.inr rfl))
        (by simp [af,bf]); dsimp [bill] at e; simp [af,bf] at e; linarith
    · intro h S T s t size; by_cases eq : S=T; · simp [eq]
      have sub : ¬S ⊆ T := fun m => eq (eq_of_subset_of_card_le m size.ge)
      obtain ⟨a,as',at'⟩ := not_subset.mp sub; let d := w a-v a
      have diff x y (xs : x ∈ S \ T) (yt : y ∈ T \ S) : inc x y := by
        obtain ⟨sx,tx⟩ := mem_sdiff.mp xs; obtain ⟨ty,sy⟩ := mem_sdiff.mp yt
        exact ⟨fun le => tx (t _ ty x le),fun le => sy (s _ sx y le)⟩
      have ar : a ∈ S \ T := mem_sdiff.mpr ⟨as',at'⟩
      obtain ⟨b,bt,bs⟩ := not_subset.mp (show ¬T ⊆ S from
        fun m => eq (eq_of_subset_of_card_le m size.le).symm)
      have br : b ∈ T \ S := mem_sdiff.mpr ⟨bt,bs⟩
      have val1 x (m : x ∈ S \ T) : w x-v x=d :=
        (h x b (diff _ _ m br)).trans (h a b (diff _ _ ar br)).symm
      have val2 y (m : y ∈ T \ S) : w y-v y=d := (h _ _ (diff _ _ ar m)).symm
      have equal := card_sdiff_comm size
      have one := sum_congr rfl val1; have two := sum_congr rfl val2
      have sa := sum_sdiff (s₁:=S ∩ T) (s₂:=S) (f:=fun i => w i-v i) inter_subset_left
      have ta := sum_sdiff (s₁:=S ∩ T) (s₂:=T) (f:=fun i => w i-v i) inter_subset_right
      have es : S \ (S ∩ T)=S \ T := by ext; simp
      have et : T \ (S ∩ T)=T \ S := by ext; simp
      rw [es] at sa; rw [et] at ta; simp only [sum_const,nsmul_eq_mul,equal] at one two
      linarith [eqbill S,eqbill T]
  refine ⟨iff',?_⟩; intro M cover obs anchors; funext i
  obtain ⟨j,m,walk⟩ := cover i; have local' := iff'.1 obs
  have e : w i-v i=w j-v j := by
    clear m
    induction walk with
    | rel x y p => exact local' x y p | refl => rfl | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ h k => exact h.trans k
  rw [anchors _ m,sub_self] at e; exact sub_eq_zero.mp e

end FrontierContrast
