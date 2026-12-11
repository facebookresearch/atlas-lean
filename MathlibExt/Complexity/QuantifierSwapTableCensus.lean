/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-! # The exact price of exchanging two witness quantifiers on finite tables -/

@[expose] public section
namespace QuantifierCensus

/-- **Keep the tables admitting a response to every row but no universally successful column.**
Each input is a complete Boolean payoff table. The row player may name a new response
after learning the row; an unchanging successful response is specifically excluded.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §4.3, quantified-formula semantics and Example 4.9, p. 80,
<https://theory.cs.princeton.edu/complexity/book.pdf>. This isolates the finite distinction
between dependent and common witnesses. -/
def gap (I J : Type*) [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] :=
  Finset.univ.filter (fun t : I → J → Bool => (∀ i, ∃ j, t i j=true) ∧ ¬∃ j, ∀ i, t i j=true)

private def good (X : Type*) [Fintype X] [DecidableEq X] (b : Bool) :=
    (Finset.univ : Finset (X → Bool)).erase (fun _ => b)

private theorem count (X : Type*) [Fintype X] [DecidableEq X] (b : Bool) :
      (good X b).card=2^Fintype.card X-1 := by simp [good,Finset.card_erase_of_mem ]

/-- **The truth tables distinguishing the quantifier orders have a closed exact count.**
If there are $m$ rows and $n$ columns, the gap plus the total number of tables equals
$(2^n-1)^m+(2^m-1)^n$. Every table either has a witness per row or lacks a common column.
Their overlap is precisely the gap, so no independence assumption about row and column
success events is needed. The count remains valid when a quantified domain is empty.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §4.3, quantified-formula semantics and Example 4.9, p. 80,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The example explains quantified truth
using an input-dependent reply. This finite census over all payoff tables is derived here for
the two possible block orders. -/
theorem size (I J : Type*) [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] :
    (gap I J).card+2^(Fintype.card I*Fintype.card J)=
      (2^Fintype.card J-1)^Fintype.card I+(2^Fintype.card I-1)^Fintype.card J := by
  classical
  let A := Fintype.piFinset (fun _ : I => good J false)
  let B := Fintype.piFinset (fun _ : J => good I true)
  let swap : (J → I → Bool) ≃ (I → J → Bool) :=
    ⟨fun t i j => t j i,fun t j i => t i j,fun _ => rfl,fun _ => rfl⟩
  let C := B.map swap.toEmbedding
  have rows (t : I → J → Bool) : t ∈ A ↔ ∀ i, ∃ j, t i j=true := by
    simp [A,good,Fintype.mem_piFinset,funext_iff]
  have cols (t : I → J → Bool) : t ∈ C ↔ ¬∃ j, ∀ i, t i j=true := by
    change t ∈ B.map swap.toEmbedding ↔ _
    rw [Finset.mem_map_equiv]; simp [B,good,swap,Fintype.mem_piFinset,funext_iff]
  have inter : A ∩ C=gap I J := by ext t; simp [gap,rows,cols]
  have union : A ∪ C=Finset.univ := by
    apply Finset.eq_univ_of_forall; intro t; rw [Finset.mem_union,rows,cols]
    by_cases common : ∃ j, ∀ i, t i j=true
    · obtain ⟨j,h⟩ := common; exact Or.inl (fun i => ⟨j,h i⟩)
    · exact Or.inr common
  have h := Finset.card_union_add_card_inter A C
  rw [inter,union] at h
  have ha : A.card=(2^Fintype.card J-1)^Fintype.card I := by simp [A,count]
  have hc : C.card=(2^Fintype.card I-1)^Fintype.card J := by simp [C,B,count]
  simp only [Finset.card_univ,Fintype.card_fun,Fintype.card_bool] at h
  rw [←pow_mul,Nat.mul_comm (Fintype.card J)] at h; omega

end QuantifierCensus
