/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-!
# Permutation-valued reports of two parent words

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, words and substitution distance, pp. 132–134. Vadhan defines words and Hamming distance. The
parental-choice protocol with a permutation output and its budget criterion are proved here.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.PermutationDescendantCycleBudgets
open Finset
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- **Coordinatewise splice of permutation words.** Use the second parent's entry
on the chosen set and the first parent's entry elsewhere. The resulting report is a
function but is not required by this definition alone to be a permutation.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, words and substitution distance, pp. 132–134. Vadhan treats words as coordinate-indexed
symbols. Here the parents and admissible descendants must additionally use each symbol exactly
once. -/
def splice (p q : Equiv.Perm I) (A : Finset I) (i : I) := if i ∈ A then q i else p i

/-- **Permutation descendants with separate mismatch budgets.** Let $D$ consist of
the coordinates at which the parents differ. Switching to the second parent on a subset
of $D$ gives a permutation exactly when membership in the subset is unchanged by the
relative permutation taking $i$ to $p^{-1}(q(i))$. Every permutation descendant occurs
in this way with a unique switch set. Its distances from the two parents are the size
of that set and its complement in $D$. Thus the two budgets restrict the size of an
invariant set rather than allowing arbitrary independent choices of coordinates.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, words and substitution distance, pp. 132–134. Vadhan defines coordinate disagreement for
codewords. The cycle restriction and budget characterization for permutation-valued parental
reports are proved here. -/
theorem characterize (p q : Equiv.Perm I) (a b : ℕ) :
    let D := univ.filter (fun i ↦ p i≠q i); let σ := q.trans p.symm
    let closed := fun A : Finset I ↦ ∀ i,i ∈ A ↔ σ i ∈ A
    let S := fun (z : I → I) ↦ univ.filter (fun i ↦ z i≠p i)
    (∀ A : Finset I,Function.Bijective (splice p q A) ↔ closed A) ∧
      (∀ z : Equiv.Perm I,(∀ i,z i=p i ∨ z i=q i) →
        S z ⊆ D ∧ closed (S z) ∧ splice p q (S z)=z ∧
        ∀ A : Finset I,A ⊆ D → splice p q A=z → A=S z) ∧
      ((∃ z : Equiv.Perm I,(∀ i,z i=p i ∨ z i=q i) ∧ (S z).card≤a ∧ #{i | z i≠q i}≤b) ↔
        ∃ A : Finset I,A ⊆ D ∧ closed A ∧ A.card≤a ∧ D.card-A.card≤b) := by
  classical
  intro D σ closed S
  have back i : p (σ i)=q i := p.apply_symm_apply _
  have valid (A : Finset I) : Function.Bijective (splice p q A) ↔ closed A := by
    constructor
    · intro h; have forward i (hi : i ∈ A) : σ i ∈ A := by
        by_contra bad; have eq : splice p q A i=splice p q A (σ i) := by simp [splice,hi,bad,back]
        exact bad (h.1 eq ▸ hi)
      have sub : A.map σ.toEmbedding ⊆ A := by
        intro j hj; obtain ⟨i,hi,rfl⟩ := mem_map.mp hj; exact forward i hi
      have same := eq_of_subset_of_card_le sub (by simp)
      intro i; refine ⟨forward i,?_⟩; intro h; rw [← same] at h
      obtain ⟨k,mem,eq⟩ := mem_map.mp h; exact σ.injective eq ▸ mem
    · intro stay; apply (Finite.injective_iff_bijective).mp; intro i j eq
      by_cases hi : i ∈ A <;> by_cases hj : j ∈ A
      · apply q.injective; simpa only [splice,ite_eq_left hi,ite_eq_left hj] using eq
      · have z : σ i=j := p.injective (by
          simpa only [splice,ite_eq_left hi,ite_eq_right hj,back] using eq)
        exact False.elim (hj (z ▸ (stay i).mp hi))
      · have z : i=σ j := p.injective (by
          simpa only [splice,ite_eq_right hi,ite_eq_left hj,back] using eq)
        exact False.elim (hi (z ▸ (stay j).mp hj))
      · apply p.injective; simpa only [splice,ite_eq_right hi,ite_eq_right hj] using eq
  have base (z : Equiv.Perm I) (adm : ∀ i,z i=p i ∨ z i=q i) :
      S z ⊆ D ∧ splice p q (S z)=z := by
    have use i (hi : i ∈ S z) : z i=q i := (adm i).resolve_left (mem_filter.mp hi).2
    constructor
    · intro i hi; exact mem_filter.mpr ⟨mem_univ _,fun eq ↦
        (mem_filter.mp hi).2 ((use i hi).trans eq.symm)⟩
    · funext i; by_cases m : i ∈ S z
      · simp [splice,m,use i m]
      · have eq : z i=p i := by by_contra ne; exact m (mem_filter.mpr ⟨mem_univ _,ne⟩)
        simp [splice,m,eq]
  have support (A : Finset I) (sub : A ⊆ D) : S (splice p q A)=A ∧
      univ.filter (fun i ↦ splice p q A i≠q i)=D \ A := by
    constructor <;> ext i <;> by_cases m : i ∈ A
    · simpa [S,splice,m] using Ne.symm (mem_filter.mp (sub m)).2
    · simp [S,splice,m]
    · simp [D,splice,m]
    · simp [D,splice,m]
  refine ⟨valid,?_,?_⟩
  · intro z adm; obtain ⟨sub,eq⟩ := base z adm
    have bij : Function.Bijective (splice p q (S z)) := by rw [eq]; exact z.bijective
    exact ⟨sub,(valid _).mp bij,eq,fun A s g ↦ by rw [← g,(support A s).1]⟩
  · constructor
    · rintro ⟨z,adm,sz,sz'⟩; obtain ⟨sub,eq⟩ := base z adm
      have r := congrArg Finset.card (support _ sub).2; rw [eq,card_sdiff_of_subset sub] at r
      have bij : Function.Bijective (splice p q (S z)) := by rw [eq]; exact z.bijective
      exact ⟨_,sub,(valid _).mp bij,sz,by omega⟩
    · rintro ⟨A,sub,cl,l,r⟩; let z := Equiv.ofBijective _ ((valid A).mpr cl)
      have data := support A sub
      refine ⟨z,fun i ↦ by dsimp [z,splice]; split_ifs <;> simp,?_,?_⟩
      · change (S (splice p q A)).card≤a; rwa [data.1]
      · change (univ.filter (fun i ↦ splice p q A i≠q i)).card≤b
        rwa [data.2,card_sdiff_of_subset sub]

end MathlibExt.InformationTheory.PermutationDescendantCycleBudgets
