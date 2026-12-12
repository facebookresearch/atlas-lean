/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Tactic

/-!
# Exact collision partitions of random tables

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2–3.5.3, Definition 3.21, p. 64 and static dictionary example, p. 67. Vadhan bounds pair
collisions for a dictionary. The full equivalence-pattern fibers and their injection enumeration
are derived here for unrestricted tables.
-/

@[expose] public section
namespace MathlibExt.Probability.PrescribedHashCollisionPartition
open Finset
variable {I C B : Type*}

/-- **Exact collision pattern.** The key labeling specifies partition classes. A table
realizes it when two keys hash together exactly when they have the same label. Requiring
only the forward implication from equal labels would allow unwanted extra collisions.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2–3.5.3, Definition 3.21, p. 64 and static dictionary example, p. 67. Vadhan describes a
family of hash functions on keys. The event of a whole specified partition is local. -/
def Realizes (π : I → C) (h : I → B) := ∀ i j, h i=h j ↔ π i=π j

/-- **A collision pattern is an injective naming of classes.** Given any surjection
labeling the nonempty classes, realizing tables are in bijection with embeddings of class
labels into bucket labels. This remains valid for empty types, and needs no equiprobability
assumption until it is used to count tables.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2–3.5.3, Definition 3.21, p. 64 and static dictionary example, p. 67. The textbook seeks
collision-free tables on stored keys. Here collisions within a prescribed class are required and
those across classes are forbidden. -/
noncomputable def naming (π : I → C) (onto : Function.Surjective π) :
    {h : I → B // Realizes π h} ≃ (C ↪ B) := by
  classical
  choose rep hr using onto
  exact {
    toFun := fun h ↦ ⟨fun c ↦ h.val (rep c),fun {a b} e ↦ by
      simpa only [hr] using (h.property _ _).mp e⟩
    invFun := fun e ↦ ⟨fun i ↦ e (π i),fun i j ↦ e.injective.eq_iff⟩
    left_inv := fun h ↦ Subtype.ext (funext (fun i ↦ (h.property _ _).mpr (hr (π i))))
    right_inv := fun e ↦ Function.Embedding.ext (fun c ↦ by simp [hr]) }

open Classical in
/-- **Exact pattern count and one-key extension.** For a finite key partition with $k$
nonempty classes and $q$ finite buckets, the number of unrestricted tables realizing it is
the falling factorial $(q)_k$. Once one realizing table is given, exactly one choice for
a fresh key joins any particular existing class and exactly $q-k$ choices start a new class.
Under completely random hashing, divide counts by the relevant number of equally likely
tables. Pairwise independence alone is not enough for this exact occupancy law.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2–3.5.3, Definition 3.21, p. 64 and static dictionary example, p. 67. Vadhan bounds the
chance of some collision. The exact probability of a specified equivalence pattern is derived
here by labeling the classes. -/
theorem count [Fintype I] [Fintype C] [Fintype B] (π : I → C) (onto : Function.Surjective π) :
    #{h : I → B | Realizes π h} = (Fintype.card B).descFactorial (Fintype.card C) ∧
      ∀ h : I → B, Realizes π h → (#{b : B | ∀ i,h i ≠ b} = Fintype.card B-Fintype.card C ∧
        ∀ c : C, #{b : B | ∀ i,h i=b ↔ π i=c} = 1) := by
  classical
  constructor
  · rw [← Fintype.card_subtype]
    simpa [Fintype.card_embedding_eq] using Fintype.card_congr (naming (B := B) π onto)
  · intro h ok
    let e := naming π onto ⟨h,ok⟩
    have he i : e (π i)=h i :=
      congrFun (congrArg Subtype.val ((naming π onto).symm_apply_apply ⟨h,ok⟩)) i
    have all : univ.image h=univ.image e := by
      ext b; simp only [mem_image,mem_univ,true_and]; constructor
      · rintro ⟨i,rfl⟩; exact ⟨π i,he i⟩
      · rintro ⟨c,rfl⟩; obtain ⟨i,rfl⟩ := onto c; exact ⟨i,(he i).symm⟩
    constructor
    · have eq : univ.filter (fun b ↦ ∀ i,h i ≠ b) = (univ.image h)ᶜ := by ext; simp
      rw [eq,card_compl,all,card_image_of_injective _ e.injective,card_univ]
    · intro c; have eq : univ.filter (fun b ↦ ∀ i,h i=b ↔ π i=c) = {e c} := by
        ext b; simp only [mem_filter,mem_univ,true_and,mem_singleton]; constructor
        · intro p; obtain ⟨i,hi⟩ := onto c
          exact ((p i).mpr hi).symm.trans ((he i).symm.trans (congrArg e hi))
        · rintro rfl i; rw [← he i]; exact e.injective.eq_iff
      rw [eq,card_singleton]

end MathlibExt.Probability.PrescribedHashCollisionPartition
