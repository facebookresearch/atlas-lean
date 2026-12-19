/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic

/-!
# Confusion of permuted repetitions with a persistent mask

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Definition 5.2 and decoding, pp. 133–134. Vadhan measures the fraction of coordinates where
words disagree. The repeated permutation channel and exact mask-weight criterion are proved here.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.PermutedRepeatMaskConfusion
open Finset
variable {I : Type*} [DecidableEq I]

/-- **Read a reordered binary word through a fixed substitution mask.** The permutation
selects the source bit at a transmitted slot; the noise toggles that slot if it belongs
to the mask. In repeated transmissions only the source permutation changes.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Definition 5.2 and decoding, pp. 133–134. Vadhan measures the fraction of coordinates where
words disagree. Reusing a slot mask across permuted binary copies is modeled here. -/
def readout (x : I → Bool) (A : Finset I) (π : I ≃ I) (i : I) :=
  if i∈A then !(x (π i)) else x (π i)

private theorem localEq (a b : Bool) (P Q : Prop) [Decidable P] [Decidable Q] :
    (if P then !a else a)=(if Q then !b else b) ↔ ((a≠b) ↔ ¬(P ↔ Q)) := by
  cases a <;> cases b <;> by_cases P <;> by_cases Q <;> simp_all

/-- **Exact mask weights for a common transcript of reordered transmissions.** Include
one identity transmission and any supplied family of permutations of a finite slot set.
Two words can yield identical transcripts using one persistent mask of each prescribed
size if and only if every permutation preserves their disagreement indicator, and the two
sizes arise by putting complementary masks on the disagreement slots and the same mask
on the remaining slots. The formula permits unused corruption budget only when the stated
sizes are changed; it characterizes the exact sizes, including zero and the full length.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Definition 5.2 and decoding, pp. 133–134. Vadhan treats substitutions with an error budget.
The invariance and exact-weight constraints under repeated reordering are proved here. -/
theorem criterion [Fintype I] {K : Type*} (π : K → I ≃ I) (x y : I → Bool) (k l : ℕ) :
    let D := univ.filter (fun i ↦ x i≠y i)
    (∃ A B : Finset I,A.card=k ∧ B.card=l ∧
      (∀ i,readout x A (Equiv.refl I) i=readout y B (Equiv.refl I) i) ∧
      ∀ j i,readout x A (π j) i=readout y B (π j) i) ↔
      (∀ j i,(π j i∈D ↔ i∈D)) ∧ ∃ s t : ℕ,s ≤ D.card ∧ t ≤ (univ\D).card ∧
        k=s+t ∧ l=D.card-s+t := by
  classical
  intro D
  have mem i : i∈D ↔ x i≠y i := by simp [D]
  have law (A B : Finset I) (g : I ≃ I) i : readout x A g i=readout y B g i ↔
      (g i∈D ↔ ¬(i∈A ↔ i∈B)) := by rw [mem]; exact localEq ..
  constructor
  · rintro ⟨A,B,ka,lb,h,o⟩
    have base i : i∈D ↔ ¬(i∈A ↔ i∈B) := (law ..).mp (h i)
    have d₁ : B∩D=D\(A∩D) := by ext i; simp only [mem_inter,mem_sdiff]; have := base i; tauto
    have d₂ : B\D=A\D := by ext i; simp only [mem_sdiff]; have := base i; tauto
    have sub : A∩D ⊆ D := inter_subset_right
    refine ⟨fun j i ↦ ((law ..).mp (o j i)).trans (base i).symm,(A∩D).card,(A\D).card,
      card_le_card sub,
      card_le_card (fun i hi ↦ mem_sdiff.mpr ⟨mem_univ i,(mem_sdiff.mp hi).2⟩),?_,?_⟩
    · simpa only [← ka] using (card_inter_add_card_sdiff A D).symm
    · have t := card_inter_add_card_sdiff B D; rw [d₁,d₂,card_sdiff_of_subset sub,lb] at t; omega
  · rintro ⟨inv,s,t,hs,ht,rfl,rfl⟩
    obtain ⟨U,ud,us⟩ := exists_subset_card_eq hs; obtain ⟨V,vd,vt⟩ := exists_subset_card_eq ht
    have vnot i (hv : i∈V) : i∉D := (mem_sdiff.mp (vd hv)).2
    have dis (S : Finset I) (sub : S ⊆ D) : Disjoint S V :=
      disjoint_left.mpr fun i a b ↦ vnot i b (sub a)
    let A := U∪V; let B := (D\U)∪V
    have masks i : i∈D ↔ ¬(i∈A ↔ i∈B) := by
      simp only [A,B,mem_union,mem_sdiff]; have := @vnot i
      have h : i∈U → i∈D := fun u ↦ ud u; tauto
    refine ⟨A,B,?_,?_,fun i ↦ (law ..).mpr (masks i),
      fun j i ↦ (law ..).mpr ((inv j i).trans (masks i))⟩
    · dsimp [A]; rw [card_union_of_disjoint (dis _ ud),us,vt]
    · dsimp [B]; rw [card_union_of_disjoint (dis _ sdiff_subset),card_sdiff_of_subset ud,us,vt]

end MathlibExt.InformationTheory.PermutedRepeatMaskConfusion
