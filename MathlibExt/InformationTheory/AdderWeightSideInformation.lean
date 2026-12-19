/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic

namespace InformationTheory
open Finset

/-- **Weight side information for two binary words observed through an adder.**
The coordinate sums identify a set $D$ of double ones and a disjoint set $M$ of mixed
positions. If the first sender's weight is $|D|+k$, the number of ordered word pairs
consistent with the observation is exactly $\binom{|M|}{k}$, including zero for impossible
weights. The compatible first-word choices are in bijection with the $k$-subsets of $M$;
the partner word is then determined. On this fiber, a noiseless helper alphabet with $N$
labels permits exact recovery of the ordered pair if and only if $N$ is at least the count.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, §11.5, pp. 222–224 (side information at the decoder).
Proved here: the weight-conditioned adder fiber and exact helper-alphabet threshold.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem adder_weight_side_information {X : Type*} [Fintype X] [DecidableEq X]
    (D M : Finset X) (dis : Disjoint D M) (k : ℕ) :
    let F := (univ : Finset (Finset X × Finset X)).filter fun z =>
      z.1 ∩ z.2=D ∧ z.1 ∪ z.2=D ∪ M ∧ z.1.card=D.card+k
    let enc := fun T : Finset X => (D ∪ T,D ∪ (M \ T))
    (M.powersetCard k).image enc = F ∧ F.card = M.card.choose k ∧
      ∀ N : ℕ, (Nonempty (↥F ↪ Fin N) ↔ M.card.choose k ≤ N) := by
  classical
  intro F enc
  have disj (T : Finset X) (h : T ⊆ M) : Disjoint D T := dis.mono_right h
  have back (T : Finset X) (h : T ⊆ M) : (D ∪ T) \ D = T := by
    ext i; simp only [mem_sdiff,mem_union]
    have ban : i ∈ D → i ∉ T := fun hD => disjoint_left.mp (disj T h) hD; tauto
  have hit : (M.powersetCard k).image enc = F := by
    ext z; simp only [F,mem_image,mem_powersetCard,mem_filter,mem_univ,true_and]
    constructor
    · rintro ⟨T,⟨h,sz⟩,rfl⟩; dsimp only [enc]; refine ⟨?_,?_,?_⟩
      · ext i; simp only [mem_inter,mem_union,mem_sdiff]; tauto
      · ext i; simp only [mem_union,mem_sdiff]; have sub : i ∈ T → i ∈ M := fun hi => h hi; tauto
      · rw [card_union_of_disjoint (disj T h),sz]
    · rcases z with ⟨a,b⟩; rintro ⟨inter,uni,sz⟩
      have mbr i := Finset.ext_iff.mp uni i
      have both i := Finset.ext_iff.mp inter i
      simp only [mem_union,mem_inter] at mbr both
      have eqD : D ⊆ a := fun _ hi => ((both _).mpr hi).1
      have sub : a \ D ⊆ M := by intro i hi; simp only [mem_sdiff] at hi; specialize mbr i; tauto
      refine ⟨a \ D,⟨sub,?_⟩,?_⟩
      · rw [card_sdiff_of_subset eqD,sz]; omega
      · apply Prod.ext <;> ext i <;> simp only [enc,mem_union,mem_sdiff]
        · specialize both i; tauto
        · specialize both i; specialize mbr i
          have ban : i ∈ D → i ∉ M := fun hD => disjoint_left.mp dis hD; tauto
  have card : F.card=M.card.choose k := by
    rw [←hit,card_image_of_injOn,card_powersetCard]
    intro A ha B hb eq
    have e := congrArg (fun z : Finset X × Finset X => z.1 \ D) eq
    change (D ∪ A) \ D = (D ∪ B) \ D at e
    rwa [back A (mem_powersetCard.mp ha).1,back B (mem_powersetCard.mp hb).1] at e
  refine ⟨hit,card,?_⟩; intro N
  rw [Function.Embedding.nonempty_iff_card_le,Fintype.card_coe,Fintype.card_fin,card]

end InformationTheory
