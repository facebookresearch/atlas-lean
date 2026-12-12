/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic

/-!
# Word confusion under a pooled alphabet

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Hamming distance and received words, pp. 132–134. Vadhan treats common reports with
coordinate substitutions. The common pool mechanism and its induced-edge and clique tests are
proved here.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.PooledAlphabetDisagreementClique
open Finset
variable {I A : Type*} [DecidableEq A]

/-- **Pooled symbol.** Map every symbol in a single selected set to the same fresh
marker and preserve all other symbols with their identities. Both senders use the same set.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Hamming distance and received words, pp. 132–134. Vadhan counts symbol disagreements. The
shared pool channel is defined here. -/
def pool (S : Finset A) (a : A) : Option A := if a ∈ S then none else some a

private theorem balls {B : Type*} [DecidableEq B] (L : Finset I) (x y : I → B) (e f : ℕ) :
    let D := fun u v : I → B ↦ L.filter (fun i ↦ u i≠v i)
    (∃ z,(D x z).card≤e ∧ (D y z).card≤f) ↔ (D x y).card≤e+f := by
  classical
  intro D; constructor
  · rintro ⟨z,a,b⟩; have sub : D x y ⊆ D x z ∪ D y z := by intro i h; simp [D] at *; grind
    exact ((card_le_card sub).trans (card_union_le ..)).trans (Nat.add_le_add a b)
  · intro h; obtain ⟨T,st,sz⟩ := exists_subset_card_eq (min_le_left (D x y).card e)
    let z := fun i ↦ if i ∈ T then y i else x i
    have a : D x z ⊆ T := by intro i hi; by_contra nt; exact (mem_filter.mp hi).2 (by simp [z,nt])
    have b : D y z ⊆ D x y \ T := by
      intro i hi; by_cases t : i ∈ T; · exact False.elim ((mem_filter.mp hi).2 (by simp [z,t]))
      exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp hi).1,fun eq ↦
        (mem_filter.mp hi).2 (by simp [z,t,eq])⟩,t⟩
    refine ⟨z,(card_le_card a).trans (sz.trans_le (min_le_right ..)),(card_le_card b).trans ?_⟩
    rw [card_sdiff_of_subset st,sz]; omega

/-- **Shared reports after pooling and simple-graph extremizers.** On finitely many
read positions the distance saved by pooling is exactly the count of original mismatches
whose two symbols both belong to the pool. The remaining count gives the exact two-budget
common-report test. If distinct read positions encode distinct undirected edges with distinct
endpoints, a pool of size $k$ hides at most $\binom{k}{2}$ disagreements. It reaches that
number precisely when every pair of different pool symbols occurs as an edge.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Hamming distance and received words, pp. 132–134. Vadhan uses common received words to
analyze substitutions. The pooled loss formula and characterization by induced cliques are proved
here. -/
theorem confusion (L : Finset I) (x y : I → A) (S : Finset A) (e f : ℕ) :
    let D := L.filter (fun i ↦ x i≠y i)
    let hidden := D.filter (fun i ↦ x i ∈ S ∧ y i ∈ S)
    let d := fun u v : I → Option A ↦ (L.filter (fun i ↦ u i≠v i)).card
    let pair := fun i ↦ ({x i,y i} : Finset A)
    d (pool S ∘ x) (pool S ∘ y)+hidden.card=D.card ∧
      ((∃ z,d (pool S ∘ x) z≤e ∧ d (pool S ∘ y) z≤f) ↔ D.card≤hidden.card+e+f) ∧
      (Set.InjOn pair L → hidden.card≤S.card.choose 2 ∧
        (hidden.card=S.card.choose 2 ↔ S.powersetCard 2 ⊆ hidden.image pair)) := by
  classical
  intro D hidden d pair
  have keep : L.filter (fun i ↦ pool S (x i)≠pool S (y i))=D \ hidden := by
    ext i; simp only [D,hidden,mem_sdiff,mem_filter]
    by_cases a : x i ∈ S <;> by_cases b : y i ∈ S <;> by_cases eq : x i=y i <;>
      simp_all [pool]
  have sub : hidden ⊆ D := filter_subset ..
  have count : d (pool S ∘ x) (pool S ∘ y)+hidden.card=D.card := by
    dsimp only [d,Function.comp_apply]; rw [keep,card_sdiff_of_subset sub]
    have := card_le_card sub; omega
  refine ⟨count,?_,?_⟩
  · have h : (∃ z,d (pool S ∘ x) z≤e ∧ d (pool S ∘ y) z≤f) ↔ d (pool S ∘ x) (pool S ∘ y)≤e+f :=
      balls L (pool S ∘ x) (pool S ∘ y) e f
    rw [h]; omega
  · intro inj; have inc : hidden.image pair ⊆ S.powersetCard 2 := by
      intro P h; obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      obtain ⟨hd,ix,iy⟩ := mem_filter.mp hi; have ne := (mem_filter.mp hd).2
      apply mem_powersetCard.mpr
      exact ⟨insert_subset ix (singleton_subset_iff.mpr iy),by simp [pair,ne]⟩
    have mono : hidden ⊆ L := sub.trans (filter_subset ..)
    have eq := card_image_of_injOn (s := hidden) (inj.mono mono)
    have le := card_le_card inc; rw [eq,card_powersetCard] at le; refine ⟨le,?_⟩
    constructor
    · intro sz; apply Eq.subset; symm; apply eq_of_subset_of_card_le inc
      rw [eq,card_powersetCard,sz]
    · intro rev; have := card_le_card rev; rw [eq,card_powersetCard] at this; omega

end MathlibExt.InformationTheory.PooledAlphabetDisagreementClique
