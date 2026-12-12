/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# Testing exchangeable inputs with distinct adaptive probes

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Computational Problem 2.23 and Proposition 2.25, pp. 24–25; §7.1.1, Definition 7.1, p.
214. Vadhan treats bounded-query oracle averages and computational tests. The finite exchangeable
transcript law below describes a query-limited model, not a computational pseudorandomness
theorem.
-/

@[expose] public section
namespace MathlibExt.Probability.ExchangeableTranscriptQueryLaw
open Finset
variable {I : Type*} [Fintype I] [DecidableEq I] {r : ℕ}

/-- **Mass of one ordered answer transcript.** A bit population is the set of its one
coordinates. Its mass here is determined by its size, as for any coordinate-exchangeable
law. For a fixed ordered response transcript, represented by its one positions, the query
path specifies an injective list of coordinates. Sum over populations consistent with the
positive and negative answers on that path.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Computational Problem 2.23 and Proposition 2.25, pp. 24–25; §7.1.1, Definition 7.1, p.
214. Vadhan gives a query model for estimating an oracle average. This transcript probability is
specialized to exchangeable Boolean populations. -/
noncomputable def prob (w : ℕ → ℝ) (path : Fin r ↪ I) (b : Finset (Fin r)) :=
  ∑ S : Finset I with ∀ j, (path j ∈ S ↔ j ∈ b),w S.card

/-- **A path's weight depends on its number of ones only.** For any finite Boolean
population, write $w_k$ for the probability of each specific size-$k$ support, not the
whole layer. After $r$ distinct inspections a particular transcript with $b$ ones has
mass obtained by summing over the number of uninspected ones. In a deterministic adaptive
tree the query list may depend on the transcript; for each leaf it is fixed, so the same
formula works as for a fixed list. Signed weights also satisfy this counting identity.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Computational Problem 2.23 and Proposition 2.25, pp. 24–25; §7.1.1, Definition 7.1, p.
214. The source studies oracle queries but does not give this hypergeometric transcript
comparison. Here the assumption is exchangeability and no repeated sites. -/
theorem leaf (w : ℕ → ℝ) (path : Fin r ↪ I) (b : Finset (Fin r)) :
    prob w path b =
      ∑ k ∈ range (Fintype.card I-r+1),((Fintype.card I-r).choose k : ℝ)*w (b.card+k) := by
  classical
  let U := univ.image path; let B := b.image path
  have sub : B ⊆ U := image_subset_image (subset_univ _)
  have ub : U.card=r := by simp [U,card_image_of_injective _ path.injective]
  have bs : B.card=b.card := card_image_of_injective _ path.injective
  let C := univ.filter (fun S : Finset I ↦ ∀ j, (path j ∈ S ↔ j ∈ b))
  have compatible S : S ∈ C ↔ S ∩ U=B := by
    simp only [C,mem_filter,mem_univ,true_and]; constructor
    · intro ok; ext i; constructor
      · intro h; obtain ⟨j,_,e⟩ := mem_image.mp (mem_inter.mp h).2; subst i
        exact mem_image.mpr ⟨j,(ok j).mp (mem_inter.mp h).1,rfl⟩
      · intro h; obtain ⟨j,hj,rfl⟩ := mem_image.mp h
        exact mem_inter.mpr ⟨(ok j).mpr hj,mem_image.mpr ⟨j,mem_univ _,rfl⟩⟩
    · intro eq j; have z := Finset.ext_iff.mp eq (path j); simpa [U,B,path.injective.eq_iff] using z
  have images : C=Uᶜ.powerset.image (B ∪ ·) := by
    ext S; rw [compatible,mem_image]; constructor
    · intro h
      refine ⟨S \ U,mem_powerset.mpr (fun i hi ↦ mem_compl.mpr (mem_sdiff.mp hi).2),?_⟩
      ext i; have e := Finset.ext_iff.mp h i; simp only [mem_union,mem_sdiff,mem_inter] at *; tauto
    · rintro ⟨T,ht,rfl⟩; ext i; have dis := mem_powerset.mp ht; simp only [mem_inter,mem_union]
      have a : i ∈ B → i ∈ U := fun h ↦ sub h
      have d : i ∈ T → i ∉ U := fun h ↦ mem_compl.mp (dis h); tauto
  have sizeT : Uᶜ.card=Fintype.card I-r := by rw [card_compl,ub]
  have dis T (ht : T ∈ Uᶜ.powerset) : Disjoint B T := disjoint_left.mpr fun i hb hi ↦
     (mem_compl.mp (mem_powerset.mp ht hi)) (sub hb)
  have inj : Set.InjOn (B ∪ ·) (Uᶜ.powerset : Set (Finset I)) := by
    intro T ht V hv e; ext i; have eq := Finset.ext_iff.mp e i; simp only [mem_union] at eq
    by_cases h : i ∈ B
    · have n := disjoint_left.mp (dis T ht) h; have m := disjoint_left.mp (dis V hv) h; simp [n,m]
    · simpa [h] using eq
  change (∑ S ∈ C,w S.card)=_; rw [images,sum_image inj]
  have maps : Set.MapsTo Finset.card (Uᶜ.powerset : Set (Finset I))
      ↑(range (Fintype.card I-r+1)) := by
    intro T ht; apply mem_range.mpr; have e := card_le_card (mem_powerset.mp ht); omega
  rw [← sum_fiberwise_of_maps_to maps]; apply sum_congr rfl; intro k hk
  have sets : Uᶜ.powerset.filter (fun T ↦ T.card=k) = Uᶜ.powersetCard k := by ext; simp
  rw [sets]; have eq := sum_eq_card_nsmul (s := Uᶜ.powersetCard k) (f := fun T ↦ w (B ∪ T).card)
    (b := w (b.card+k)) (by
      intro T ht; obtain ⟨s,c⟩ := mem_powersetCard.mp ht
      rw [card_union_of_disjoint (dis T (mem_powerset.mpr s)),bs,c])
  simpa [card_powersetCard,sizeT,nsmul_eq_mul] using eq

/-- **All distinct-query trees yield the same transcript distance.** For two finite
exchangeable bit laws, the half absolute difference summed over ordered answer transcripts
is unchanged by replacing the path at each leaf by one fixed injective query list. Thus
adaptivity cannot improve the best event-test advantage at this budget. Indeed, counts of
ones alone suffice: transcripts with the same weight have the same likelihood under each
law. For probabilistic interpretation both input tables must be nonnegative and normalized.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Computational Problem 2.23 and Proposition 2.25, pp. 24–25; §7.1.1, Definition 7.1, p.
214. Vadhan defines computational indistinguishability by tests. This is an exact distributional
comparison for distinct-query access to exchangeable inputs only. -/
theorem invariant (p q : ℕ → ℝ) (paths : Finset (Fin r) → Fin r ↪ I) (fixed : Fin r ↪ I) :
    (∑ b : Finset (Fin r),|prob p (paths b) b-prob q (paths b) b|)/2 =
      (∑ b : Finset (Fin r),|prob p fixed b-prob q fixed b|)/2 := by simp_rw [leaf]

end MathlibExt.Probability.ExchangeableTranscriptQueryLaw
