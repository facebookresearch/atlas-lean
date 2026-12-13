/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic

/-!
# Invisible tag subsets for two-way mass migrations

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.2, p. 180. Vadhan uses equality of independent outputs to measure collisions. Here an anonymous
histogram of their mass values is augmented with one tag on selected labels.
-/

@[expose] public section
namespace MathlibExt.Probability.BalancedTagCollisionExtremizer
open Finset

/-- **Blindness of one extra tag bit on named mass moves across a cut.**
The common index records named moves, with reverse moves in $G$ and all
others forward. Each index has a low-side endpoint and a high-side endpoint
in the two disjoint classes of observable mass values. Encode the tag set by
$S$, complementing the tag bit on reverse moves. Tagged forward and reverse
moves are then $S\setminus G$ and $G\setminus S$. Their anonymous endpoint
histograms match on each side exactly when the tagged channel sees no change
on either side. This encoding is bijective on all possible tag choices.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.2, p. 180. Vadhan compares independent output collisions. Here we consider the information
retained by tagging selected entries of an anonymous mass histogram. -/
def blind {I A B : Type*} [DecidableEq I] (G S : Finset I) (a : I → A) (b : I → B) : Prop :=
  ((S\G).val.map a=(G\S).val.map a) ∧ ((S\G).val.map b=(G\S).val.map b)

private theorem flatMap {I A : Type*} (S : Finset I) (f : I → A) (v : A) (h : ∀ i ∈ S, f i = v) :
    S.val.map f=Multiset.replicate S.card v := by
  calc S.val.map f=S.val.map (Function.const I v) := Multiset.map_congr rfl h
       _=_ := Multiset.map_const _ _

/-- **Only reciprocal moves on the same two endpoints attain the central-binomial blind count.**
There are $2k$ named moves on a finite roster, exactly $k$ in each direction,
with $k>0$. Endpoints may repeat without restriction inside their low or high
class. Among all tag subsets at most the middle binomial coefficient leave
both tagged histograms unchanged. Equality is equivalent to one common low
endpoint and one common high endpoint across all moves. Consequently any
variation in either endpoint strictly reduces blindness even though equal
numbers cross in both directions. Unrestricted constant endpoint maps attain
the bound whenever both endpoint types have an element.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.2, p. 180. Vadhan treats coincidences of independent labels. This counting result measures
when a named tag can separate two opposite anonymous mass flows. -/
theorem extremal {I A B : Type*} [Fintype I] [DecidableEq I]
    (G : Finset I) (a : I → A) (b : I → B) (k : ℕ) (pk : 0 < k)
    (half : G.card = k) (size : Fintype.card I = 2 * k) :
    let count := ((univ : Finset I).powerset.filter
      (fun S ↦ @decide (blind G S a b) (Classical.propDecidable _))).card
    count≤(2*k).choose k ∧ (count=(2*k).choose k ↔ ∃ x y,∀ i,a i=x ∧ b i=y) := by
  classical
  let U := (univ : Finset I)
  let ok := U.powerset.filter (fun S ↦ @decide (blind G S a b) (Classical.propDecidable _))
  let band := U.powersetCard k
  intro count
  have mem S : S∈ok ↔ blind G S a b := by simp [ok,U]
  have rank : band.card=(2*k).choose k := by simp [band,U,size]
  have sub : ok⊆band := by
    intro S hs; have eq := congrArg Multiset.card ((mem S).mp hs).1
    simp only [Multiset.card_map] at eq; change (S\G).card=(G\S).card at eq
    have c := card_sdiff_add_card_inter S G; have d := card_sdiff_add_card_inter G S
    rw [inter_comm G S] at d; exact mem_powersetCard.mpr ⟨subset_univ _,by omega⟩
  change ok.card≤_ ∧ (ok.card=_ ↔ _); rw [←rank]; refine ⟨card_le_card sub,⟨?_,?_⟩⟩
  · intro eq; have same := eq_of_subset_of_card_le sub eq.ge
    have cross (i j : I) (hi : i∉G) (hj : j∈G) : a i=a j ∧ b i=b j := by
      let S := insert i (G.erase j)
      have e : i≠j := fun h ↦ hi (h ▸ hj)
      have s : S∈band := mem_powersetCard.mpr ⟨subset_univ _,by
        dsimp [S]
        rw [card_insert_of_notMem (fun h ↦ hi (mem_erase.mp h).2),card_erase_of_mem hj,half]
        omega⟩
      have forward : S\G={i} := by ext z; by_cases iz : z=i <;> simp [S,iz,hi]
      have reverse : G\S={j} := by ext z; by_cases jz : z=j <;> simp [S,jz,Ne.symm e,hj]; grind
      have h := (mem S).mp (same ▸ s); dsimp only [blind] at h; simpa [forward,reverse] using h
    obtain ⟨j,hj⟩ := card_pos.mp (half ▸ pk)
    have out : Gᶜ.Nonempty := card_pos.mp (by rw [card_compl,size,half]; omega)
    obtain ⟨i,hi⟩ := out; have ni : i∉G := mem_compl.mp hi
    refine ⟨a j,b j,fun z ↦ ?_⟩; by_cases hz : z∈G
    · have l := cross i z ni hz; have r := cross i j ni hj
      exact ⟨l.1.symm.trans r.1,l.2.symm.trans r.2⟩
    · exact cross z j hz hj
  · rintro ⟨x,y,flat⟩; congr 1; apply le_antisymm sub; intro S hs; apply (mem S).mpr
    have balance : (S\G).card=(G\S).card :=
      card_sdiff_comm ((mem_powersetCard.mp hs).2.trans half.symm)
    have L (T : Finset I) := flatMap T a x (fun i _ ↦ (flat i).1)
    have R (T : Finset I) := flatMap T b y (fun i _ ↦ (flat i).2)
    dsimp only [blind]; rw [L,L,R,R,balance]; exact ⟨rfl,rfl⟩

end MathlibExt.Probability.BalancedTagCollisionExtremizer
