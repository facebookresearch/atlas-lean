/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Card
import Mathlib.Tactic

/-!
# Weighted disagreement of pair checks at fixed inventory

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Definition 5.2, p. 133. Vadhan measures coordinate disagreement. These pair checks forget
the names of the two bit values and use unequal query weights.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.FixedInventoryPairCheckRadius
open Finset

/-- **Weighted disagreement of ordered pair checks after a balanced edit.**
On finitely many sites, remove $s$ from the old minority and add $t$ from the old majority. A
pair's equality verdict changes precisely when one endpoint was edited. Thus the unnormalized
query weight is twice the edited mass times the untouched mass. Self-pairs make no contribution.
All weights are positive in the reconstruction problem below.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Definition 5.2, p. 133. Vadhan defines ordinary relative Hamming distance. These
product-weighted pair verdicts and the fixed-inventory rival model are defined here. -/
def distance {I J : Type*} [Fintype I] [Fintype J] (x : I → ℝ) (y : J → ℝ)
    (s : Finset I) (t : Finset J) :=
  let v := (∑ i∈s,x i)+(∑ j∈t,y j)
  2*v*((∑ i,x i)+(∑ j,y j)-v)

private theorem price {I : Type*} (x : I → ℝ)
    (pos : ∀ i, 0 < x i) (a b : Finset I) (sub : a ⊆ b) :
    (∑ i∈a,x i)≤∑ i∈b,x i ∧ ((∑ i∈a,x i)=(∑ i∈b,x i) ↔ a=b) := by
  classical
  refine ⟨sum_le_sum_of_subset_of_nonneg sub (fun i _ _ ↦ (pos i).le),⟨?_,by rintro rfl; rfl⟩⟩
  intro eq; by_contra h; have ss := Finset.ssubset_iff_subset_ne.mpr ⟨sub,h⟩
  obtain ⟨i,hi,ni⟩ := exists_of_ssubset ss
  exact (sum_lt_sum_of_subset sub hi ni (pos i) (fun j _ _ ↦ (pos j).le)).ne eq

/-- **The closest fixed-inventory rival is a light exchange or a heavy near-complement.**
Here both shores are finite, $a,b$ are lightest sites on the two shores and $H$ is a
maximum-weight majority subset of size equal to the minority inventory. Compare the two endpoint
pair costs. Equality holds only at a winning endpoint: one equally light site from each shore,
or the entire minority and a majority subset tied with $H$. This includes ties between the two
constructions and ties among site weights.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Definition 5.2, p. 133. Vadhan compares words by the fraction of disagreeing symbols. This
radius concerns indistinguishability of pair checks, not direct symbol errors. -/
theorem radius {I J : Type*} [Fintype I] [Fintype J]
    (x : I → ℝ) (y : J → ℝ) (a : I) (b : J) (px : ∀ i, 0 < x i) (py : ∀ j, 0 < y j)
    (lx : ∀ i, x a ≤ x i) (ly : ∀ j, y b ≤ y j) (H : Finset J) (sz : H.card = Fintype.card I)
    (heavy : ∀ t : Finset J,t.card=H.card → (∑ j∈t,y j)≤∑ j∈H,y j) :
    let W := (∑ i,x i)+(∑ j,y j); let c := fun v : ℝ ↦ 2*v*(W-v)
    let l := x a+y b; let u := (∑ i,x i)+(∑ j∈H,y j); let D := min (c l) (c u)
    let ok := fun (s : Finset I) (t : Finset J) ↦ s.Nonempty ∧ s.card=t.card
    IsLeast {v | ∃ s t,ok s t ∧ distance x y s t=v} D ∧ ∀ s t,ok s t →
      (distance x y s t=D ↔
        (c l=D ∧ ∃ i j,s={i} ∧ t={j} ∧ x i=x a ∧ y j=y b) ∨
        (c u=D ∧ s=univ ∧ (∑ j∈t,y j)=(∑ j∈H,y j))) := by
  classical
  intro W c l u D ok
  have bounds s t (h : ok s t) : D≤distance x y s t ∧ (distance x y s t=D ↔
      (c l=D ∧ ∃ i j,s={i} ∧ t={j} ∧ x i=x a ∧ y j=y b) ∨
      (c u=D ∧ s=univ ∧ (∑ j∈t,y j)=(∑ j∈H,y j))) := by
    obtain ⟨i,hi⟩ := h.1; obtain ⟨j,hj⟩ := card_pos.mp (h.2 ▸ card_pos.mpr h.1)
    have L := price x px {i} s (singleton_subset_iff.mpr hi)
    have R := price y py {j} t (singleton_subset_iff.mpr hj)
    simp only [sum_singleton] at L R
    have U := price x px s univ (subset_univ _)
    obtain ⟨T,sub,_,size⟩ := exists_subsuperset_card_eq (subset_univ t)
      (show t.card≤H.card by rw [←h.2,sz]; exact card_le_univ _) (card_le_univ H)
    have V := (price y py t T sub).1.trans (heavy T size)
    let v := (∑ i∈s,x i)+(∑ j∈t,y j)
    have lo : l≤v := add_le_add ((lx i).trans L.1) ((ly j).trans R.1)
    have up : v≤u := add_le_add U.1 V
    have low : v=l ↔ ∃ i j,s={i} ∧ t={j} ∧ x i=x a ∧ y j=y b := by
      constructor
      · intro e; change (∑ i∈s,x i)+(∑ j∈t,y j)=x a+y b at e
        exact ⟨i,j,(L.2.mp (by linarith only [e,lx i,ly j,L.1,R.1])).symm,
          (R.2.mp (by linarith only [e,lx i,ly j,L.1,R.1])).symm,
          by linarith only [e,lx i,ly j,L.1,R.1],by linarith only [e,lx i,ly j,L.1,R.1]⟩
      · rintro ⟨i,j,hs,ht,e,f⟩; simp [v,l,hs,ht,e,f]
    have top : v=u ↔ s=univ ∧ (∑ j∈t,y j)=(∑ j∈H,y j) := by
      constructor
      · intro e; change (∑ i∈s,x i)+(∑ j∈t,y j)=(∑ i,x i)+(∑ j∈H,y j) at e
        exact ⟨U.2.mp (by linarith only [e,U.1,V]),by linarith only [e,U.1,V]⟩
      · rintro ⟨hs,ht⟩; simp [v,u,hs,ht]
    have strict (a : l<v) (b : v<u) : D<c v := by
      by_cases side : v+l<W
      · apply lt_of_le_of_lt (min_le_left ..)
        dsimp only [c]
        nlinarith only [mul_pos (sub_pos.mpr a) (sub_pos.mpr side)]
      · apply lt_of_le_of_lt (min_le_right ..)
        dsimp only [c]
        nlinarith only [mul_pos (sub_pos.mpr b)
          (by linarith only [a,b,side] : 0<u+v-W),lo,up]
    exact show D≤c v ∧ (c v=D ↔ (c l=D ∧ _) ∨ (c u=D ∧ _)) from by
      rw [←low,←top]
      rcases lo.eq_or_lt with e|e
      · rw [←e]; exact ⟨min_le_left ..,by grind⟩
      · rcases up.eq_or_lt with f|f
        · rw [f]; exact ⟨min_le_right ..,by grind⟩
        · have gap := strict e f; exact ⟨gap.le,by grind⟩
  refine ⟨⟨?_,?_⟩,fun s t h ↦ (bounds s t h).2⟩
  · by_cases e : c l≤c u
    · exact ⟨{a},{b},⟨singleton_nonempty _,by simp⟩,by simp [distance,D,min_eq_left e,c,l,W]⟩
    · exact ⟨univ,H,⟨⟨a,mem_univ _⟩,by simp [sz]⟩,
        by simp [distance,D,min_eq_right (le_of_not_ge e),c,u,W]⟩
  · rintro v ⟨s,t,h,rfl⟩; exact (bounds s t h).1

end MathlibExt.InformationTheory.FixedInventoryPairCheckRadius
