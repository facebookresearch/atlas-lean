/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic

/-!
# Parent identification from all binary Hamming midpoints

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Definition 5.2 and decoding, pp. 133–134. Vadhan measures the fraction of coordinates where
words disagree. The set-valued inverse for binary midpoint reports is proved here.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.BinaryMidpointParentIdentification
open Finset
variable {I : Type*}

/-- **Binary report halfway from a reference to its flip on a finite set.** Outside
the disagreement set the report agrees with the reference. Inside, exactly half the bits
are changed. Thus it lies on a shortest path between the two binary parents and has equal
distance from each of them.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Definition 5.2 and decoding, pp. 133–134. Vadhan measures the fraction of coordinates where
words disagree. This exact middle layer of a binary interval is defined here. -/
def middle (x : I → Bool) (D : Finset I) (r : I → Bool) :=
  (∀ i,i∉D → r i=x i) ∧ 2*(D.filter (fun i ↦ r i≠x i)).card=D.card

private def flip [DecidableEq I] (x : I → Bool) (S : Finset I) (i : I) :=
  if i∈S then !(x i) else x i

private theorem make [DecidableEq I] (x : I → Bool) (D S : Finset I) (sub : S ⊆ D)
    (half : 2 * S.card = D.card) :
    middle x D (flip x S) := by
  refine ⟨fun i hi ↦ by have hn : i∉S := fun h ↦ hi (sub h); simp [flip,hn],?_⟩
  have eq : D.filter (fun i ↦ flip x S i≠x i)=S := by
    ext i; by_cases h : i∈S <;> simp [flip,h,sub]
  rw [eq]; exact half

/-- **All binary midpoint reports identify the unordered parents.** Consider two
reference words with possibly different finite even disagreement sets, including empty
sets. Their midpoint reports are identical exactly when the sets agree, the references
agree outside that set, and the references either agree throughout it or are opposite
throughout it. Equivalently one may exchange the two parents but cannot reorient only
part of their disagreement set.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Definition 5.2 and decoding, pp. 133–134. Vadhan treats distance and decoding for finite
words. Recovery from the entire middle layer and the uniqueness up to exchange are proved here.
-/
theorem identify (x y : I → Bool) (D F : Finset I) (k l : ℕ)
    (dk : D.card = 2 * k) (fl : F.card = 2 * l) :
    (∀ r,middle x D r ↔ middle y F r) ↔ D=F ∧ (∀ i,i∉D → x i=y i) ∧
      ((∀ i∈D,x i=y i) ∨ ∀ i∈D,x i≠y i) := by
  classical
  have two (a : I → Bool) (S : Finset I) (m : ℕ) (h : S.card=2*m) :
      ∃ r t,middle a S r ∧ middle a S t ∧ ∀ i∈S,r i≠t i := by
    obtain ⟨U,sub,sz⟩ := exists_subset_card_eq (s := S) (by omega : m ≤ S.card)
    refine ⟨flip a U,flip a (S\U),make _ _ _ sub (by omega),make _ _ _ sdiff_subset ?_,?_⟩
    · rw [card_sdiff_of_subset sub]; omega
    · intro i hi; by_cases mem : i∈U <;> simp [flip,hi,mem]
  constructor
  · intro fit
    obtain ⟨r,t,hr,ht,diff⟩ := two x D k dk
    obtain ⟨u,v,hu,hv,diff'⟩ := two y F l fl
    have same : D=F := by
      ext i; constructor
      · intro d; by_contra f
        exact diff i d (((fit r).mp hr).1 i f |>.trans (((fit t).mp ht).1 i f).symm)
      · intro f; by_contra d
        exact diff' i f (((fit u).mpr hu).1 i d |>.trans (((fit v).mpr hv).1 i d).symm)
    subst F; refine ⟨rfl,fun i hi ↦ (hr.1 i hi).symm.trans (((fit r).mp hr).1 i hi),?_⟩
    by_cases all : ∀ i∈D,x i=y i; · exact Or.inl all
    right; push Not at all; obtain ⟨i,hi,ne⟩ := all; intro j hj; by_contra agree
    have ij : i≠j := fun eq ↦ ne (eq ▸ agree)
    let G := (D.erase i).erase j
    have gj : j∈D.erase i := mem_erase.mpr ⟨ij.symm,hj⟩
    have gi : i∉G := by simp [G]
    have gj' : j∉G := by simp [G]
    have gd : G.card=D.card-2 := by simp only [G,card_erase_of_mem gj,card_erase_of_mem hi]; omega
    obtain ⟨T,sub,sz⟩ := exists_subset_card_eq (s := G) (by omega : k-1 ≤ G.card)
    have kg : 0 < k := by by_contra! h; have e := card_pos.mpr ⟨i,hi⟩; omega
    have td : T ⊆ D := sub.trans ((erase_subset ..).trans (erase_subset ..))
    have mk (n : I) (hn : n∈D) (ng : n∉G) : middle x D (flip x (insert n T)) := by
      apply make _ _ _ (insert_subset hn td); rw [card_insert_of_notMem (fun h ↦ ng (sub h))]; omega
    let R := flip x (insert i T); let U := flip x (insert j T)
    have rh := ((fit R).mp (mk i hi gi)).2; have uh := ((fit U).mp (mk j hj gj')).2
    have whole : insert i (insert j G)=D := by
      rw [show insert j G=D.erase i from insert_erase gj,insert_erase hi]
    have insI : i∉insert j G := by simp [ij,gi]
    have common : G.filter (fun z ↦ R z≠y z)=G.filter (fun z ↦ U z≠y z) := by
      ext z; by_cases hz : z∈G
      · have zi : z≠i := fun eq ↦ gi (eq ▸ hz); have zj : z≠j := fun eq ↦ gj' (eq ▸ hz)
        simp [R,U,flip,zi,zj]
      · simp [hz]
    have vals : R i=y i ∧ R j=y j ∧ U i≠y i ∧ U j≠y j := by
      have it : i∉T := fun h ↦ gi (sub h); have jt : j∉T := fun h ↦ gj' (sub h)
      have bits (u v : Bool) (h : u≠v) : (!u)=v := by cases u <;> cases v <;> simp_all
      simp only [R,U,flip,mem_insert,ij,ij.symm,it,jt,or_self,or_false,ite_true,ite_false,
        eq_self,bits _ _ ne,agree,true_and]
      exact ⟨ne,by cases y j <;> decide⟩
    have counts (f : I → Bool) : (D.filter (fun z ↦ f z≠y z)).card=
        (G.filter (fun z ↦ f z≠y z)).card+
          (if f i≠y i then 1 else 0)+(if f j≠y j then 1 else 0) := by
      rw [← whole,card_filter]; rw [sum_insert insI,sum_insert gj',card_filter]; omega
    rw [counts,common] at rh; rw [counts] at uh; simp [vals] at rh uh; omega
  · rintro ⟨rfl,off,sgn⟩ r; have fixed : (∀ i,i∉D → r i=x i) ↔ ∀ i,i∉D → r i=y i := by
      constructor <;> intro h i hi <;> simpa [off i hi] using h i hi
    unfold middle; rw [fixed]; rcases sgn with eq|anti
    · have same : D.filter (fun i ↦ r i≠x i)=D.filter (fun i ↦ r i≠y i) := by
        ext i; by_cases h : i∈D <;> simp [h,eq]
      rw [same]
    · have opp : D.filter (fun i ↦ r i≠y i)=D\D.filter (fun i ↦ r i≠x i) := by
        ext i; by_cases h : i∈D
        · have ne := anti i h
          have iffBit (a b c : Bool) (ab : a≠b) : (c≠b ↔ c=a) := by
            cases a <;> cases b <;> cases c <;> simp_all
          simp [h,iffBit _ _ _ ne]
        · simp [h]
      rw [opp,card_sdiff_of_subset (filter_subset ..)]
      have le := card_filter_le D (fun i ↦ r i≠x i); apply and_congr_right; intro _; omega

end MathlibExt.InformationTheory.BinaryMidpointParentIdentification
