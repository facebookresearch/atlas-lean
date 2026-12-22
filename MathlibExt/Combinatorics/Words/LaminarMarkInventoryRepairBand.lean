/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-! # Mark counts after losing hierarchical word measurements -/

@[expose] public section
namespace MarkBand
open Finset

/-- **Two words agree at the retained count measurements.**
A word is identified with its set of marked positions. The whole-word count is
one of the retained readings, but the additional target set need not be a node
in the measurement hierarchy.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, indices and subsequences, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies word positions. The measurement equivalence is local. Defined here. -/
def fit {I : Type*} [DecidableEq I] (E : Finset (Finset I)) (u v : Finset I) :=
  ∀ X ∈ E,(u ∩ X).card=(v ∩ X).card

/-- **The target count fills a complete band computed from the smallest retained blocks.**
If overlapping retained sets are nested, assign each position to its smallest
retained set. Within each resulting cell the total number of marks is fixed,
but their positions are arbitrary. In particular the attainable target counts
are exactly the interval between the two sums of cell bounds. A target may cut
across many branches of the hierarchy. Empty cells contribute zero to both sums.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, indices and subsequences, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source supplies
indexed binary words. The full count band after report loss is local. Proved here. -/
theorem band {I : Type*} [Fintype I] [DecidableEq I] (E : Finset (Finset I)) (u T : Finset I)
    (root : univ ∈ E) (tree : ∀ X ∈ E, ∀ Y ∈ E, X ⊆ Y ∨ Y ⊆ X ∨ Disjoint X Y) :
    ∃ cell : I → Finset I,(∀ i,cell i ∈ E ∧ i ∈ cell i ∧ ∀ Y ∈ E,i ∈ Y → cell i⊆Y) ∧
      let part := fun (w : Finset I) C => w.filter (fun i => cell i=C)
      (∀ v,fit E u v ↔ ∀ C ∈ E,(part u C).card=(part v C).card) ∧
        ∀ n,(∃ v,fit E u v ∧ (v ∩ T).card=n) ↔
          (∑ C ∈ E,((part u C).card-(part Tᶜ C).card))≤n ∧
            n≤(∑ C ∈ E,min (part u C).card (part T C).card) := by
  classical
  have chain i : ∃ C ∈ E,i ∈ C ∧ ∀ Y ∈ E,i ∈ Y → C⊆Y := by
    let F:=E.filter (fun X => i ∈ X); obtain ⟨C,m,least⟩:=exists_min_image F Finset.card
      (show F.Nonempty from ⟨univ,mem_filter.mpr ⟨root,mem_univ i⟩⟩)
    obtain ⟨ce,im⟩:=mem_filter.mp m; refine ⟨C,ce,im,?_⟩; intro Y ym iy
    rcases tree C ce Y ym with h|h|h; · exact h
    · exact (eq_of_subset_of_card_le h (least Y (mem_filter.mpr ⟨ym,iy⟩))).ge
    · exact False.elim (disjoint_left.mp h im iy)
  choose cell loc using chain; refine ⟨cell,fun i => loc i,?_⟩; intro part
  have total w : (∑ C ∈ E,(part w C).card)=w.card := by
    rw [sum_card_fiberwise_eq_card_filter]; simp [show ∀ i,cell i ∈ E from fun i => (loc i).1]
  have inside w C (m : C ∈ E) : (∑ D ∈ E.filter (·⊆C),(part w D).card)=(w ∩ C).card := by
    rw [sum_card_fiberwise_eq_card_filter]; congr 1; ext i; simp only [mem_filter,mem_inter]
    exact ⟨fun h => ⟨h.1,h.2.2 (loc i).2.1⟩,fun h => ⟨h.1,(loc i).1,(loc i).2.2 C m h.2⟩⟩
  have cells v : fit E u v ↔ ∀ C ∈ E,(part u C).card=(part v C).card := by
    constructor
    · intro same C cm; generalize eq : C.card=k
      induction k using Nat.strong_induction_on generalizing C with
      | ind k ih =>
        let F:=E.filter (·⊆C); have h : C ∈ F := mem_filter.mpr ⟨cm,Subset.rfl⟩
        have sub : (∑ D ∈ F.erase C,(part u D).card)=∑ D ∈ F.erase C,(part v D).card := by
          apply sum_congr rfl; intro D dm; obtain ⟨ne,mem⟩:=mem_erase.mp dm
          obtain ⟨inE,sub⟩:=mem_filter.mp mem
          exact ih D.card (eq ▸ card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨sub,ne⟩)) D inE rfl
        have a:=sum_erase_add F (fun D => (part u D).card) h
        have b:=sum_erase_add F (fun D => (part v D).card) h
        rw [sub,inside u C cm,same C cm] at a; rw [inside v C cm] at b; omega
    · intro same C cm; rw [←inside v C cm,←inside u C cm]; apply sum_congr rfl
      exact fun D dm => same D (mem_filter.mp dm).1
  refine ⟨cells,?_⟩
  let L:=fun C => (part u C).card-(part Tᶜ C).card
  let H:=fun C => min (part u C).card (part T C).card
  have sizes v C : (part (v ∩ T) C).card+(part (v ∩ Tᶜ) C).card=(part v C).card := by
    have e (S : Finset I) : part (v ∩ S) C=(part v C).filter (· ∈ S) := by ext; simp [part]; tauto
    rw [e,e]; simpa using card_filter_add_card_filter_not (fun i => i ∈ T) (s:=part v C)
  have subset v S C : part (v ∩ S) C⊆part S C := fun i m =>
    mem_filter.mpr ⟨(mem_inter.mp (mem_filter.mp m).1).2,(mem_filter.mp m).2⟩
  have range' C {v} (eq : (part v C).card=(part u C).card) :
      L C≤(part (v ∩ T) C).card ∧ (part (v ∩ T) C).card≤H C := by
    have a:=sizes v C; have b:=card_le_card (subset v T C); have c:=card_le_card (subset v Tᶜ C)
    dsimp [L,H]; omega
  have chooseCounts (F : Finset (Finset I)) n (lo : (∑ C ∈ F,L C)≤n) (hi : n≤∑ C ∈ F,H C) :
      ∃ a : Finset I → Nat,(∀ C ∈ F,L C≤a C ∧ a C≤H C) ∧ (∑ C ∈ F,a C)=n := by
    induction F using Finset.induction_on generalizing n with
    | empty => exact ⟨L,by simp,by simp at hi; omega⟩
    | @insert c F out ih =>
      rw [sum_insert out] at lo hi; let x:=max (L c) (n-∑ C ∈ F,H C)
      have l:=range' c (v:=u) rfl; have weak : (∑ C ∈ F,L C)≤∑ C ∈ F,H C := sum_le_sum (fun i _ =>
        (range' i (v:=u) rfl).1.trans (range' i (v:=u) rfl).2)
      have good : L c≤x ∧ x≤H c ∧ x≤n ∧ (∑ C ∈ F,L C)≤n-x ∧ n-x≤∑ C ∈ F,H C := by dsimp [x]; omega
      obtain ⟨a,b,eq⟩:=ih (n-x) good.2.2.2.1 good.2.2.2.2
      let g:=fun i => if i=c then x else a i; refine ⟨g,?_,?_⟩
      · intro i im; rcases mem_insert.mp im with rfl|im; · simpa [g] using And.intro good.1 good.2.1
        simpa [g,show i≠c from fun h => out (h ▸ im)] using b i im
      · rw [sum_insert out]; have prev : (∑ i ∈ F,g i)=∑ i ∈ F,a i := sum_congr rfl (fun i im => by
          simp [g,show i≠c from fun h => out (h ▸ im)])
        rw [prev,eq]; simp [g]; omega
  intro n; constructor
  · rintro ⟨v,eq,rfl⟩; rw [←total (v ∩ T)]; have h:= (cells v).1 eq
    exact ⟨sum_le_sum (fun i m => (range' i (h i m).symm).1),
      sum_le_sum (fun i m => (range' i (h i m).symm).2)⟩
  · rintro ⟨lo,hi⟩; obtain ⟨a,bound,num⟩:=chooseCounts E n lo hi
    have fill C (m : C ∈ E) : ∃ x y : Finset I,x⊆part T C ∧ y⊆part Tᶜ C ∧
        x.card=a C ∧ y.card=(part u C).card-a C := by
      have h:=bound C m; dsimp [L,H] at h
      obtain ⟨x,sx,cx⟩:=exists_subset_card_eq (by omega : a C≤(part T C).card)
      obtain ⟨y,sy,cy⟩:=exists_subset_card_eq (by omega : (part u C).card-a C≤(part Tᶜ C).card)
      exact ⟨x,y,sx,sy,cx,cy⟩
    choose x y sets using fill
    let v:=univ.filter (fun i => i ∈ x (cell i) (loc i).1 ∨ i ∈ y (cell i) (loc i).1)
    have joint C (m : C ∈ E) : part v C=x C m ∪ y C m := by
      ext i; simp only [part,v,mem_filter,mem_univ,true_and,mem_union]; constructor
      · rintro ⟨alt,h⟩; subst C; exact alt
      · intro alt; have eq : cell i=C := alt.elim (fun z => (mem_filter.mp ((sets C m).1 z)).2)
            (fun z => (mem_filter.mp ((sets C m).2.1 z)).2); subst C; exact ⟨alt,rfl⟩
    have twig C (m : C ∈ E) : part (v ∩ T) C=x C m := by
      have eq : part (v ∩ T) C=part v C ∩ T := by ext; simp [part]; tauto
      rw [eq,joint C m]; ext i; simp only [mem_inter,mem_union]; constructor
      · rintro ⟨a|b,t⟩; · exact a
        exact False.elim ((mem_compl.mp (mem_filter.mp ((sets C m).2.1 b)).1) t)
      · intro h; exact ⟨Or.inl h,(mem_filter.mp ((sets C m).1 h)).1⟩
    refine ⟨v,(cells v).2 ?_,?_⟩
    · intro C m; rw [joint C m,card_union_of_disjoint (disjoint_left.mpr (fun i a b =>
        (mem_compl.mp (mem_filter.mp ((sets C m).2.1 b)).1) (mem_filter.mp ((sets C m).1 a)).1)),
        (sets C m).2.2.1,(sets C m).2.2.2]; have h:= (bound C m).2; dsimp [H] at h; omega
    · rw [←total (v ∩ T),←num]; apply sum_congr rfl; intro C m; rw [twig C m,(sets C m).2.2.1]

/-- **Any increase in a target report admits a single exchange inside the rival's changes.**
Keep exactly the hierarchical readings on which a proposed rival agreed. There
are a deleted nontarget mark and an added target mark whose exchange already
increases the target while preserving every one of those readings. The revised
word never changes a position untouched by the rival.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, indices and subsequences, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source supplies
word locations. The support-preserving rival is local. Proved here. -/
theorem exchange {I : Type*} [Fintype I] [DecidableEq I] (E : Finset (Finset I))
    (u v T : Finset I) (root : univ ∈ E) (size : u.card = v.card)
    (tree : ∀ X ∈ E, ∀ Y ∈ E, X ⊆ Y ∨ Y ⊆ X ∨ Disjoint X Y)
    (up : (u ∩ T).card < (v ∩ T).card) :
    ∃ x ∈ u, x ∉ v ∧ x ∉ T ∧ ∃ y ∈ v, y ∉ u ∧ y ∈ T ∧
      ∀ X ∈ E, (u ∩ X).card = (v ∩ X).card →
        (insert y (u.erase x) ∩ X).card = (u ∩ X).card := by
  classical
  let F:=E.filter (fun X => (u ∩ X).card=(v ∩ X).card)
  have top : univ ∈ F := mem_filter.mpr ⟨root,by simpa using size⟩
  obtain ⟨cell,loc,h,_⟩:=band F u T top (fun X xm Y ym =>
    tree X (mem_filter.mp xm).1 Y (mem_filter.mp ym).1)
  let part:=fun (A : Finset I) C => A.filter (fun i => cell i=C)
  have same:= (h v).1 (fun _ m => (mem_filter.mp m).2)
  have total A : (∑ C ∈ F,(part A C).card)=A.card := by
    rw [sum_card_fiberwise_eq_card_filter]; simp [show ∀ i,cell i ∈ F from fun i => (loc i).1]
  have rises : ∃ C ∈ F,(part (u ∩ T) C).card<(part (v ∩ T) C).card := by
    by_contra! bad; have le:=sum_le_sum bad; rw [total,total] at le; omega
  obtain ⟨C,cm,gain⟩:=rises
  have cut A : (part (A ∩ T) C).card+(part (A ∩ Tᶜ) C).card=(part A C).card := by
    have split S : part (A ∩ S) C=(part A C).filter (· ∈ S) := by ext; simp [part]; tauto
    rw [split,split]; simpa using card_filter_add_card_filter_not (fun i => i ∈ T) (s:=part A C)
  have drop : (part (v ∩ Tᶜ) C).card<(part (u ∩ Tᶜ) C).card := by
    have a:=cut u; have b:=cut v; have eq : (part u C).card=(part v C).card := same C cm; omega
  obtain ⟨x,xm⟩:=sdiff_nonempty.mpr (fun sub => drop.not_ge (card_le_card sub))
  obtain ⟨y,ym⟩:=sdiff_nonempty.mpr (fun sub => gain.not_ge (card_le_card sub))
  simp only [part,mem_sdiff,mem_filter,mem_inter,mem_compl] at xm ym
  obtain ⟨⟨⟨xu,xt⟩,xc⟩,nx⟩:=xm; obtain ⟨⟨⟨yv,yt⟩,yc⟩,ny⟩:=ym
  have yu : y ∉ u := fun m => ny ⟨⟨m,yt⟩,yc⟩
  refine ⟨x,xu,fun m => nx ⟨⟨m,xt⟩,xc⟩,xt,y,yv,yu,yt,?_⟩; intro X xe eq
  have xf : X ∈ F := mem_filter.mpr ⟨xe,eq⟩
  have member i (ic : cell i=C) : i ∈ X ↔ C⊆X :=
    ⟨fun im => ic ▸ (loc i).2.2 X xf im,fun sub => sub (ic ▸ (loc i).2.1)⟩
  have twin:=(member x xc).trans (member y yc).symm
  by_cases xin : x ∈ X
  · have yin:=twin.mp xin
    have moved : insert y (u.erase x) ∩ X=insert y ((u ∩ X).erase x) := by ext; simp; grind
    have out : y ∉ (u ∩ X).erase x := fun m => yu (mem_inter.mp (mem_of_mem_erase m)).1
    have inside:=mem_inter.mpr ⟨xu,xin⟩
    rw [moved,card_insert_of_notMem out,card_erase_of_mem inside]
    have :=card_pos.mpr ⟨x,inside⟩; omega
  · have yin : y ∉ X := fun h => xin (twin.mpr h)
    congr 1; ext; simp; grind

end MarkBand
