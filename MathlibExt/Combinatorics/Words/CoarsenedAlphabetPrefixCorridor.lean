/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-! # Reconstructing ordered letter merges from common prefixes -/

@[expose] public section
namespace PrefixCuts
open Finset

/-- **A retained alphabet boundary separates two ordered letters.**
After merging adjacent alphabet levels, two letters differ exactly when their
half-open intervening range contains a retained boundary.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, indices and subsequences, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text supplies
indexed words. The boundary convention is local. Defined here. -/
def separates (S : Finset Nat) (x y : Nat) := ∃ b ∈ S,min x y≤b ∧ b<max x y

/-- **Boundary counts give a canonical ordered relabeling of all letters.**
Encode a letter by the number of retained cuts strictly below it. Two letters
receive different codes exactly when a retained cut separates them.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, indices and subsequences, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text supplies
finite words. The code convention is local. Proved here. -/
theorem levels (S : Finset Nat) (x y : Nat) : separates S x y ↔
    (S.filter (·<x)).card≠(S.filter (·<y)).card := by
  have side a b (ab : a≤b) : separates S a b ↔ (S.filter (·<a)).card≠(S.filter (·<b)).card := by
    simp only [separates,min_eq_left ab,max_eq_right ab]
    have sub : S.filter (·<a)⊆S.filter (·<b) := fun i im => mem_filter.mpr
      ⟨(mem_filter.mp im).1,(mem_filter.mp im).2.trans_le ab⟩
    constructor
    · rintro ⟨i,im,lo,hi⟩ eq; have same := eq_of_subset_of_card_le sub eq.ge
      have e : i ∈ S.filter (·<a) := same ▸ mem_filter.mpr ⟨im,hi⟩
      exact (not_lt_of_ge lo) (mem_filter.mp e).2
    · intro ne; by_contra! miss; apply ne; congr 1; apply Subset.antisymm sub; intro i im
      have h:=mem_filter.mp im; refine mem_filter.mpr ⟨h.1,?_⟩
      by_contra! bad; exact (not_le_of_gt h.2) (miss i h.1 bad)
  rcases le_total x y with xy|yx; · exact side _ _ xy
  simpa [separates,min_comm,max_comm,ne_comm] using side _ _ yx

private def hits {I : Type*} (S : Finset I) (E : Finset (Finset I)) := ∀ C ∈ E,∃ z ∈ S,z ∈ C

private theorem extremum {I : Type*} [LinearOrder I] [Inhabited I] (A : Finset I)
    (E : Finset (Finset I)) (live : ∀ C ∈ E, C.Nonempty)
    (sub : ∀ C ∈ E, C ⊆ A) (conv : ∀ C ∈ E, ∀ u ∈ C, ∀ v ∈ C, ∀ z ∈ A, u ≤ z → z ≤ v → z ∈ C) :
    ∃ G : Finset I,G⊆A ∧ hits G E ∧ ∀ S : Finset I,S⊆A → hits S E →
      G.card≤S.card ∧ ∀ z,(G.filter (·≤z)).card≤(S.filter (·≤z)).card := by
  classical
  generalize hsize : E.card=n; induction n using Nat.strong_induction_on generalizing A E with
  | ind n ih =>
    by_cases empty : E=∅
    · subst E; exact ⟨∅,empty_subset _,by simp [hits],by simp⟩
    let last := fun C : Finset I => if h : C.Nonempty then C.max' h else default
    obtain ⟨C,cm,least⟩:=exists_min_image E last (nonempty_iff_ne_empty.mpr empty)
    let x:=last C
    have top U (m : U ∈ E) : last U ∈ U := by simpa [last,live U m] using max'_mem U (live U m)
    have upper U (m : U ∈ E) z (h : z ∈ U) : z≤last U := by simp [last,live U m,le_max' _ _ h]
    let rest:=E.filter (fun U => x ∉ U); let right:=A.filter (x<·)
    have absent : C ∉ rest := by simpa [rest] using fun _ => top C cm
    have shrink : rest.card<n := by
      rw [←hsize]; apply card_lt_card
      exact Finset.ssubset_iff_subset_ne.mpr ⟨filter_subset ..,fun eq => absent (eq ▸ cm)⟩
    have rightOf U (m : U ∈ rest) z (zm : z ∈ U) : x<z := by
      obtain ⟨em,xm⟩:=mem_filter.mp m; by_contra! le
      exact xm (conv U em z zm (last U) (top U em) x (sub C cm (top C cm)) le (least U em))
    obtain ⟨g,gr,cover,optimal⟩:=ih _ shrink right rest (fun U m => live U (mem_filter.mp m).1)
      (fun U m z zm => mem_filter.mpr ⟨sub U (mem_filter.mp m).1 zm,rightOf U m z zm⟩)
      (fun U m a l b r z zm => conv U (mem_filter.mp m).1 a l b r z (mem_filter.mp zm).1) rfl
    have xg : x ∉ g := fun m => lt_irrefl x (mem_filter.mp (gr m)).2
    refine ⟨insert x g,insert_subset (sub C cm (top C cm)) (gr.trans (filter_subset ..)),?_,?_⟩
    · intro U m; by_cases h : x ∈ U; · exact ⟨x,mem_insert_self ..,h⟩
      obtain ⟨z,zg,zu⟩:=cover U (mem_filter.mpr ⟨m,h⟩); exact ⟨z,mem_insert_of_mem zg,zu⟩
    · intro S sa hit; let T:=S.filter (x<·); obtain ⟨y,ys,yc⟩:=hit C cm; have yx:=upper C cm y yc
      have th : hits T rest := by
        intro U m; obtain ⟨z,zs,zu⟩:=hit U (mem_filter.mp m).1
        exact ⟨z,mem_filter.mpr ⟨zs,rightOf U m z zu⟩,zu⟩
      have opt:=optimal T (filter_subset_filter _ sa) th
      have yt : y ∉ T := by intro m; exact yx.not_gt (mem_filter.mp m).2
      have inc : insert y T⊆S := insert_subset ys (filter_subset ..)
      constructor
      · have price:=card_le_card inc; rw [card_insert_of_notMem yt] at price
        rw [card_insert_of_notMem xg]; omega
      · intro z; rw [filter_insert]; by_cases xz : x≤z
        · have tt : insert y (T.filter (·≤z))⊆S.filter (·≤z) := insert_subset
            (mem_filter.mpr ⟨ys,yx.trans xz⟩) (filter_subset_filter _ (filter_subset ..))
          have less:=card_le_card tt; have bound:=opt.2 z
          simp [xz,card_insert_of_notMem,yt,xg] at less ⊢; omega
        · simp [xz]; have none : g.filter (·≤z)=∅ := by
            apply eq_empty_iff_forall_notMem.mpr; intro a am; have k:=mem_filter.mp am
            exact xz ((mem_filter.mp (gr k.1)).2.le.trans k.2)
          simp [none]

/-- **Exact common-prefix reports have extremal minimum ordered coarsenings.**
Each prefix position before a reported mismatch must stay equal after merging,
and the pair at the mismatch must still be separated. The finitely many reports are jointly
feasible precisely when each mismatch has a boundary not forbidden by any
prefix comparison, including comparisons from other word pairs. If feasible,
one smallest alphabet uses as few early boundaries as every competitor at
every cutoff. A second uses as few late boundaries as every competitor. Their
agreement is necessary and sufficient for the minimum coarsening to be unique.
Inputs need only be supplied through the reported mismatches.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, indices and subsequences, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies word positions and prefixes. The coarsening inverse is local. Proved here. -/
theorem corridor {J : Type*} [Fintype J] (A : Finset Nat) (u v : J → Nat → Nat) (d : J → Nat) :
    let valid := fun S => S⊆A ∧ ∀ j,(∀ k<d j,¬separates S (u j k) (v j k)) ∧
      separates S (u j (d j)) (v j (d j))
    let free := A.filter (fun b => ∀ j,∀ k<d j,¬(min (u j k) (v j k)≤b ∧ b<max (u j k) (v j k)))
    ((∃ S,valid S) ↔ ∀ j,separates free (u j (d j)) (v j (d j))) ∧
      ((∃ S,valid S) →
      ∃ L R : Finset Nat,valid L ∧ valid R ∧ (∀ S,valid S → L.card≤S.card ∧ R.card≤S.card ∧
        ∀ z,(R.filter (·≤z)).card≤(S.filter (·≤z)).card ∧
          (L.filter (z≤·)).card≤(S.filter (z≤·)).card) ∧
        (L=R ↔ ∀ S,valid S → S.card=L.card → S=L)) := by
  classical
  intro valid free
  let C := fun j => free.filter (fun b =>
    min (u j (d j)) (v j (d j))≤b ∧ b<max (u j (d j)) (v j (d j)))
  let E:=univ.image C
  have law S : valid S ↔ S⊆free ∧ hits S E := by
    constructor
    · rintro ⟨sa,ok⟩; have sf : S⊆free := by
        intro b bm; refine mem_filter.mpr ⟨sa bm,?_⟩; intro j k kn both
        exact (ok j).1 k kn ⟨b,bm,both⟩
      refine ⟨sf,?_⟩; intro X xm; obtain ⟨j,_,rfl⟩:=mem_image.mp xm
      obtain ⟨b,bm,cut⟩:=(ok j).2; exact ⟨b,bm,mem_filter.mpr ⟨sf bm,cut⟩⟩
    · rintro ⟨sf,h⟩; refine ⟨sf.trans (filter_subset ..),?_⟩; intro j; constructor
      · rintro k kn ⟨b,bm,both⟩; exact (mem_filter.mp (sf bm)).2 j k kn both
      · obtain ⟨b,bm,cut⟩:=h _ (mem_image_of_mem C (mem_univ j)); exact ⟨b,bm,(mem_filter.mp cut).2⟩
  constructor
  · constructor
    · rintro ⟨S,ok⟩ j; obtain ⟨b,bm,k⟩:=(ok.2 j).2
      exact ⟨b,((law S).1 ok).1 bm,k⟩
    · intro all; refine ⟨free,(law free).2 ⟨Subset.rfl,?_⟩⟩; intro U um
      obtain ⟨j,_,rfl⟩:=mem_image.mp um; obtain ⟨x,xm,xx⟩:=all j
      exact ⟨x,xm,mem_filter.mpr ⟨xm,xx⟩⟩
  · rintro ⟨S,ok⟩; have h:= (law S).1 ok
    have live U (um : U ∈ E) : U.Nonempty := by obtain ⟨x,_,hit⟩:=h.2 U um; exact ⟨x,hit⟩
    have sub U (um : U ∈ E) : U⊆free := by obtain ⟨j,_,rfl⟩:=mem_image.mp um; exact filter_subset ..
    have cv U (um : U ∈ E) a (am : a ∈ U) b (bm : b ∈ U) z (zm : z ∈ free)
        (az : a≤z) (zb : z≤b) : z ∈ U := by
      obtain ⟨j,_,rfl⟩:=mem_image.mp um
      exact mem_filter.mpr ⟨zm,(mem_filter.mp am).2.1.trans az,zb.trans_lt (mem_filter.mp bm).2.2⟩
    obtain ⟨R,rs,rh,rOpt⟩:=extremum free E live sub cv
    have other : ∃ L : Finset Nat,L⊆free ∧ hits L E ∧ ∀ S : Finset Nat,S⊆free → hits S E →
        L.card≤S.card ∧ ∀ z : Nat,(L.filter (z≤·)).card≤(S.filter (z≤·)).card :=
      extremum (I:=Natᵒᵈ) free E live sub
        (fun U um a am b bm z zm l r => cv U um b bm a am z zm r l)
    obtain ⟨L,ls,lh,lOpt⟩:=other
    have vl:=(law L).2 ⟨ls,lh⟩; have vr:=(law R).2 ⟨rs,rh⟩
    refine ⟨L,R,vl,vr,?_,?_⟩
    · intro T val; obtain ⟨a,b⟩:=(law T).1 val; exact ⟨(lOpt T a b).1,(rOpt T a b).1,
        fun z => ⟨(rOpt T a b).2 z,(lOpt T a b).2 z⟩⟩
    · constructor
      · rintro rfl T val card; obtain ⟨a,b⟩:=(law T).1 val
        have same k : (T.filter (·≤k)).card=(L.filter (·≤k)).card := by
          have x:=(rOpt T a b).2 k; have y:=(lOpt T a b).2 (k+1)
          have p (X : Finset Nat) : (X.filter (·≤k)).card+(X.filter (k+1≤·)).card=X.card := by
            simpa [Nat.succ_le_iff] using card_filter_add_card_filter_not (fun x => x≤k) (s:=X)
          have c:=p T; have e:=p L; omega
        ext z; have split (X : Finset Nat) : (X.filter (·≤z)).card=
            (X.filter (·<z)).card+(if z ∈ X then 1 else 0) := by
          by_cases m : z ∈ X
          · have eq : X.filter (·≤z)=insert z (X.filter (·<z)) := by ext i; simp; grind
            rw [eq,card_insert_of_notMem (by simp)]; simp [m]
          · have eq : X.filter (·≤z)=X.filter (·<z) := by ext i; simp; grind
            simp [eq,m]
        have prior : (T.filter (·<z)).card=(L.filter (·<z)).card := by
          cases z with | zero => simp | succ k => simpa [Nat.lt_succ_iff] using same k
        have c:=same z; rw [split,split,prior] at c
        by_cases m : z ∈ T <;> by_cases l : z ∈ L <;> simp_all
      · intro unique; exact (unique R vr (le_antisymm (rOpt L ls lh).1 (lOpt R rs rh).1)).symm

end PrefixCuts
