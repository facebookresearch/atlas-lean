/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Card
import Mathlib.Tactic

namespace InformationTheory

/-- **One lap through named binary-tagged records.** The incoming tag at each record matches the
current bit; its outgoing tag becomes the new bit. Equal start and end bits close the lap.

Source: Polyanskiy and Wu, *Information Theory: From Coding to Learning*, author edition of
16 August 2024, Exercise I.32, p. 181, for finite-state transitions. -/
@[expose] public def pairTagLap {I : Type*} (o a : I → Bool) : List I → Bool → Bool → Prop
  | [],u,v => u=v
  | i::is,u,v => o i=u ∧ pairTagLap o a is (a i) v

private theorem catTour {I : Type*} {o a : I → Bool} {l r : List I} {s t u : Bool}
    (h : pairTagLap o a l s t) (k : pairTagLap o a r t u) : pairTagLap o a (l++r) s u := by
  induction l generalizing s with
  | nil => exact (show s=t from h) ▸ k
  | cons i l ih => exact ⟨h.1,ih h.2⟩

private def weave {I : Type*} : List I → List I → List I
  | x::xs,y::ys => x::y::weave xs ys
  | _,_ => []

private theorem weave_prop {I : Type*} [DecidableEq I] (o a : I → Bool) (l r : List I)
    (len : l.length = r.length) (h : ∀ i ∈ l, o i = false ∧ a i = true)
    (k : ∀ i ∈ r, o i = true ∧ a i = false) :
    pairTagLap o a (weave l r) false false ∧ ∀ i,(weave l r).count i=l.count i+r.count i := by
  induction l generalizing r with
  | nil =>
    have eq : r=[] := by simpa using len.symm
    subst r; exact ⟨rfl,by simp [weave]⟩
  | cons x xs ih =>
    cases r with
    | nil => simp at len
    | cons y ys =>
      obtain ⟨t,c⟩ := ih ys (by simpa using len) (fun i m => h i (by simp [m]))
        (fun i m => k i (by simp [m]))
      obtain ⟨ox,ax⟩ := h x (by simp); obtain ⟨oy,ay⟩ := k y (by simp)
      refine ⟨by simpa [weave,pairTagLap,ox,ax,oy,ay] using t,?_⟩
      intro i; simp only [weave,List.count_cons,c]; omega

private theorem loops {I : Type*} (o a : I → Bool) (l : List I) (b : Bool)
    (h : ∀ i ∈ l, o i = b ∧ a i = b) : pairTagLap o a l b b := by
  induction l with
  | nil => rfl
  | cons x xs ih => have p := h x (by simp); exact ⟨p.1,p.2 ▸ ih (fun i m => h i (by simp [m]))⟩

private theorem stock {I : Type*} [DecidableEq I] (S : Finset I) (i : I) :
    S.toList.count i=if i∈S then 1 else 0 := by
  by_cases e : i∈S
  · simp only [ite_eq_left e]
    exact List.count_eq_one_of_mem S.nodup_toList (Finset.mem_toList.mpr e)
  · simpa [e] using List.count_eq_zero.mpr (fun m => e (Finset.mem_toList.mp m))

/-- **One cyclic record order realizes all marked-successor frequencies except a trapped stock.**
A nonempty finite bank has distinct records, each with a marked or unmarked outgoing tag. A
cyclic traversal must use every record exactly once. Prescribe *which records*, jointly, have a
marked predecessor. Such an order exists precisely when the target set has the outgoing marked
count and is not exactly the proper nonempty set of outgoing marked records. Empty and full
stocks are allowed. Consequently a vector of desired predecessor counts in a partition into
bins is feasible if its counts fit the bins and the total stock, unless they force that one
forbidden set. The first assertion constructs an actual cyclic order, not a union of cycles.

Source: Polyanskiy and Wu, *Information Theory: From Coding to Learning*, author edition of
16 August 2024, Exercise I.32, p. 181, for transition frequencies in a finite-state process.
Proved here: simultaneous named successor assignment and the exceptional binned inventory.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem cyclic_pair_block_successor_bins {I : Type*} [Fintype I] [DecidableEq I]
    (A C : Finset I) :
    let ok := fun C : Finset I => ∃ l : List I,(∀ i,l.count i=1) ∧ ∃ b : Bool,
      pairTagLap (fun i => decide (i∈C)) (fun i => decide (i∈A)) l b b
    (ok C ↔ C.card=A.card ∧ (C≠A ∨ A=∅ ∨ A=Finset.univ)) ∧
    (∀ (K : Type) [DecidableEq K] (bin : I → K),C.card=A.card →
      ((∃ T,ok T ∧ ∀ k,(T.filter fun i => bin i=k).card=(C.filter fun i => bin i=k).card) ↔
        C≠A ∨ A=∅ ∨ A=Finset.univ ∨ ∃ i∈C,∃ j∉C,bin i=bin j)) := by
  classical
  let a := fun i => decide (i∈A)
  have equiv (C : Finset I) :
      (∃ l : List I,(∀ i,l.count i=1) ∧ ∃ b : Bool,pairTagLap (fun i => decide (i∈C)) a l b b) ↔
      C.card=A.card ∧ (C≠A ∨ A=∅ ∨ A=Finset.univ) := by
    let o := fun i => decide (i∈C)
    constructor
    · rintro ⟨l,cnt,b,h⟩
      have eqStock (xs : List I) (s t : Bool) (p : pairTagLap o a xs s t) :
          (xs.filter a).length+s.toNat=(xs.filter o).length+t.toNat := by
        induction xs generalizing s with
        | nil => simp only [pairTagLap] at p; simp [p]
        | cons i is ih =>
          have v := ih (a i) p.2; have u := p.1; cases s <;> cases e : a i <;>
            cases f : o i <;> simp_all <;> omega
      have perm : l.Perm Finset.univ.toList := List.perm_iff_count.mpr fun i => by simp [cnt,stock]
      have sz (S : Finset I) : (l.filter (fun i => decide (i∈S))).length=S.card := by
        have p := perm.filter (fun i => decide (i∈S)); rw [p.length_eq]
        rw [← List.toFinset_card_of_nodup (List.Nodup.filter _ Finset.univ.nodup_toList),
          List.toFinset_filter,Finset.toList_toFinset]; congr 1; ext i; simp
      have stock := eqStock l b b h; change _+_= _+_ at stock
      have cc : C.card=A.card := by dsimp [a,o] at stock; rw [sz,sz] at stock; omega
      refine ⟨cc,?_⟩; by_cases same : C=A; swap; · exact Or.inl same
      subst C
      have fixed (xs : List I) {t e : Bool} (h : pairTagLap a a xs t e) (i : I)
          (mem : i∈xs) : a i=t := by
        induction xs generalizing t with
        | nil => simp at mem
        | cons j js ih =>
          rcases List.mem_cons.mp mem with rfl|m
          · exact h.1
          · exact (ih h.2 m).trans h.1
      have all' (i : I) : a i=b := fixed l h i (List.count_pos_iff.mp (by rw [cnt]; decide))
      cases b
      · right; left; apply Finset.eq_empty_iff_forall_notMem.mpr; intro i; simpa [a] using all' i
      · right; right; apply Finset.eq_univ_of_forall; intro i; simpa [a] using all' i
    · rintro ⟨size,cond⟩
      by_cases same : C=A
      · subst C; rcases cond with ne|emp|full
        · contradiction
        · subst A; exact ⟨Finset.univ.toList,by simp [stock],false,loops _ _ _ _ (by simp [a])⟩
        · subst A; exact ⟨Finset.univ.toList,by simp [stock],true,loops _ _ _ _ (by simp [a])⟩
      let L := A\C; let R := C\A; let U := Finset.univ\(A∪C); let V := A∩C
      have eq : L.card=R.card := by dsimp [L,R]; rw [Finset.card_sdiff,Finset.card_sdiff,
          Finset.inter_comm C A,size]
      have non : L.Nonempty := by
        by_contra! no; have sub : A⊆C := Finset.sdiff_eq_empty_iff_subset.mp no
        exact same (Finset.eq_of_subset_of_card_le sub size.le).symm
      obtain ⟨x,hx⟩ := non
      have nr : R.Nonempty := Finset.card_pos.mp (by rw [← eq]; exact Finset.card_pos.mpr ⟨x,hx⟩)
      obtain ⟨y,hy⟩ := nr; let ll := (L.erase x).toList; let rr := (R.erase y).toList
      have le : ll.length=rr.length := by
        simp [ll,rr,Finset.card_erase_of_mem hx,Finset.card_erase_of_mem hy,eq]
      have lTag (i) (m : i∈L) : o i=false ∧ a i=true := by
        have t := Finset.mem_sdiff.mp m; simp [o,a,t.1,t.2]
      have rTag (i) (m : i∈R) : o i=true ∧ a i=false := by
        have t := Finset.mem_sdiff.mp m; simp [o,a,t.1,t.2]
      obtain ⟨w,wc⟩ := weave_prop o a ll rr le (fun i hi => lTag i (Finset.mem_of_mem_erase
        (Finset.mem_toList.mp hi)))
        (fun i hi => rTag i (Finset.mem_of_mem_erase (Finset.mem_toList.mp hi)))
      have hu := loops o a U.toList false (by
        intro i hi; have h : i∉A ∧ i∉C := by simpa [U] using hi
        simp [o,a,h.1,h.2])
      have hv := loops o a V.toList true (by
        intro i hi; have h : i∈A ∧ i∈C := by simpa [V] using hi
        simp [o,a,h.1,h.2])
      have single (i) : pairTagLap o a [i] (o i) (a i) := ⟨rfl,rfl⟩
      have fx : pairTagLap o a [x] false true := by
        simpa [(lTag x hx).1,(lTag x hx).2] using single x
      have fy : pairTagLap o a [y] true false := by
        simpa [(rTag y hy).1,(rTag y hy).2] using single y
      refine ⟨U.toList++([x]++(V.toList++([y]++weave ll rr))),?_,false,
        catTour hu (catTour fx (catTour hv (catTour fy w)))⟩
      intro i; simp only [List.count_append,List.count_cons,List.count_nil,wc]
      have px := lTag x hx; have py := rTag y hy
      have xx : x∈A ∧ x∉C := Finset.mem_sdiff.mp hx
      have yy : y∈C ∧ y∉A := Finset.mem_sdiff.mp hy
      by_cases h : i=x <;> by_cases j : i=y <;> by_cases f : i∈A <;> by_cases g : i∈C <;>
        simp only [U,V,ll,rr,L,R,stock,Finset.mem_sdiff,Finset.mem_univ,Finset.mem_union,
          Finset.mem_inter,Finset.mem_erase,true_and] <;>
        simp_all only [eq_comm,ite_true,ite_false,not_true_eq_false,not_false_eq_true,
          and_true,and_false,or_true,or_false] <;> grind
  refine ⟨equiv C,?_⟩; intro K inst bin size
  by_cases easy : C≠A ∨ A=∅ ∨ A=Finset.univ
  · exact ⟨fun _ => by tauto,fun _ => ⟨C,(equiv C).mpr ⟨size,easy⟩,fun _ => rfl⟩⟩
  push Not at easy; obtain ⟨rfl,nonempty,proper⟩ := easy
  have notEmpty := nonempty.ne_empty
  constructor
  · rintro ⟨T,ok,hist⟩; obtain ⟨sz,ne⟩ := (equiv T).mp ok
    have different : T≠C := by tauto
    have nsub : ¬T⊆C := fun h => different (Finset.eq_of_subset_of_card_le h sz.ge)
    obtain ⟨j,jt,jc⟩ := Finset.not_subset.mp nsub
    have jmem : j∈T.filter fun i => bin i=bin j := by simp [jt]
    have pos := Finset.card_pos.mpr ⟨j,jmem⟩; rw [hist] at pos
    obtain ⟨i,hi⟩ := Finset.card_pos.mp pos; obtain ⟨ic,eq⟩ := Finset.mem_filter.mp hi
    exact Or.inr (Or.inr (Or.inr ⟨i,ic,j,jc,eq⟩))
  · intro cases; obtain ne|e|e|w := cases
    · exact (ne rfl).elim
    · exact (notEmpty e).elim
    · exact (proper e).elim
    obtain ⟨i,ic,j,jc,h⟩ := w
    let base := C.erase i; let T := insert j base
    have jm : j∉base := fun p => jc (Finset.mem_of_mem_erase p)
    have im : i∉base := by simp [base]
    have orig : insert i base=C := Finset.insert_erase ic
    have ne : T≠C := fun e => jc (e ▸ Finset.mem_insert_self j base)
    have sz : T.card=C.card := by
      change (insert j base).card=C.card; rw [Finset.card_insert_of_notMem jm]
      exact Finset.card_erase_add_one ic
    refine ⟨T,(equiv T).mpr ⟨sz,Or.inl ne⟩,?_⟩; intro k
    have add (z) (out : z∉base) : ((insert z base).filter fun i => bin i=k).card=
        (base.filter fun i => bin i=k).card+(if bin z=k then 1 else 0) := by
      by_cases g : bin z=k <;> simp [Finset.filter_insert,g,out]
    change ((insert j base).filter _).card=_; rw [add j jm,← h,← add i im,orig]

end InformationTheory
