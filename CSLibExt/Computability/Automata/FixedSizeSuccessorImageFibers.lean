/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
import Mathlib.Tactic

/-! # Anonymous image counts for fixed-size batches -/

@[expose] public section
namespace ImagePanel
open Finset

/-- **A successor class consists of all starts making the same transition.**
The class itself may be used as the name of the successor, since no probe sees
its original name. Membership in a class is exactly equality of class names.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, deterministic transitions, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture gives
deterministic transitions. The class-table convention is local. Defined here. -/
def partition {I : Type*} (C : I → Finset I) := ∀ i j,i ∈ C j ↔ C i=C j

/-- **Renaming successors by their entire fibers preserves every panel count.**
For finitely many starts, the class of a start is the set of names reaching its successor. The
table of
these sets obeys the partition convention, and counting the sets seen from a
batch gives exactly the number of distinct successor names originally reached.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, deterministic transitions, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text gives
deterministic transitions. The class-panel representation is local. Proved here. -/
theorem fromStep {I O : Type*} [Fintype I] [DecidableEq I] [DecidableEq O] (f : I → O) :
    let C := fun i => univ.filter (fun j => f j=f i)
    partition C ∧ ∀ S : Finset I,(S.image C).card=(S.image f).card := by
  intro C
  have code i j : C i=C j ↔ f i=f j := by
    constructor
    · intro eq
      have m : i ∈ C i := by simp [C]
      rw [eq] at m; exact (mem_filter.mp m).2
    · intro e; simp [C,e]
  refine ⟨fun i j => ?_,?_⟩
  · rw [code]; exact ⟨fun m => (mem_filter.mp m).2,fun e => mem_filter.mpr ⟨mem_univ _,e⟩⟩
  intro S; induction S using Finset.induction_on with
  | empty => simp
  | @insert x S _ ih =>
    have m : C x ∈ S.image C ↔ f x ∈ S.image f := by simp only [mem_image,code]
    rw [image_insert,image_insert]; by_cases old : C x ∈ S.image C
    · simpa only [insert_eq_of_mem old,insert_eq_of_mem (m.1 old)] using ih
    · rw [card_insert_of_notMem old,card_insert_of_notMem (mt m.2 old),ih]

/-- **A fixed panel size reveals small fibers and only the number of oversized ones.**
Suppose a singleton successor class exists, but its start is not supplied. Among
two such partitions, equality of all image counts on batches of size $k+2$
forces every class of size at most the number of omitted starts to agree, name
by name. The union of the remaining classes and their number are fixed; their
internal division is otherwise invisible provided they stay oversized. At least
one start must be omitted.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, deterministic transitions, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text supplies
deterministic successor maps. The single-layer inverse is local. Proved here. -/
theorem identify {I : Type*} [Fintype I] [DecidableEq I] (f g : I → Finset I)
    (pf : partition f) (pg : partition g) (sf : ∃ i, f i = {i}) (sg : ∃ i, g i = {i})
    (k : Nat) (room : k + 3 ≤ Fintype.card I) :
    let small := fun (c : Finset I) => c.card+k+2≤Fintype.card I
    let big := fun (p : I → Finset I) => (univ.image p).filter (fun c => ¬small c)
    (∀ S : Finset I,S.card=k+2 → (S.image f).card=(S.image g).card) ↔
      (∀ i,small (f i) ↔ small (g i)) ∧ (∀ i,small (f i) → f i=g i) ∧
        (big f).card=(big g).card := by
  classical
  intro small big
  have self (C : I → Finset I) (p : partition C) i : i ∈ C i := (p i i).2 rfl
  have single (C : I → Finset I) (p : partition C) (exists1 : ∃ i,C i={i}) x : C x={x} ↔
      ∀ y,∀ T : Finset I,T.card=k+1 → x ∉ T → y ∉ T →
        ((insert y T).image C).card≤((insert x T).image C).card := by
    constructor
    · intro sx y T _ nx ny
      have fresh : C x ∉ T.image C := by
        rintro m; obtain ⟨z,zm,e⟩:=mem_image.mp m; have := (p z x).2 e
        rw [sx,mem_singleton] at this; exact nx (this ▸ zm)
      rw [image_insert,image_insert,card_insert_of_notMem fresh]; exact card_insert_le ..
    · intro dom; obtain ⟨s,ss⟩:=exists1; by_contra no
      obtain ⟨z,zm,zx⟩ : ∃ z,z ∈ C x ∧ z≠x := by
        by_contra! b; apply no; ext j; simp only [mem_singleton]
        exact ⟨b j,fun e => e ▸ self C p x⟩
      have sx : s≠x := fun e => no (e ▸ ss)
      have ns : C x≠C s := by intro e; have h:=(p x s).2 e; simp [ss,sx.symm] at h
      have zs : z≠s := by intro e; exact ns ((p z x).1 zm ▸ e ▸ rfl)
      let pool := (univ.erase s).erase x
      have inpool : z ∈ pool := by simp [pool,zx,zs]
      have size : k+1≤pool.card := by
        dsimp [pool]; rw [card_erase_of_mem (by simp [sx.symm]),card_erase_of_mem (mem_univ s)]
        simp; omega
      obtain ⟨T,zt,sub,len⟩:=exists_subsuperset_card_eq (singleton_subset_iff.mpr inpool)
        (by simp : ({z}:Finset I).card≤k+1) size
      have xt : x ∉ T := fun h => (mem_erase.mp (sub h)).1 rfl
      have st : s ∉ T := fun h => (mem_erase.mp (mem_erase.mp (sub h)).2).1 rfl
      have old : C x ∈ T.image C := mem_image.mpr ⟨z,zt (mem_singleton_self _),(p z x).1 zm⟩
      have new : C s ∉ T.image C := by
        rintro m; obtain ⟨v,vm,e⟩:=mem_image.mp m; have h:=(p v s).2 e
        simp only [ss,mem_singleton] at h; exact st (h ▸ vm)
      have wrong:=dom s T len xt st
      simp [image_insert,insert_eq_of_mem old,card_insert_of_notMem new] at wrong
  have split (C : I → Finset I) (p : partition C) (S : Finset I) (len : S.card=k+2) :
      (S.image C).card=((S.image C).filter small).card+(big C).card := by
    have eq : (S.image C).filter (fun c => ¬small c)=big C := by
      ext c; simp only [big,mem_filter,mem_image,mem_univ,true_and]; constructor
      · rintro ⟨⟨x,m,rfl⟩,b⟩; exact ⟨⟨x,rfl⟩,b⟩
      · rintro ⟨⟨x,rfl⟩,b⟩; refine ⟨?_,b⟩; by_contra! fail
        have sub : S⊆(C x)ᶜ := by intro j m; exact mem_compl.mpr (fun e => fail j m ((p j x).1 e))
        have h:=card_le_card sub; have total:=card_compl_add_card (C x); dsimp [small] at b; omega
    rw [←eq,card_filter_add_card_filter_not]
  have low (sh : ∀ i,small (f i) ↔ small (g i)) (eq : ∀ i,small (f i) → f i=g i) (S : Finset I) :
      (S.image f).filter small=(S.image g).filter small := by
    ext c; simp only [mem_filter,mem_image]; constructor
    · rintro ⟨⟨i,im,rfl⟩,s⟩; exact ⟨⟨i,im,(eq i s).symm⟩,s⟩
    · rintro ⟨⟨i,im,rfl⟩,s⟩; exact ⟨⟨i,im,eq i ((sh i).2 s)⟩,s⟩
  constructor
  · intro obs; obtain ⟨s,ss⟩:=sf
    have sg' : g s={s} := (single g pg sg s).2 (by
      intro y T len a b
      rw [←obs (insert y T) (by simp [b,len]),←obs (insert s T) (by simp [a,len])]
      exact (single f pf ⟨s,ss⟩ s).1 ss _ _ len a b)
    have learn (F G : I → Finset I) (p : partition F) (p' : partition G)
        (sF : F s={s}) (sG : G s={s})
        (agree : ∀ S : Finset I,S.card=k+2 → (S.image F).card=(S.image G).card)
        x (sm : small (F x)) : G x⊆F x := by
      by_cases xs : x=s; · simp [xs,sG,sF]
      have sx : s ∉ F x := by
        intro m; have e := (p s x).1 m; have h:=self F p x; rw [←e,sF] at h; simp [xs] at h
      intro y gy; by_contra yf
      by_cases ys : y=s
      · have e:=(p' y x).1 gy; have h:=self G p' x; rw [←e,ys,sG] at h; simp [xs] at h
      let pool := (F x)ᶜ.erase s
      have yp : y ∈ pool := by simp [pool,ys,yf]
      have sz : k+1≤pool.card := by
        dsimp [pool]; rw [card_erase_of_mem (by simpa using sx)]; have :=card_compl_add_card (F x)
        dsimp [small] at sm; omega
      obtain ⟨T,yt,sub,len⟩:=exists_subsuperset_card_eq (singleton_subset_iff.mpr yp)
        (by simp : ({y}:Finset I).card≤k+1) sz
      have nt : s ∉ T := fun h => (mem_erase.mp (sub h)).1 rfl
      have fx : F x ∉ T.image F := by
        rintro m; obtain ⟨j,jm,e⟩:=mem_image.mp m
        exact (mem_compl.mp (mem_erase.mp (sub jm)).2) ((p j x).2 e)
      have gx : G x ∈ T.image G := mem_image.mpr ⟨y,yt (mem_singleton_self _),(p' y x).1 gy⟩
      have fresh (C : I → Finset I) (part : partition C) (sol : C s={s}) : C s ∉ T.image C := by
        rintro m; obtain ⟨j,jm,e⟩:=mem_image.mp m; have h:=(part j s).2 e
        simp only [sol,mem_singleton] at h; exact nt (h ▸ jm)
      have nx : x ∉ T := fun h => fx (mem_image_of_mem _ h)
      have ea:=agree (insert s T) (by simp [nt,len]); have eb:=agree (insert x T) (by simp [nx,len])
      simp [image_insert,card_insert_of_notMem (fresh F p sF),
        card_insert_of_notMem (fresh G p' sG)] at ea
      simp [image_insert,card_insert_of_notMem fx,insert_eq_of_mem gx] at eb; omega
    have l:=learn f g pf pg ss sg' obs; have r:=learn g f pg pf sg' ss (fun S h => (obs S h).symm)
    have sh i : small (f i) ↔ small (g i) := by
      constructor <;> intro h
      · have :=card_le_card (l i h); dsimp [small] at *; omega
      · have :=card_le_card (r i h); dsimp [small] at *; omega
    have eq i (h : small (f i)) := Subset.antisymm (r i ((sh i).1 h)) (l i h)
    obtain ⟨S,_,len⟩:=exists_subset_card_eq (s:=(univ : Finset I)) (n:=k+2) (by simp; omega)
    have h:=obs S len; rw [split f pf S len,split g pg S len,low sh eq] at h; exact ⟨sh,eq,by omega⟩
  · rintro ⟨sh,eq,b⟩ S h; rw [split f pf S h,split g pg S h,low sh eq,b]

end ImagePanel
