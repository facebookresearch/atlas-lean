/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic

/-! # Counting coordinate orientations for partially labeled Boolean inputs -/

@[expose] public section
namespace UnateSign
open Finset

/-- **A positive-polarity coordinate increases with membership and a negative one decreases.**
Inputs are sets of true variables. Coordinates outside the chosen sign set use the
reverse bit order.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §6.1, Boolean functions and circuits, pp. 101–102,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The book supplies Boolean inputs. The
oriented cube order is local. Defined here. -/
def Below {I : Type*} (s x y : Finset I) := (∀ i ∈ s,i ∈ x → i ∈ y) ∧ ∀ i ∉ s,i ∈ y → i ∈ x

/-- **A monotone completion respects the specified labels and oriented implications.**

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §6.1, Boolean functions and circuits, pp. 101–102,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source gives Boolean functions; the
sign-dependent sample constraints are local. Defined here. -/
def Fits {I : Type*} (s : Finset I) (P N : Finset (Finset I)) (F : Set (Finset I)) :=
  ↑P ⊆ F ∧ Disjoint (↑N : Set (Finset I)) F ∧ ∀ x y,Below s x y → x ∈ F → y ∈ F

open scoped Classical in
/-- **Count viable sign masks extending the positive pins within the still undecided set.**

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §6.1, Boolean functions and circuits, pp. 101–102,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source supplies finite input
tables. The sign filter is local. Defined here. -/
noncomputable def masks {I : Type*} [DecidableEq I] (ok : Finset I → Prop) (on todo : Finset I) :=
  todo.powerset.filter (fun t => ok (on ∪ t))

open scoped Classical in
/-- **Opposite labels give clauses on signs, exact branching counts and extremal fits.**
A positive row must not lie below a negative one. A sign separates them if it chooses
a positive-only coordinate forwards or a negative-only coordinate backwards. The two
sign choices of any undecided coordinate give disjoint fibers of viable orientations.
A compatible fit exists precisely when the fiber is nonempty; a sign is forced when
the opposite branch has count zero. For each viable orientation the upward closure of
positive rows and the complement of the downward closure of negatives are both fits.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §6.1, Boolean functions and circuits, pp. 101–102,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source supplies Boolean inputs. The
sign census and extremal witnesses are local. Proved here. -/
theorem census {I : Type*} [Fintype I] [DecidableEq I] (P N : Finset (Finset I)) :
    let ok := fun s => ∀ x ∈ P,∀ y ∈ N,(∃ i ∈ x,i ∉ y ∧ i ∈ s) ∨ (∃ i ∈ y,i ∉ x ∧ i ∉ s)
    let count := fun (on todo : Finset I) => (masks ok on todo).card
    (∀ s : Finset I,(∃ F,Fits s P N F) ↔ ok s) ∧
      (∀ s,ok s → IsLeast {F | Fits s P N F} {y | ∃ x ∈ P,Below s x y} ∧
        IsGreatest {F | Fits s P N F} {x | ∀ y ∈ N,¬Below s x y}) ∧
      (∀ on,count on ∅=if ok on then 1 else 0) ∧
      ∀ on todo i,i ∈ todo → i ∉ on →
        count on todo=count on (todo.erase i)+count (insert i on) (todo.erase i) ∧
        ((∀ t ∈ todo.powerset,ok (on ∪ t) → i ∈ t) ↔ count on (todo.erase i)=0) := by
  classical
  intro ok count
  have refl (s x : Finset I) : Below s x x := ⟨fun _ _ => id,fun _ _ => id⟩
  have trans {s x y z : Finset I} (l : Below s x y) (r : Below s y z) : Below s x z :=
    ⟨fun i h m => r.1 _ h (l.1 _ h m),fun i h m => l.2 _ h (r.2 _ h m)⟩
  have sep (s : Finset I) : ok s ↔ ∀ x ∈ P,∀ y ∈ N,¬Below s x y := by
    dsimp only [ok,Below]; constructor
    · intro h x xm y ym ⟨l,r⟩; rcases h x xm y ym with ⟨i,m,notY,plus⟩|⟨i,m,notX,minus⟩
      · exact notY (l _ plus m)
      · exact notX (r _ minus m)
    · intro h x xm y ym; by_contra! neither; apply h x xm y ym; constructor <;> grind
  have extrema (s : Finset I) (h : ok s) :
      IsLeast {F | Fits s P N F} {y | ∃ x ∈ P,Below s x y} ∧
      IsGreatest {F | Fits s P N F} {x | ∀ y ∈ N,¬Below s x y} := by
    have bad := (sep s).1 h; constructor
    · refine ⟨⟨fun x m => ⟨x,m,refl ..⟩,Set.disjoint_left.mpr ?_,?_⟩,?_⟩
      · rintro y ym ⟨x,xm,le⟩; exact bad x xm y ym le
      · rintro x y le ⟨z,m,start⟩; exact ⟨z,m,trans start le⟩
      · rintro F ⟨pos,_,up⟩ y ⟨x,m,le⟩; exact up _ _ le (pos m)
    · refine ⟨⟨bad,Set.disjoint_left.mpr (fun x xm m => m x xm (refl ..)),?_⟩,?_⟩
      · intro x y le good z m r; exact good z m (trans le r)
      · rintro F ⟨_,neg,up⟩ x xm y ym le; exact Set.disjoint_left.mp neg ym (up _ _ le xm)
  refine ⟨fun s => ⟨?_,fun h => ⟨_,(extrema s h).1.1⟩⟩,extrema,?_,?_⟩
  · rintro ⟨F,pos,no,up⟩; apply (sep _).2; intro x xm y ym le
    exact Set.disjoint_left.mp no ym (up _ _ le (pos xm))
  · intro on; by_cases h : ok on
    · have eq : masks ok on ∅={∅} := by ext t; simp [masks]; grind
      simp [count,h,eq]
    · have eq : masks ok on ∅=∅ := by ext t; simp [masks]; grind
      simp [count,h,eq]
  · intro on U i im _
    let T := U.erase i; let keep := masks ok
    have spec (s R t : Finset I) : t ∈ keep s R ↔ t ⊆ R ∧ ok (s ∪ t) := by
      simp only [keep,masks,mem_filter,mem_powerset]
    have eq : keep on U=keep on T ∪ (keep (insert i on) T).image (insert i) := by
      ext t; simp only [mem_union,spec,mem_image]; constructor
      · rintro ⟨sub,valid⟩; by_cases m : i ∈ t
        · right; refine ⟨t.erase i,⟨erase_subset_erase _ sub,?_⟩,insert_erase m⟩
          have e : insert i on ∪ t.erase i=on ∪ t := by ext j; simp; grind
          rwa [e]
        · left; exact ⟨fun j jm => mem_erase.mpr ⟨fun e => m (e ▸ jm),sub jm⟩,valid⟩
      · rintro (⟨sub,m⟩|⟨q,⟨sub,m⟩,rfl⟩)
        · exact ⟨sub.trans (erase_subset ..),m⟩
        · exact ⟨insert_subset im (sub.trans (erase_subset ..)),
            by simpa [union_insert,insert_union] using m⟩
    have miss {s t} (m : t ∈ keep s T) : i ∉ t := fun h => notMem_erase _ _ (((spec ..).1 m).1 h)
    have dis : Disjoint (keep on T) ((keep (insert i on) T).image (insert i)) := by
      apply disjoint_left.mpr; rintro q m yes; obtain ⟨t,_,rfl⟩ := mem_image.mp yes
      exact miss m (mem_insert_self ..)
    constructor
    · change (keep on U).card=_; rw [eq,card_union_of_disjoint dis,card_image_of_injOn]
      intro x xm y ym e
      simpa [erase_insert (miss xm),erase_insert (miss ym)] using
        congrArg (fun t : Finset I => t.erase i) e
    · constructor
      · intro h; apply card_eq_zero.mpr; apply eq_empty_iff_forall_notMem.mpr
        intro t tm; change t ∈ keep on T at tm; have sub := ((spec ..).1 tm).1
        exact miss (s:=on) tm (h t
          (mem_powerset.mpr (sub.trans (erase_subset ..))) (((spec ..).1 tm).2))
      · intro z t tm ok'; by_contra no; have m : t ∈ keep on T := (spec ..).2
          ⟨fun j jm => mem_erase.mpr ⟨fun e => no (e ▸ jm),(mem_powerset.mp tm) jm⟩,ok'⟩
        have := card_pos.mpr (show (keep on T).Nonempty from ⟨t,m⟩)
        change (keep on T).card=0 at z; omega

end UnateSign
