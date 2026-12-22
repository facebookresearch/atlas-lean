/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.List.Basic
public import Mathlib.Order.Bounds.Basic
import Mathlib.Tactic

/-! # Minimum positive unit strokes on an ordered tape -/

@[expose] public section
namespace TapeStroke

/-- **A stroke increments a half-open interval of integer-indexed tape cells once.**
An interval with coincident ends has no effect; minimal scripts do not need these.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, ordered tape cells, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies ordered tape addresses. Defined here. -/
def height (s : List (Nat × Nat)) (i : Nat) := s.countP (fun p => decide (p.1 ≤ i ∧ i < p.2))

/-- **The required starts at a cell are its height increase above its predecessor.**
The supplied left boundary height is zero for a blank tape.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, ordered tape cells, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source gives
tape cells. Defined here. -/
def rises (h : Nat → Nat) (i : Nat) := h i-(if i=0 then 0 else h (i-1))

/-- **The minimum stroke count is the sum of the upward jumps, including the initial rise.**
On $n$ cells, prescribe arbitrary natural heights. A shortest script uses exactly the
positive rise in new intervals at each starting cell and no others; all its intervals
are nonempty and end within the tape. Every other script needs at least as many starts
at each individual cell. The empty tape has a zero-length optimum.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, ordered tape cells, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies cell positions. Positive interval writes are defined here. Proved here. -/
theorem minimum (n : Nat) (h : Nat → Nat) :
    let starts := fun (s : List (Nat × Nat)) i => s.countP (fun v => decide (v.1=i))
    let valid := fun s : List (Nat × Nat) => (∀ p ∈ s,p.1 < p.2 ∧ p.2≤n) ∧ ∀ i < n,height s i=h i
    let bill := ((List.range n).map (rises h)).sum
    (∀ s,valid s → ∀ i < n,rises h i≤starts s i) ∧
    ∃ s,valid s ∧ (∀ i < n,starts s i=rises h i) ∧ s.length=bill ∧
      IsLeast {k | ∃ t,valid t ∧ t.length=k} bill := by
  intro starts valid bill
  have bound (s : List (Nat × Nat)) (i : Nat) : height s i≤
      (if i=0 then 0 else height s (i-1))+starts s i := by
    induction s with
    | nil => simp [height,starts]
    | cons p s ih =>
      cases i with
      | zero => simp only [height,starts,List.countP_cons,decide_eq_true_eq,
                           ite_true,zero_add] at ih ⊢
                split_ifs <;> omega
      | succ j => simp only [height,starts,Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel,
                    List.countP_cons,decide_eq_true_eq] at ih ⊢
                  split_ifs <;> omega
  have local' (s) (ok : valid s) (i) (le : i < n) : rises h i≤starts s i := by
    have b := bound s i; rw [ok.2 i le] at b; cases i with
    | zero => simpa [rises] using b
    | succ i => have old := ok.2 i (by omega)
                simp only [Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel] at b ⊢
                unfold rises; simp only [Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel]; omega
  have total (s : List (Nat × Nat)) (k) : ((List.range k).map (starts s)).sum≤s.length := by
    induction s with
    | nil => simp [starts]
    | cons a s ih =>
      have e : starts (a::s)=(fun i => starts s i+(if i=a.1 then 1 else 0)) := by
        funext i; simp [starts,List.countP_cons,eq_comm]
      have count (k j : Nat) : ((List.range k).map (fun i => if i=j then 1 else 0)).sum=
          if j<k then 1 else 0 := by
        induction k with
        | zero => simp
        | succ k ih => simp [List.range_succ,ih]; split_ifs <;> omega
      rw [e,List.sum_map_add,count]; simp only [List.length_cons]; split_ifs <;> omega
  have build (k : Nat) : ∃ s : List (Nat × Nat),
      (∀ p ∈ s,p.1 < p.2 ∧ p.2≤k) ∧ (∀ i < k,height s i=h i) ∧
      (∀ i < k,starts s i=rises h i) ∧ s.length=((List.range k).map (rises h)).sum := by
    induction k with
    | zero => exact ⟨[],by simp,by simp,by simp,rfl⟩
    | succ k ih =>
      obtain ⟨s,ok,counts,ss,len⟩ := ih
      let active := s.filter (fun p => decide (p.2=k))
      let inactive := s.filter (fun p => decide (p.2≠k))
      have part : s.Perm (active++inactive) := by
        simpa [active,inactive] using
          (List.filter_append_perm (fun p : Nat × Nat => decide (p.2=k)) s).symm
      have ac : active.length=(if k=0 then 0 else h (k-1)) := by
        cases k with
        | zero => have emp : s=[] := by
                    cases s with | nil => rfl | cons p s => have z := ok p (by simp); omega
                  simp [active,emp]
        | succ k =>
          have old := counts k (by omega)
          have e : active=s.filter (fun p => decide (p.1≤k ∧ k<p.2)) := by
            apply List.filter_congr; intro p pm; have ⟨a,b⟩ := ok p pm
            change decide (p.2=k+1)=decide (p.1≤k ∧ k<p.2); apply decide_eq_decide.mpr; omega
          have z : active.length=h k := by
            rw [e]; simpa [height,List.countP_eq_length_filter] using old
          simpa only [Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel] using z
      let keep := active.take (h k); let stop := active.drop (h k)
      let more := List.replicate (rises h k) (k,k+1)
      let ext := keep.map (fun p => (p.1,k+1))
      let t := ext++(stop++inactive)++more
      have old : s.Perm (keep++stop++inactive) := by simpa [keep,stop] using part
      have ks {p} (m : p ∈ keep) : p ∈ s ∧ p.2=k := by
        have am := (List.take_sublist (h k) (l:=active)).subset m; simpa [active] using am
      have os {p} (m : p ∈ stop++inactive) : p ∈ s ∧ p.2≤k := by
        have m' : p ∈ keep++stop++inactive := by simp at m ⊢; tauto
        have sm := old.mem_iff.mpr m'; exact ⟨sm,(ok p sm).2⟩
      have same (f g : Nat × Nat → Bool) (he : ∀ p ∈ keep,f (p.1,k+1)=g p) :
          ext.countP f=keep.countP g := by
        simp only [ext,List.countP_map]; exact List.countP_congr (fun p m => by rw [←he p m]; rfl)
      have split (f : Nat × Nat → Bool) : s.countP f=keep.countP f+(stop++inactive).countP f := by
        rw [old.countP_eq f]; simp
      refine ⟨t,?_,?_,?_,?_⟩
      · intro p pm; simp only [t,List.mem_append,more,List.mem_replicate] at pm
        rcases pm with (m|(m|m))|⟨_,rfl⟩
        · obtain ⟨v,vm,rfl⟩ := List.mem_map.mp m; obtain ⟨sm,eq⟩ := ks vm
          have := ok v sm; simp; omega
        · have := os (List.mem_append_left inactive m); have := ok p this.1; omega
        · have := os (List.mem_append_right stop m); have := ok p this.1; omega
        · omega
      · intro i le; by_cases eq : i=k
        · subst i; have all' : ext.countP (fun p => decide (p.1≤k ∧ k<p.2))=keep.length := by
            rw [same _ (fun _ => true) (by
              intro p pm; have := ok p (ks pm).1; have := (ks pm).2; simp; omega)]; simp
          have none' : (stop++inactive).countP (fun p => decide (p.1≤k ∧ k<p.2))=0 := by
            apply List.countP_eq_zero.mpr; intro p pm; have := (os pm).2; simp; omega
          dsimp only [t,height]; rw [List.countP_append,List.countP_append,all',none',Nat.add_zero]
          simp only [more,List.countP_replicate,le_refl,Nat.lt_succ_self,and_self,
            decide_true,ite_true]
          dsimp only [keep]; rw [List.length_take]; dsimp only [rises]; rw [ac]; omega
        · have lt : i < k := by omega
          let f (p : Nat × Nat) := decide (p.1 ≤ i ∧ i < p.2)
          have orig : s.countP f=h i := counts i lt
          have eh : ext.countP f=keep.countP f := same f f (by
            intro p pm; have xp := (ks pm).2; dsimp [f]; rw [xp]
            simp [lt,lt.trans (Nat.lt_succ_self _)])
          change (ext++(stop++inactive)++more).countP f=_
          rw [List.countP_append,List.countP_append,eh,←split f,orig]
          simp [more,f,List.countP_replicate,lt.not_ge]
      · intro i le; let f (p : Nat × Nat) := decide (p.1=i); have e := same f f (fun _ _ => rfl)
        change (ext++(stop++inactive)++more).countP f=_
        rw [List.countP_append,List.countP_append,e,←split f]; by_cases eq : i=k
        · subst i
          have z : s.countP f=0 := by
            apply List.countP_eq_zero.mpr; intro p pm; have ⟨a,b⟩ := ok p pm; dsimp [f]; simp; omega
          simp [more,List.countP_replicate,z,f] at *
        · have o : s.countP f=rises h i := ss i (by omega)
          rw [o]; simp [more,List.countP_replicate,f,Ne.symm eq]
      · have lengths := old.length_eq; simp only [List.length_append] at lengths
        simp only [t,ext,more,List.length_append,List.length_map,List.length_replicate,
          List.range_succ,List.map_append,List.map_cons,List.map_nil,List.sum_append,List.sum_cons,
          List.sum_nil] at *
        omega
  obtain ⟨s,ok,hg,st,ln⟩ := build n; refine ⟨local',s,⟨ok,hg⟩,st,ln,?_⟩
  refine ⟨⟨s,⟨ok,hg⟩,ln⟩,?_⟩; rintro _ ⟨v,vok,rfl⟩
  exact (List.sum_le_sum (fun i m => local' v vok i (List.mem_range.mp m))).trans (total v n)

end TapeStroke
