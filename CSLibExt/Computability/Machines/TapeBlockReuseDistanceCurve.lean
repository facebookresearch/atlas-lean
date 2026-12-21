/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.List.TakeDrop
import Mathlib.Tactic

/-! # The complete LRU miss curve of a tape-block request trace -/

@[expose] public section
namespace TapeCache

/-- **A touch moves a requested block to the most-recent end, kept at the front of the list.**
The list is used without duplicates. No write-back or timing cost is included.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
describes addressed tape access. Defined here. -/
def touch {A : Type*} [DecidableEq A] (a : A) (s : List A) := a::s.erase a

/-- **The complete recency order is computed from a newest-first history.**
It contains each previously requested address once.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source supplies
the tape locations. Defined here. -/
def order {A : Type*} [DecidableEq A] : List A → List A
  | [] => [] | a::s => touch a (order s)

/-- **A bounded cache run reports the hit bits on a chronological request sequence.**
After each touch it keeps at most $k$ addresses. The initial resident list is explicit.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text supplies
the addressed access setting. Defined here. -/
def hits {A : Type*} [DecidableEq A] (k : Nat) : List A → List A → List Bool
  | _,[] => [] | S,a::s => decide (a ∈ S)::hits k ((touch a S).take k) s

/-- **The reuse inventory records a cold symbol or a distinct-block distance at every request.**
The history is newest first. Before the most recent previous copy of the requested block,
count distinct intervening addresses, not intervening clock ticks.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text gives the
tape-cell model. Defined here. -/
def log {A : Type*} [DecidableEq A] : List A → List A → List (Option Nat)
  | _,[] => [] | h,a::s =>
    (if a ∈ h then some ((h.takeWhile (· != a)).toFinset.card) else none)::log (a::h) s

/-- **At every capacity the miss count is the cold count plus the reuse-distance tail.**
Adjacent capacities differ by exactly the number of requests at the intervening distance.
Repeated visits to the same rival block charge it only once. A zero-capacity cache misses
every access; a first visit has no finite reuse distance.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source supplies
tape locations; the cache rule is additional. Proved here. -/
theorem curve {A : Type*} [DecidableEq A] (s : List A) (k : Nat) :
    let D := log [] s
    (hits k [] s=D.map (fun d => d.any (· < k))) ∧
    (hits k [] s).count false=D.count none+D.countP (fun d => d.any (k ≤ ·)) ∧
    (hits k [] s).count false=(hits (k+1) [] s).count false+D.count (some k) := by
  intro D
  have nd (h : List A) : (order h).Nodup := by
    induction h with
    | nil => simp [order]
    | cons a s ih => exact List.nodup_cons.mpr ⟨ih.not_mem_erase,ih.erase _⟩
  have members (h : List A) (a : A) : a ∈ order h ↔ a ∈ h := by
    induction h with
    | nil => simp [order]
    | cons b h ih => by_cases e : a=b <;> simp [order,touch,e,List.mem_erase_of_ne,ih]
  have concat (p h : List A) : order (p++h)=
      order p++(order h).filter (fun x => decide (x ∉ p)) := by
    induction p with
    | nil => simp [order]
    | cons a p ih =>
      simp only [List.cons_append,order,touch,ih,List.cons_append,List.cons.injEq,true_and]
      by_cases m : a ∈ p
      · rw [List.erase_append_left _ ((members ..).2 m)]; congr 1; apply List.filter_congr
        intro x _; simp; grind
      · rw [List.erase_append_right _ (fun v => m ((members ..).1 v))]
        rw [((nd h).filter _).erase_eq_filter,List.erase_of_not_mem (fun v => m ((members ..).1 v))]
        apply congrArg (order p ++ ·)
        rw [List.filter_filter]; apply List.filter_congr; intro x _; simp; grind
  have cut (a : A) (h : List A) (m : a ∈ h) : ∃ u v,h=u++a::v ∧ a ∉ u := by
    induction h with | nil => simp at m | cons b h ih =>
      by_cases e : b=a; · exact ⟨[],h,by simp [e],by simp⟩
      obtain ⟨u,v,rfl,no⟩ := ih ((List.mem_cons.mp m).resolve_left (Ne.symm e))
      exact ⟨b::u,v,rfl,by simp [no,Ne.symm e]⟩
  have trunc (a : A) (h : List A) (n : Nat) : ((touch a (h.take n)).take n)=(touch a h).take n := by
    cases n with
    | zero => simp
    | succ n => simp only [touch,List.take_succ_cons,List.cons.injEq,true_and]
                induction h generalizing n with
                | nil => simp
                | cons b h ih => cases n <;> by_cases e : b=a <;> simp_all [List.erase_cons_tail]
  have key (a : A) (h : List A) (n : Nat) : decide (a ∈ (order h).take n)=
      (if a ∈ h then some ((h.takeWhile (· != a)).toFinset.card) else none).any (· < n) := by
    by_cases m : a ∈ h
    · obtain ⟨u,v,rfl,no⟩ := cut a h m
      have eq : (u++a::v).takeWhile (· != a)=u := by
        rw [List.takeWhile_append_of_pos (by intro x xm; simp; grind)]; simp
      have recur := concat u (a::v)
      rw [order,touch,List.filter_cons_of_pos (by simpa using no)] at recur
      have pos : (order u).length=u.toFinset.card := by
        rw [←List.toFinset_card_of_nodup (nd u)]; congr 1; ext; simp [members]
      have idx : (order (u++a::v)).idxOf a=(order u).length := by
        rw [recur,List.idxOf_append]; simp [show a ∉ order u from fun h => no ((members ..).1 h)]
      simp only [List.mem_take_iff_idxOf_lt ((members ..).2 m),idx,pos,eq,ite_eq_left m,
        Option.any_some]
    · have no : a ∉ (order h).take n := fun v => m ((members ..).1 (List.mem_of_mem_take v))
      simp [m,no]
  have trace (h w : List A) (n) : hits n ((order h).take n) w=
      (log h w).map (fun d => d.any (· < n)) := by
    induction w generalizing h with
    | nil => rfl
    | cons a s ih => simp only [hits,log,List.map_cons,key,trunc]; exact congrArg _ (ih (a::h))
  have laws (ds : List (Option Nat)) : (ds.map (fun d => d.any (· < k))).count false=
        ds.count none+ds.countP (fun d => d.any (k ≤ ·)) ∧
      (ds.map (fun d => d.any (· < k))).count false=
        (ds.map (fun d => d.any (· < k+1))).count false+ds.count (some k) := by
    induction ds with
    | nil => simp
    | cons a s ih => cases a with
      | none => simp_all; omega
      | some j => rcases lt_trichotomy j k with le|eq|gt
                  · simp [le,le.ne,le.not_ge,le.le] at *; omega
                  · subst j; simp_all; omega
                  · simp [gt,gt.ne.symm,gt.not_ge,gt.le,gt.asymm] at *; omega
  have tr (n : Nat) : hits n [] s=D.map (fun d => d.any (· < n)) := by
    simpa only [order,List.take_nil] using trace [] s n
  rw [tr k,tr (k+1)]; exact ⟨rfl,laws D⟩

end TapeCache
