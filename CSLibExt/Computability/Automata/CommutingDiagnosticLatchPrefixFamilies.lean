/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Order.Bounds.Defs
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Basic
import Mathlib.Tactic

/-! # Feasible prefix families recognized by commuting three-state diagnostics -/

@[expose] public section
namespace DiagnosticLatch
open Finset

/-- **A diagnostic latch has a permanently dead state and two live states.**
The live-dark and dead starts form the tested pair. Only the lit state has positive output.
Intermediate outputs, not just the state after the last instruction, may be inspected.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, deterministic transition words, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies finite states. This three-state diagnostic is local. Defined here. -/
inductive State where | dead | dark | lit deriving DecidableEq

/-- **One killer instruction disables the latch; a winner lights it unless it is dead.**
There is a distinguished killer name and a finite set of winning names. A killer takes
priority if it is also listed as a winner. Other instructions leave the state unchanged.
A dead latch can never light, irrespective of the remaining input.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, deterministic transition words, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies letter actions. The latch updates are local. Defined here. -/
def act {I : Type*} [DecidableEq I] (a : I) (B : Finset I) (x : I) (s : State) : State :=
  if x = a then .dead else if x ∈ B ∧ s≠.dead then .lit else s

/-- **A positive latch transcript has a lit observation somewhere along the finite word.**
The initial state and the state after each successive instruction may be inspected. The dead
start never gives a positive observation. Firing from dark therefore distinguishes the two
starts, without requiring anything of the terminal state.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, deterministic transition words, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies word transitions. This intermediate observation is local. Defined here. -/
def fires {I : Type*} [DecidableEq I] (a : I) (B : Finset I) : State → List I → Prop
  | s,[] => s = .lit
  | s,x::w => s = .lit ∨ fires a B (act a B x s) w

private theorem terminal {I : Type*} [DecidableEq I] (a : I) (B : Finset I) (w : List I) :
    fires a B .lit w ∧ ¬fires a B .dead w := by
  induction w with
  | nil => simp [fires]
  | cons x l ih => constructor
                   · exact Or.inl rfl
                   · simp [fires,act,ih.2]

private theorem before {I : Type*} [DecidableEq I] (a : I) (B : Finset I) (p q : List I)
    (fresh : a ∉ p) : fires a B .dark (p++a::q) ↔ ∃ x ∈ p, x ∈ B := by
  induction p with
  | nil => simp [fires,act,(terminal a B q).2]
  | cons x p ih =>
    have xa : x ≠ a := by aesop
    have ap : a ∉ p := by aesop
    by_cases lit : x ∈ B
    · simp [fires,act,xa,lit,(terminal a B (p++a::q)).1]
    · simp [fires,act,xa,lit,ih ap]

private def trail {I : Type*} [DecidableEq I] (F : Finset I → Prop) (S : Finset I) : List I → Prop
  | [] => F S
  | x::l => F S ∧ trail F (insert x S) l

private theorem beginAt {I : Type*} [DecidableEq I] {F : Finset I → Prop} {S : Finset I}
    {w : List I} (ok : trail F S w) : F S := by cases w with | nil => exact ok | cons => exact ok.1

private theorem cat {I : Type*} [DecidableEq I] (F : Finset I → Prop) (S : Finset I)
    (p q : List I) :
    trail F S (p++q) ↔ trail F S p ∧ trail F (S ∪ p.toFinset) q := by
  induction p generalizing S with
  | nil =>
    simp only [List.nil_append,trail,List.toFinset_nil,union_empty]
    exact ⟨fun h => ⟨beginAt h,h⟩,And.right⟩
  | cons a p ih =>
    simp only [List.cons_append,trail,ih,List.toFinset_cons,insert_union,union_insert,and_assoc]

private theorem endAt {I : Type*} [DecidableEq I] (F : Finset I → Prop) (S : Finset I) (p : List I)
    (v : trail F S p) : F (S ∪ p.toFinset) := ((cat F S p []).mp (by simpa using v)).2

private theorem construct {I : Type*} [DecidableEq I] (F : Finset I → Prop) (zero : F ∅)
    (acc : ∀ S, F S → S.Nonempty → ∃ a ∈ S, F (S.erase a)) (S : Finset I) (yes : F S) :
    ∃ p : List I, p.Nodup ∧ p.toFinset = S ∧ trail F ∅ p := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases ne : S.Nonempty
    · obtain ⟨a,ha,rest⟩:=acc S yes ne; obtain ⟨p,nod,hp,ok⟩:=ih _ (erase_ssubset ha) rest
      have fresh : a ∉ p := by simp [←List.mem_toFinset,hp]
      refine ⟨p++[a],by
        apply List.nodup_append.mpr; refine ⟨nod,by simp,?_⟩
        intro x hx y hy eq; obtain rfl:=List.mem_singleton.mp hy; exact fresh (eq ▸ hx),
        by simp [hp,ha],(cat ..).mpr ⟨ok,?_⟩⟩
      simp [trail,hp,ha,rest,yes]
    · have emp:=not_nonempty_iff_eq_empty.mp ne; subst S; exact ⟨[],by simp,rfl,zero⟩

private theorem augment {I : Type*} [DecidableEq I] (F : Finset I → Prop)
    (join : ∀ X Y, F X → F Y → F (X ∪ Y)) (S : Finset I) (yes : F S)
    (p : List I) (ok : trail F ∅ p) (notSub : ¬p.toFinset ⊆ S) : ∃ a ∉ S, F (insert a S) := by
  induction p using List.reverseRecOn with
  | nil => simp at notSub
  | append_singleton p a ih =>
    obtain ⟨old,last⟩:=(cat ..).mp ok
    by_cases sub : p.toFinset ⊆ S
    · have sa : a ∉ S := by intro ha; apply notSub; simpa using insert_subset ha sub
      have good := endAt F ∅ (p++[a]) ok
      have t:=join S (insert a p.toFinset) yes (by simpa using good)
      exact ⟨a,sa,by simpa [union_eq_left.mpr sub] using t⟩
    · exact ih old sub

private theorem finish {I : Type*} [Fintype I] [DecidableEq I] (F : Finset I → Prop)
    (join : ∀ X Y, F X → F Y → F (X ∪ Y)) (word : List I) (all : word.toFinset = univ)
    (ok : trail F ∅ word) (S : Finset I) (fs : F S) :
    ∃ q : List I, q.Nodup ∧ (∀ x ∈ q, x ∉ S) ∧ S ∪ q.toFinset = univ ∧ trail F S q := by
  generalize e : Fintype.card I-S.card = k
  induction k using Nat.strong_induction_on generalizing S with
  | ind k ih =>
    by_cases full : S = univ
    · exact ⟨[],by simp,by simp,by simpa using full,fs⟩
    have sub : ¬word.toFinset ⊆ S := by rw [all]; simpa [univ_subset_iff] using full
    obtain ⟨a,fresh,good⟩:=augment _ join S fs word ok sub
    have lt:=card_lt_card (ssubset_univ_iff.mpr full)
    obtain ⟨q,nod,off,covers,path⟩:=ih (Fintype.card I-(insert a S).card)
      (by rw [card_insert_of_notMem fresh]; simp only [card_univ] at lt; omega) _ good rfl
    have aq : a ∉ q := fun h => off a h (mem_insert_self ..)
    refine ⟨a::q,List.nodup_cons.mpr ⟨aq,nod⟩,?_,by simpa [insert_union] using covers,fs,path⟩
    intro x hx; rcases List.mem_cons.mp hx with rfl|h; · exact fresh
    exact fun m => off x h (mem_insert_of_mem m)

private theorem test {I : Type*} [Fintype I] [DecidableEq I] (F : Finset I → Prop) (zero : F ∅)
    (join : ∀ X Y, F X → F Y → F (X ∪ Y)) (w : List I) (nod : w.Nodup) (all : w.toFinset = univ) :
    trail F ∅ w ↔ ∀ X a, F X → a ∉ X → ¬F (insert a X) → fires a ((univ.erase a)\X) .dark w := by
  constructor
  · intro path X a fX ax block
    have aw : a ∈ w := by simp [←List.mem_toFinset,all]
    obtain ⟨p,q,rfl⟩:=List.append_of_mem aw
    have ap : a ∉ p := fun h => (List.nodup_append.mp nod).2.2 a h a (by simp) rfl
    apply (before _ _ _ _ ap).mpr; by_contra! none
    have sub : p.toFinset ⊆ X := by
      intro x hx; have xp:=List.mem_toFinset.mp hx; have xa : x ≠ a := fun e => ap (e ▸ xp)
      have t:=none x xp; simpa [xa] using t
    have h:=((cat ..).mp path).2.2
    have f:=beginAt h; simp only [empty_union] at f; apply block
    simpa [union_eq_left.mpr sub] using join X (insert a p.toFinset) fX f
  · intro passed
    have allP (p : List I) (part : ∃ q, w = p++q) : trail F ∅ p := by
      induction p using List.reverseRecOn with
      | nil => exact zero
      | append_singleton p a ih =>
        obtain ⟨q,eq⟩:=part; simp only [List.append_assoc,List.singleton_append] at eq
        have old:=ih ⟨a::q,eq⟩; have fx:=endAt F ∅ p old; rw [empty_union] at fx
        have ap : a ∉ p := fun h => (List.nodup_append.mp (eq ▸ nod)).2.2 a h a (by simp) rfl
        have newF : F (insert a p.toFinset) := by
          by_contra bad; have tap:=passed _ a fx (by simpa using ap) bad; rw [eq] at tap
          obtain ⟨x,hx,win⟩:=(before _ _ _ _ ap).mp tap
          exact (mem_sdiff.mp win).2 (List.mem_toFinset.mpr hx)
        apply (cat ..).mpr; simp [trail,old,fx,newF]
    exact allP w ⟨[],by simp⟩

/-- **Commuting idempotent latches realize every accessible union-closed prefix family.**
The instruction roster is finite. Its feasible sets include the empty and full rosters, are
closed under binary unions, and every nonempty feasible set has a removable member leaving a
feasible set. For each feasible set and each outside instruction that cannot be added, use one
latch killed by that instruction and lit by other instructions outside the set. Each latch has
commuting idempotent letter updates. A set is feasible exactly when it occurs as a prefix set
of a permutation whose transcript distinguishes the dark and dead starts of every such latch.
All latches see the same word; the final state need not distinguish the two starts.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, deterministic transition words, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies deterministic words and states. The diagnostic realization is local. Proved here. -/
theorem represent {I : Type*} [Fintype I] [DecidableEq I] (F : Finset I → Prop)
    (zero : F ∅) (full : F univ) (join : ∀ X Y, F X → F Y → F (X ∪ Y))
    (acc : ∀ S, F S → S.Nonempty → ∃ a ∈ S, F (S.erase a)) :
    (∀ (a : I) (B : Finset I) x y s, act a B x (act a B y s) = act a B y (act a B x s) ∧
      act a B x (act a B x s) = act a B x s) ∧
    ∀ S, F S ↔ ∃ p q : List I, p.toFinset = S ∧ (p++q).Nodup ∧ (p++q).toFinset = univ ∧
      ∀ X a, F X → a ∉ X → ¬F (insert a X) → fires a ((univ.erase a)\X) .dark (p++q) := by
  classical
  refine ⟨?_,fun S => ⟨?_,?_⟩⟩
  · intro a B x y s; cases s <;> simp only [act] <;> split_ifs <;> simp_all
  · intro good; obtain ⟨p,nod,hp,path⟩:=construct F zero acc S good
    obtain ⟨w,_,hw,ok⟩:=construct F zero acc univ full
    obtain ⟨q,nq,off,total,ext⟩:=finish F join w hw ok S good
    have dis : (p++q).Nodup := List.nodup_append.mpr ⟨nod,nq,fun x hx y hy eq =>
      off y hy (hp ▸ eq ▸ List.mem_toFinset.mpr hx)⟩
    have all : (p++q).toFinset = univ := by rwa [List.toFinset_append,hp]
    refine ⟨p,q,hp,dis,all,(test F zero join _ dis all).mp ?_⟩
    exact (cat ..).mpr ⟨path,by simpa [hp] using ext⟩
  · rintro ⟨p,q,rfl,nod,all,pass⟩; have path:=(test F zero join _ nod all).mpr pass
    simpa using endAt F ∅ p ((cat ..).mp path).1


/-- **Maximal blocked contexts give the exact minimum number of latches for one instruction.**
On a finite roster take a union-closed family of feasible seen sets and one named instruction
not yet used. Its latch bank must say immediately, in every feasible such context, whether
adding that instruction stays feasible: each latch needs some winner already seen before
the named instruction kills it. Among arbitrary banks of winner sets, the minimum number of
latches equals the number of inclusion-maximal feasible contexts where the instruction is
absent and blocked. For each such context one may choose precisely the winners outside that
context other than the killer. This is a per-instruction test and does not assume a unique
choice of winning sets for all optimal banks.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, deterministic transition words, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies deterministic input letters. The minimal diagnostic bank is local. Proved here. -/
theorem minimum {I : Type*} [Fintype I] [DecidableEq I] (F : Finset I → Prop) [DecidablePred F]
    (join : ∀ X Y, F X → F Y → F (X ∪ Y)) (a : I) :
    let blocked := univ.filter (fun X : Finset I => F X ∧ a ∉ X ∧ ¬F (insert a X))
    let rim := blocked.filter (fun X => ∀ Y ∈ blocked, X ⊆ Y → Y=X)
    let fits := fun bank : Finset (Finset I) => ∀ S, F S → a ∉ S →
      (F (insert a S) ↔ ∀ W ∈ bank, ∃ x ∈ S, x ∈ W)
    IsLeast {n | ∃ bank, fits bank ∧ bank.card=n} rim.card := by
  classical
  intro blocked rim fits
  have boundary (X : Finset I) : X∈rim ↔ X∈blocked ∧ ∀ Y ∈ blocked, X ⊆ Y → Y=X := by
    simp only [rim,mem_filter]
  let W:=fun X : Finset I => (univ.erase a) \ X
  let B:=rim.image W
  have entry {X} (h : X∈blocked) : F X ∧ a ∉ X ∧ ¬F (insert a X) := (mem_filter.mp h).2
  have valid : fits B := by
    intro S fs fresh; constructor
    · intro yes V hv; obtain ⟨X,hx,rfl⟩:=mem_image.mp hv
      have ⟨ok,_,bad⟩:=entry ((boundary X).mp hx).1
      have outside : ¬ S ⊆ X := by
        intro sub; apply bad; simpa [insert_union,union_eq_right.mpr sub] using join _ _ yes ok
      obtain ⟨x,hs,no⟩:=not_subset.mp outside
      exact ⟨x,hs,mem_sdiff.mpr ⟨mem_erase.mpr ⟨fun e => fresh (e ▸ hs),mem_univ _⟩,no⟩⟩
    · intro seen; by_contra bad
      have here : S∈blocked := mem_filter.mpr ⟨mem_univ _,fs,fresh,bad⟩
      let U:=blocked.filter (fun X => S ⊆ X)
      obtain ⟨X,hx,maxi⟩:=exists_max_image U Finset.card ⟨S,mem_filter.mpr ⟨here,Subset.rfl⟩⟩
      have ⟨ok,sub⟩:=mem_filter.mp hx; have extreme : X∈rim := by
        refine (boundary X).mpr ⟨ok,fun Y hY le => (eq_of_subset_of_card_le le ?_).symm⟩
        exact maxi Y (mem_filter.mpr ⟨hY,sub.trans le⟩)
      obtain ⟨x,inside,outside⟩:=seen (W X) (mem_image_of_mem _ extreme)
      exact (mem_sdiff.mp outside).2 (sub inside)
  have lower (bank) (t : fits bank) : rim.card ≤ bank.card := by
    have missing X (rx : X∈rim) : ∃ V ∈ bank, ∀ x ∈ X, x ∉ V := by
      obtain ⟨good,no,off⟩:=entry ((boundary X).mp rx).1
      by_contra! all; exact off ((t _ good no).mpr all)
    choose pick available dis using missing
    let f := fun X => if h : X∈rim then pick X h else ∅
    apply card_le_card_of_injOn f (fun X h => by
      change X ∈ rim at h; simpa [f,h] using available X h)
    intro X hx Y hy eq; change X ∈ rim at hx; change Y ∈ rim at hy
    have same : pick X hx=pick Y hy := by simpa [f,hx,hy] using eq
    have ⟨bx,mx⟩:=(boundary X).mp hx; have ⟨by',my⟩:=(boundary Y).mp hy
    obtain ⟨fx,ax,_⟩:=entry bx; obtain ⟨fy,ay,_⟩:=entry by'
    have both := join X Y fx fy; have absent : a∉X ∪ Y := by simp [ax,ay]
    have fail : ¬F (insert a (X ∪ Y)) := by
      intro can; obtain ⟨x,one,win⟩:=(t _ both absent).mp can (pick X hx) (available X hx)
      exact (mem_union.mp one).elim (fun h => dis X hx x h win) (fun h => dis Y hy x h (same ▸ win))
    have joined : X ∪ Y ∈ blocked := mem_filter.mpr ⟨mem_univ _,both,absent,fail⟩
    exact (mx _ joined subset_union_left).symm.trans (my _ joined subset_union_right)
  refine ⟨⟨B,valid,le_antisymm card_image_le (lower B valid)⟩,?_⟩
  rintro k ⟨bank,fit,rfl⟩; exact lower bank fit

end DiagnosticLatch
