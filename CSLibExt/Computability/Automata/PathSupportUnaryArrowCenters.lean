/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic

/-! # Orientations behind a unary transition path -/

@[expose] public section
namespace ArrowCenter
open Finset

/-- **A doubled center points every state toward a fixed vertex or a reciprocal edge.**
Even centers name vertices; odd centers lie strictly between consecutive vertices.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, deterministic transitions, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies state transitions. The path update is local. Defined here. -/
def arrow (k i : Nat) := if 2*i < k then i+1 else if k < 2*i then i-1 else i

/-- **Partial successor menus filter exactly the possible centers of a full path support.**
On the states from zero through $n$, a unary transition stays or moves one step, and
every neighboring pair is traversed in at least one direction. A menu may allow
all addresses at an unprobed state. Each compatible successor table has a unique
center and each surviving center gives exactly one such table.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, deterministic transitions, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source supplies
deterministic machines. The path-support inverse is local. Proved here. -/
theorem calibrate (n : Nat) (allow : Fin (n + 1) → Finset Nat) :
    let ok := fun f : Fin (n+1) → Nat =>
      (∀ i,f i ≤ n ∧ f i ≤ i.val+1 ∧ i.val ≤ f i+1 ∧ f i ∈ allow i) ∧
      ∀ i : Fin n,f i.castSucc=i.val+1 ∨ f i.succ=i.val
    let K := (range (2*n+1)).filter (fun k => ∀ i,arrow k i.val ∈ allow i)
    (∀ f,ok f ↔ ∃! k,k ∈ K ∧ ∀ i,f i=arrow k i.val) ∧ Nat.card {f // ok f}=K.card := by
  classical
  intro ok K
  have uniq {k l} (kn : k ≤ 2*n) (ln : l ≤ 2*n) (e : ∀ i : Fin (n+1),arrow k i.val=arrow l i.val) :
      k=l := by
    have ordered k l (hk : k ≤ 2*n) (lt : k<l)
        (agree : ∀ i : Fin (n+1),arrow k i.val=arrow l i.val) : False := by
      by_cases ev : k%2=0
      · have eq := agree ⟨k/2,by omega⟩; dsimp [arrow] at eq; split_ifs at eq <;> omega
      · have eq := agree ⟨(k+1)/2,by omega⟩; dsimp [arrow] at eq; split_ifs at eq <;> omega
    by_contra ne; rcases lt_or_gt_of_ne ne with lt|lt
    · exact ordered _ _ kn lt e
    · exact ordered _ _ ln lt (fun i => (e i).symm)
  have model (k) (hm : k ∈ K) : ok (fun i => arrow k i.val) := by
    obtain ⟨kr,menu⟩ := mem_filter.mp hm; have lim := mem_range.mp kr
    refine ⟨fun i => ⟨?_,?_,?_,menu i⟩,?_⟩ <;> try (dsimp [arrow]; split_ifs <;> omega)
    intro i; dsimp [arrow]; split_ifs <;> omega
  have existence (f) (v : ok f) : ∃ k,k ∈ K ∧ ∀ i,f i=arrow k i.val := by
    let F := fun i => f ⟨min i n,by omega⟩
    have read (i : Fin (n+1)) : F i.val=f i := by dsimp [F]; congr 2; omega
    have local' i (hi : i ≤ n) : F i ≤ n ∧ F i ≤ i+1 ∧ i ≤ F i+1 := by
      let j : Fin (n+1) := ⟨i,by omega⟩; have e := v.1 j; rw [←read j] at e
      exact ⟨e.1,e.2.1,e.2.2.1⟩
    have edges i (hi : i<n) : F i=i+1 ∨ F (i+1)=i := by
      let j : Fin n := ⟨i,hi⟩; have e := v.2 j
      rw [←read j.castSucc,←read j.succ] at e; exact e
    have ex : ∃ i,F i ≤ i := ⟨n,(local' n le_rfl).1⟩; let j := Nat.find ex
    have jn : j ≤ n := Nat.find_min' ex (local' n le_rfl).1; have down : F j ≤ j := Nat.find_spec ex
    have before i (lt : i<j) : F i=i+1 := by
      have h := Nat.find_min ex lt; have := local' i (by omega); omega
    have after t (tn : j+t+1 ≤ n) : F (j+t+1)=j+t := by
      induction t with
      | zero => have e := edges j (by omega); simp; omega
      | succ t ih => have e := edges (j+t+1) (by omega); have z := ih (by omega)
                     change F (j+t+1+1)=j+t+1; omega
    let k := if F j=j then 2*j else 2*j-1
    have value (i : Fin (n+1)) : f i=arrow k i.val := by
      rw [←read]; have jj := local' j jn; by_cases a : i.val<j
      · rw [before _ a]; dsimp [arrow,k]; split_ifs <;> omega
      · by_cases b : i.val=j
        · rw [b]; dsimp [arrow,k]; split_ifs <;> omega
        · have e := after (i.val-j-1) (by omega)
          rw [show j+(i.val-j-1)+1=i.val by omega] at e; dsimp [arrow,k]; split_ifs <;> omega
    exact ⟨k,mem_filter.mpr ⟨mem_range.mpr (by dsimp [k]; split_ifs <;> omega),
      fun i => (value i) ▸ (v.1 i).2.2.2⟩,value⟩
  have exact' f : ok f ↔ ∃! k,k ∈ K ∧ ∀ i,f i=arrow k i.val := by
    constructor
    · intro v; obtain ⟨k,km,eq⟩ := existence f v; refine ⟨k,⟨km,eq⟩,?_⟩; rintro l ⟨lm,le⟩
      apply uniq (by have := mem_range.mp (mem_filter.mp lm).1; omega)
        (by have := mem_range.mp (mem_filter.mp km).1; omega) (fun i => (le i).symm.trans (eq i))
    · rintro ⟨k,⟨km,e⟩,_⟩; rw [funext e]; exact model _ km
  refine ⟨exact',?_⟩; let equiv : ↥K ≃ {f // ok f} :=
    { toFun := fun k => ⟨_,model _ k.2⟩
      invFun := fun f => ⟨(existence _ f.2).choose,(existence _ f.2).choose_spec.1⟩
      left_inv := fun k => by
        apply Subtype.ext
        change (existence _ (model _ k.2)).choose=k.val
        have h := (existence _ (model _ k.2)).choose_spec
        exact uniq (by have b := mem_range.mp (mem_filter.mp h.1).1; omega)
          (by have b := mem_range.mp (mem_filter.mp k.2).1; omega) (fun i => (h.2 i).symm)
      right_inv := fun f => Subtype.ext
        (funext (fun i => ((existence _ f.2).choose_spec.2 i).symm)) }
  simpa using Nat.card_congr equiv.symm

end ArrowCenter
