/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Image
import Mathlib.Tactic

/-! # Exact hit calendars for offline block retention -/

@[expose] public section
namespace HitCalendar
open Finset

/-- **The live blocks before a request are precisely those awaiting a designated next hit.**
A future hit keeps its block live while no intervening request can reload it.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, tape configurations, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source gives
ordered tape addresses. Defined here. -/
def live {A : Type*} [DecidableEq A] (req : Nat → A) (H : Finset Nat) (i : Nat) :=
  (H.filter (fun j => i≤j ∧ ∀ k ∈ Ico i j,req k≠req j)).image req

/-- **An empty cache may retain old blocks and may load only the block just requested.**
The state at time $i$ is the cache immediately before request $i$. No prefetching is
allowed; the requested block need not be kept. The capacity applies to each state.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, tape configurations, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture gives
tape addresses. The cache rules are local. Defined here. -/
def Schedule {A : Type*} [DecidableEq A] (n : Nat) (req : Nat → A) (cap : Nat → Nat)
    (C : Nat → Finset A) := C 0=∅ ∧ (∀ i < n,C (i+1) ⊆ insert (req i) (C i)) ∧
      ∀ i≤n,(C i).card≤cap i

/-- **The exact hit times determine the least feasible cache at every clock.**
Assume hits are requested only within the trace. Feasibility means two things: no
first request for a block is marked as a hit, and the compulsory resident sets fit
all time-dependent capacities. If feasible, those very sets serve exactly the named
hits and are included in every realizing cache. Their peak size is the least uniform
capacity whenever there are no marked first requests, also on the empty trace.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, tape configurations, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture gives
cell addresses; this cache model is defined locally. Proved here. -/
theorem calendar {A : Type*} [DecidableEq A] (n : Nat) (req : Nat → A) (H : Finset Nat)
    (within : ∀ j ∈ H, j < n) (cap : Nat → Nat) :
    let L := live req H
    let prev := ∀ j ∈ H,∃ i < j,req i=req j
    let serves := fun C : Nat → Finset A => ∀ i < n,req i ∈ C i ↔ i ∈ H
    let peak := (range (n+1)).sup (fun i => (L i).card)
    ((∃ C,Schedule n req cap C ∧ serves C) ↔ prev ∧ ∀ i≤n,(L i).card≤cap i) ∧
    (∀ C,Schedule n req cap C → serves C → ∀ i≤n,L i ⊆ C i) ∧
    (prev → Schedule n req (fun _ => peak) L ∧ serves L ∧
      ∀ k,(∃ C,Schedule n req (fun _ => k) C ∧ serves C) ↔ peak≤k) := by
  classical
  intro L prev serves peak
  have mem (x i) : x ∈ L i ↔ ∃ j ∈ H,i≤j ∧ (∀ k,i≤k → k < j → req k≠req j) ∧ req j=x := by
    simp [L,live]; grind
  have exact' : serves L := by
    intro i _; constructor
    · intro h; obtain ⟨j,jm,ij,skip,e⟩ := (mem _ _).1 h
      by_cases eq : i=j; · simpa [eq] using jm
      exact (skip i le_rfl (by omega) e.symm).elim
    · intro m; exact (mem _ _).2 ⟨i,m,le_rfl,by intro k h h'; omega,rfl⟩
  have init : L 0=∅ ↔ prev := by
    constructor
    · intro e j m; by_contra! no
      have hit := (mem (req j) 0).2 ⟨j,m,by omega,fun k _ lt => no k lt,rfl⟩; simp [e] at hit
    · intro p; apply eq_empty_iff_forall_notMem.mpr; intro x xm
      obtain ⟨j,jm,_,skip,_⟩ := (mem _ _).1 xm
      obtain ⟨k,lt,e⟩ := p j jm; exact skip k (by omega) lt e
  have transition (i) : L (i+1) ⊆ insert (req i) (L i) := by
    intro x xm; obtain ⟨j,jm,ij,skip,rfl⟩ := (mem _ _).1 xm; by_cases e : req j=req i
    · simp [e]
    · apply mem_insert_of_mem; apply (mem _ _).2; refine ⟨j,jm,by omega,?_,rfl⟩
      intro k ik kj; by_cases eq : k=i; · simpa [eq] using Ne.symm e
      exact skip k (by omega) kj
  have least {c C} (ok : Schedule n req c C) (hits : serves C) (i) (_ : i≤n) : L i ⊆ C i := by
    intro x h; obtain ⟨j,jm,ij,skip,rfl⟩ := (mem _ _).1 h
    have back (k) (lo : i≤k) (hi : k≤j) : req j ∈ C k := by
      induction d : j-k using Nat.strong_induction_on generalizing k with | ind d ih =>
        by_cases eq : k=j; · simpa [eq] using (hits j (within j jm)).2 jm
        have m := ih (j-(k+1)) (by omega) (k+1) (by omega) (by omega) rfl
        exact (mem_insert.mp (ok.2.1 k (by have := within j jm; omega) m)).resolve_left
          (Ne.symm (skip k lo (by omega)))
    exact back i le_rfl ij
  have iff' (c) : (∃ C,Schedule n req c C ∧ serves C) ↔ prev ∧ ∀ i≤n,(L i).card≤c i := by
    constructor
    · rintro ⟨C,ok,hs⟩; have e := least ok hs 0 (by omega); rw [ok.1] at e
      exact ⟨init.1 (subset_empty.mp e),fun i le =>
        (card_le_card (least ok hs i le)).trans (ok.2.2 i le)⟩
    · rintro ⟨p,lim⟩; exact ⟨L,⟨init.2 p,fun i _ => transition i,lim⟩,exact'⟩
  refine ⟨iff' cap,fun _ h hs => least h hs,?_⟩; intro p
  have budget (k) : peak≤k ↔ ∀ i≤n,(L i).card≤k := by simp [peak]
  exact ⟨⟨init.2 p,fun i _ => transition i,(budget _).1 le_rfl⟩,exact',
    fun k => by rw [iff']; simp [p,budget]⟩

end HitCalendar
