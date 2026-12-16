/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.NumberTheory.Divisors
import Mathlib.Tactic

/-! # Joint orbit populations from anonymous two-clock readings -/

@[expose] public section
namespace OrbitBins
open Finset Function
universe u

/-- **Count the starts that coincide with themselves at two clocks separated by a lag.**
A positive lag tests a return at the later position, not equality of output bits.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, deterministic transitions, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source gives
deterministic transitions. The two-clock population is local. Defined here. -/
def hits {Q : Type*} [Fintype Q] [DecidableEq Q] (f : Q → Q) (t p : Nat) :=
  (univ.filter (fun x => f^[t+p] x=f^[t] x)).card

/-- **Count starts first entering a cycle of specified period at a given clock.**
Only positive periods describe cycles. At clock zero the starts counted are already
on that cycle; at later clocks a previously cyclic start must not be counted again.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, deterministic transitions, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture gives
unary runs. The joint tail and cycle bins are local. Defined here. -/
noncomputable def entrants {Q : Type*} [Fintype Q] (f : Q → Q) : Nat → Nat → Nat
  | 0,p => (univ.filter (fun x => minimalPeriod f x=p)).card
  | t+1,p => (univ.filter (fun x => minimalPeriod f (f^[t+1] x)=p ∧
      minimalPeriod f (f^[t] x)≠p)).card

/-- **Two-clock counts determine the joint tail and cycle inventory, and conversely.**
The machines may have different finite state spaces. Start identities are forgotten, but
both clocks refer to the same start. No claim is made that the transitions between
named states or the branching pattern outside the cycles can be recovered.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, deterministic transitions, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text supplies
deterministic runs. The anonymous orbit-population inverse is local. Proved here. -/
theorem identify {Q R : Type u} [Fintype Q] [Fintype R] [DecidableEq Q] [DecidableEq R]
    (f : Q → Q) (g : R → R) :
    (∀ t p,0 < p → hits f t p=hits g t p) ↔
      ∀ t p,0 < p → entrants f t p=entrants g t p := by
  classical
  let B {A : Type u} [Fintype A] (F : A → A) t p := univ.filter
    (fun x => minimalPeriod F (F^[t] x)=p)
  have decomp {A : Type u} [Fintype A] [DecidableEq A] (F : A → A) t p (hp : 0 < p) :
      hits F t p=∑ k ∈ p.divisors,(B F t k).card := by
    dsimp only [hits,B]; rw [sum_card_fiberwise_eq_card_filter]; congr 1; ext x
    simp only [mem_filter,mem_univ,true_and,Nat.mem_divisors]
    rw [Nat.add_comm t p,iterate_add_apply]
    exact ⟨fun e => ⟨isPeriodicPt_iff_minimalPeriod_dvd.mp e,hp.ne'⟩,
      fun e => isPeriodicPt_iff_minimalPeriod_dvd.mpr e.1⟩
  have delta {A : Type u} [Fintype A] [DecidableEq A] (F : A → A) t p (hp : 0 < p) :
      entrants F (t+1) p+(B F t p).card=(B F (t+1) p).card := by
    have sub : B F t p ⊆ B F (t+1) p := by
      intro x hx; have e := (mem_filter.mp hx).2
      apply mem_filter.mpr; refine ⟨mem_univ _,?_⟩; rw [iterate_succ_apply',minimalPeriod_apply _,e]
      exact minimalPeriod_pos_iff_mem_periodicPts.mp (e ▸ hp)
    have eq : univ.filter (fun x => minimalPeriod F (F^[t+1] x)=p ∧ minimalPeriod F (F^[t] x)≠p)=
        B F (t+1) p \ B F t p := by
      ext x; simp only [B,mem_sdiff,mem_filter,mem_univ,true_and]
    rw [entrants,eq,card_sdiff_of_subset sub]; have := card_le_card sub; omega
  constructor
  · intro obs
    have same t p (hp : 0 < p) : (B f t p).card=(B g t p).card := by
      induction p using Nat.strong_induction_on with
      | ind p ih =>
        have h := obs t p hp; rw [decomp _ _ _ hp,decomp _ _ _ hp] at h
        have pp : p ∈ p.divisors := Nat.mem_divisors.mpr ⟨dvd_rfl,hp.ne'⟩
        rw [←add_sum_erase _ _ pp,←add_sum_erase _ _ pp] at h
        have e : (∑ k ∈ p.divisors.erase p,(B f t k).card)=
            ∑ k ∈ p.divisors.erase p,(B g t k).card := by
          apply sum_congr rfl; intro k hk
          obtain ⟨ne,m⟩ := mem_erase.mp hk; have dv := (Nat.mem_divisors.mp m).1
          exact ih k (lt_of_le_of_ne (Nat.le_of_dvd hp dv) ne) (Nat.pos_of_dvd_of_pos dv hp)
        omega
    intro t p hp; cases t with
    | zero => exact same 0 p hp
    | succ t =>
      have a := delta f t p hp; have b := delta g t p hp; rw [same t p hp,same (t+1) p hp] at a
      omega
  · intro ent t p hp
    have same k (hk : 0 < k) : ∀ u,(B f u k).card=(B g u k).card := by
      intro u; induction u with
      | zero => exact ent 0 k hk
      | succ u ih =>
        have a := delta f u k hk; rw [ent _ k hk,ih] at a; exact a.symm.trans (delta g u k hk)
    rw [decomp _ _ _ hp,decomp _ _ _ hp]; apply sum_congr rfl
    intro k hk; exact same _ (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hk).1 hp) _

end OrbitBins
