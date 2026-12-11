/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Max
import Mathlib.Tactic

/-! # Reusable slots for closed lifetimes in a fixed schedule -/

@[expose] public section
namespace LiveSlots

/-- **List the values simultaneously live at an integer time in the given schedule.**
Both endpoints belong to a lifetime. A value read for the last time at $t$ therefore
conflicts with one born at $t$. Empty lifetimes are excluded by the allocation theorem.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §6.1, Definition 6.1 and evaluation of acyclic gates, p. 102,
<https://theory.cs.princeton.edu/complexity/book.pdf>. These intervals describe storage in one
fixed evaluation order of a circuit. -/
def live {I : Type*} (S : Finset I) (lo hi : I → Nat) (t : Nat) :=
  S.filter (fun i => lo i≤t ∧ t≤hi i)

/-- **The largest simultaneous live set is exactly the minimum slot requirement.**
Given any finite set of values and nonempty closed lifetimes, a $k$-slot assignment
exists exactly when every live set has size at most $k$. The construction removes a
last-starting interval and reuses a color not seen at its start. Values outside the set
are unconstrained. No reordering of gates or recomputation of discarded values is allowed.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §6.1, Definition 6.1 and evaluation of acyclic gates, p. 102,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The book defines an acyclic circuit and
evaluates its gates. The storage criterion is proved here in a fixed-schedule interval model
rather than a pebble game. -/
theorem allocate {I : Type*} (S : Finset I) (lo hi : I → Nat) (k : Nat)
    (valid : ∀ i ∈ S, lo i ≤ hi i) :
    (∃ c : I → Nat, (∀ i ∈ S, c i<k) ∧ ∀ t, Set.InjOn c (live S lo hi t : Set I)) ↔
      ∀ t, (live S lo hi t).card≤k := by
  classical
  constructor
  · rintro ⟨c,range,unique⟩ t; have eq := Finset.card_image_of_injOn (unique t)
    have sub : (live S lo hi t).image c ⊆ Finset.range k := Finset.image_subset_iff.mpr
      (fun _ h => Finset.mem_range.mpr (range _ (Finset.mem_filter.mp h).1))
    simpa [eq] using Finset.card_le_card sub
  · intro capacity
    induction S using Finset.strongInductionOn
    rename_i S ih
    by_cases ne : S.Nonempty
    · obtain ⟨a,ha,maximal⟩ := Finset.exists_max_image S lo ne
      let T := S.erase a
      have ss : T ⊂ S := Finset.erase_ssubset ha
      have sub : T ⊆ S := Finset.erase_subset ..
      have layer (t) : live T lo hi t ⊆ live S lo hi t := Finset.filter_subset_filter _ sub
      obtain ⟨c,rng,inj⟩ := ih T ss (fun i m => valid i (sub m))
        (fun t => (Finset.card_le_card (layer t)).trans (capacity t))
      let active := live T lo hi (lo a)
      have notA : a ∉ active := by simp [active,live,T]
      have aS : a ∈ live S lo hi (lo a) := Finset.mem_filter.mpr ⟨ha,le_rfl,valid a ha⟩
      have fewer : active.card<k := lt_of_lt_of_le (Finset.card_lt_card
        (Finset.ssubset_iff_subset_ne.mpr ⟨layer _,fun e => notA (e ▸ aS)⟩)) (capacity _)
      have unused : ∃ j<k, j ∉ active.image c := by
        by_contra! all; have bound := Finset.card_le_card (show Finset.range k ⊆ active.image c
          from fun i m => all _ (Finset.mem_range.mp m)); simp at bound
        have := Finset.card_image_le (f:=c) (s:=active); omega
      obtain ⟨v,hv,free⟩ := unused
      refine ⟨Function.update c a v,?_,?_⟩
      · intro i m; by_cases e : i=a
        · simp [e,hv]
        · simpa [Function.update_of_ne e] using rng i (Finset.mem_erase.mpr ⟨e,m⟩)
      · intro t x hx y hy same
        have old (i : I) (hiS : i ∈ live S lo hi t) (other : i≠a) : i ∈ live T lo hi t := by
          obtain ⟨hin,span⟩ := Finset.mem_filter.mp hiS
          exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨other,hin⟩,span⟩
        have avoid (atime : a ∈ live S lo hi t) (i : I) (here : i ∈ live S lo hi t) (diff : i≠a) :
            c i≠v := by
          obtain ⟨mi,hlo,hhi⟩ := Finset.mem_filter.mp (old _ here diff)
          have h : i ∈ active := Finset.mem_filter.mpr ⟨mi,maximal _ (sub mi),
            (Finset.mem_filter.mp atime).2.1.trans hhi⟩
          intro e; exact free (e ▸ Finset.mem_image_of_mem c h)
        by_cases ex : x=a <;> by_cases ey : y=a
        · exact ex.trans ey.symm
        · subst x; exact False.elim (avoid hx y hy ey (by
            simpa only [Function.update_self,Function.update_of_ne ey] using same.symm))
        · subst y; exact False.elim (avoid hy x hx ex (by
            simpa only [Function.update_self,Function.update_of_ne ex] using same))
        · apply inj t (old _ hx ex) (old _ hy ey)
          simpa [Function.update_of_ne ex,Function.update_of_ne ey] using same
    · refine ⟨fun _ => 0,?_,?_⟩ <;> simp_all [Finset.not_nonempty_iff_eq_empty,live]
end LiveSlots
