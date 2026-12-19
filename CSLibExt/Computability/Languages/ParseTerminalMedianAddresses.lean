/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Finset.Max
public import Mathlib.Data.List.Infix
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-! # Meeting addresses for weighted binary parse terminals -/

@[expose] public section
namespace TerminalMedian
open Finset

/-- **A nonroot prefix is an edge leading into all terminals below that address.**
Boolean letters record left and right branches. The supplied terminal addresses need
not all have the same length, or carry distinct weights.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, full binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source gives
ordered binary parse occurrences. Defined here. -/
def edges (T : Finset (List Bool)) := (T.biUnion (fun w => w.inits.toFinset)).erase []

/-- **The distance between addresses counts edges separating their endpoints.**
The supplied edge set contains the prefix paths to both addresses.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, full binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies the ordered parse shape. Defined here. -/
def distance (E : Finset (List Bool)) (x y : List Bool) :=
  ∑ e ∈ E,if (e <+: x ↔ e <+: y) then 0 else 1

/-- **Every weighted median lies on the majority side of every parse edge.**
Use all prefixes of the terminal addresses, together with the root, as candidate
meeting nodes. The objective is the sum of terminal distances times their natural
demands. Its exact minimum is the sum, over edges, of the smaller demand on either
side. A node is optimal exactly when no edge sends more than half the total demand
away from it. Only its parent side and its two child sides need be checked. A tie
allows both sides, and if the total is zero every node wins.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, full binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source gives
ordered binary parse shapes. The weighted objective is local. Proved here. -/
theorem median (T : Finset (List Bool)) (w : List Bool → Nat) :
    let E := edges T; let V := insert [] E
    let W := ∑ t ∈ T,w t
    let mass := fun e : List Bool => ∑ t ∈ T,if e <+: t then w t else 0
    let cost := fun x => ∑ t ∈ T,w t*distance E x t
    let best := ∑ e ∈ E,min (mass e) (W-mass e)
    IsLeast (V.image cost : Set Nat) best ∧
      (∀ x ∈ V,cost x=best ↔ ∀ e ∈ E,if e <+: x then W≤2*mass e else 2*mass e≤W) ∧
      ∀ x ∈ V,cost x=best ↔ (x=[] ∨ W≤2*mass x) ∧ ∀ b,2*mass (x++[b])≤W := by
  classical
  intro E V W mass cost best
  have bound (e) : mass e≤W := by apply sum_le_sum; intro t _; split_ifs <;> omega
  have mono {e f : List Bool} (h : e <+: f) : mass f≤mass e := by
    apply sum_le_sum; intro t _; by_cases g : f <+: t
    · simp [g,h.trans g]
    · simp [g]
  have comp {e f t : List Bool} (h : e <+: t) (g : f <+: t) (le : e.length≤f.length) : e <+: f := by
    apply List.prefix_iff_eq_take.mpr
    rw [List.prefix_iff_eq_take.mp g,List.take_take,min_eq_left le]
    exact List.prefix_iff_eq_take.mp h
  let heavy := E.filter (fun e => W<2*mass e)
  have common {e f} (a : e ∈ heavy) (b : f ∈ heavy) : ∃ t ∈ T,e <+: t ∧ f <+: t := by
    by_contra! no
    have h : mass e+mass f≤W := by
      dsimp only [mass,W]; rw [←sum_add_distrib]; apply sum_le_sum; intro t tm
      by_cases ee : e <+: t <;> by_cases ff : f <+: t <;> simp_all
    have i := (mem_filter.mp a).2; have j := (mem_filter.mp b).2; omega
  let side (x e : List Bool) := if e <+: x then W-mass e else mass e
  have formula (x) : cost x=∑ e ∈ E,side x e := by
    dsimp only [cost,distance]; simp only [mul_sum]; rw [sum_comm]; apply sum_congr rfl; intro e _
    have tot : (∑ t ∈ T,if e <+: t then 0 else w t)+mass e=W := by
      dsimp only [mass,W]; rw [←sum_add_distrib]; apply sum_congr rfl
      intro t _; split_ifs <;> omega
    by_cases h : e <+: x
    · simpa [side,h] using Nat.eq_sub_of_add_eq tot
    · simp [side,h,mass]
  have le (x e) : min (mass e) (W-mass e)≤side x e := by dsimp [side]; split_ifs <;> omega
  have character (x) : cost x=best ↔ ∀ e ∈ E,if e <+: x then W≤2*mass e else 2*mass e≤W := by
    rw [formula,eq_comm,sum_eq_sum_iff_of_le (fun e _ => le x e)]; apply forall_congr'; intro e
    apply forall_congr'; intro _; have := bound e; dsimp [side]; split_ifs <;> omega
  have exists' : ∃ x ∈ V,cost x=best := by
    by_cases ne : heavy.Nonempty
    · obtain ⟨x,xm,last⟩ := exists_max_image heavy List.length ne
      refine ⟨x,mem_insert_of_mem (mem_filter.mp xm).1,(character _).2 ?_⟩; intro e em
      by_cases pre : e <+: x
      · have ge := mono pre; have gt := (mem_filter.mp xm).2; simp [pre]; omega
      · rw [ite_eq_right pre]; by_contra! gt; have eh : e ∈ heavy := mem_filter.mpr ⟨em,gt⟩
        obtain ⟨t,_,h,g⟩ := common eh xm; exact pre (comp h g (last e eh))
    · refine ⟨[],mem_insert_self ..,(character _).2 ?_⟩; intro e em
      have no : ¬W<2*mass e := fun h => ne ⟨e,mem_filter.mpr ⟨em,h⟩⟩
      have non : e≠[] := (mem_erase.mp em).1; simp [non]; omega
  have localTest (x : List Bool) (xm : x ∈ V) : cost x=best ↔
      (x=[] ∨ W≤2*mass x) ∧ ∀ b,2*mass (x++[b])≤W := by
    rw [character]; constructor
    · intro test; constructor
      · rcases mem_insert.mp xm with eq|inE; · exact Or.inl eq
        right; simpa using test x inE
      · intro b; let y := x++[b]; have notPre : ¬y <+: x := by
          intro h; have := h.length_le; simp [y] at this
        by_cases m : y ∈ E
        · simpa [notPre] using test y m
        · have z : mass y=0 := by
            apply sum_eq_zero; intro t tm
            have no : ¬y <+: t := fun hit => m (mem_erase.mpr ⟨by simp [y],
              mem_biUnion.mpr ⟨t,tm,List.mem_toFinset.mpr ((List.mem_inits ..).2 hit)⟩⟩)
            simp [no]
          change 2*mass y≤W; omega
    · rintro ⟨up,children⟩ e em; split_ifs with h
      · rcases up with rfl|ge
        · have ne : e≠[] := (mem_erase.mp em).1; simp [ne] at h
        · have := mono h; omega
      · by_cases down : x <+: e
        · obtain ⟨tail,rfl⟩ := down; cases tail with
          | nil => simp at h
          | cons b v => have sub : x++[b] <+: x++b::v := ⟨v,by simp⟩
                        have := mono sub; have := children b; omega
        · have dis (t) (a : e <+: t) (b : x <+: t) : False := by
            rcases le_total e.length x.length with le|le
            · exact h (comp a b le)
            · exact down (comp b a le)
          have sum : mass e+mass x≤W := by
            dsimp only [mass,W]; rw [←sum_add_distrib]; apply sum_le_sum; intro t _
            by_cases l : e <+: t <;> by_cases r : x <+: t <;> simp_all
          rcases up with rfl|ge; · simp at down
          omega
  obtain ⟨x,xm,h⟩ := exists'
  refine ⟨⟨mem_image.mpr ⟨x,xm,h⟩,?_⟩,fun y _ => character y,localTest⟩
  rintro k hk; obtain ⟨v,_,rfl⟩ := mem_image.mp hk; rw [formula]
  exact sum_le_sum (fun e _ => le v e)

end TerminalMedian
