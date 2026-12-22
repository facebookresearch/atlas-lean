/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Sorting.ItemSwap.Assembly
public import Mathlib.Order.Bounds.Defs
import Mathlib.Data.List.MinMax

/-!
# Minimum-cost sorting by arbitrary named-item swaps

An arrangement is a bijection from slots to item IDs, and exchanging two items costs the
sum of their weights. Compute an actual cheapest script from any arrangement to any
other, including the empty alphabet. Intermediate permutations are unrestricted.
-/

public section
namespace Cslib.Algorithms.Lean.ItemSwap
open Equiv Equiv.Perm Equiv.Perm.ItemCost _root_.Finset
variable {n : ℕ}

/-- **Return the minimum bill and the chronological list of item exchanges.** The
relative placement `start * goal⁻¹` determines the cycles. Weights remain attached to
item identities; equal weights on distinct items do not identify those items.

Source: generalization here of Aizu Online Judge, problem ALDS1_6_D, "Minimum Cost Sort",
https://onlinejudge.u-aizu.ac.jp/problems/ALDS1_6_D, accessed 21 December 2026 (additive cost
objective only; cycle proofs and witness construction developed here). -/
def solve (w : Fin n → ℕ) (start goal : Perm (Fin n)) : ℕ × Script (Fin n) :=
  let p := start * goal⁻¹
  let s := match (List.finRange n).minOn? w with
    | none => []
    | some z => script p w z
  (bill w s,s)

/-- **Attainment, the cycle formula, and unrestricted global optimality.** The actual
script takes `start` to `goal`, costs the reported amount and is no dearer than any
other sequence with that effect. The amount equals the sum over all relative cycles
of their mass plus the better of the local and borrowed adjustments, with zero for a
fixed point. Nonnegative and tied weights, arbitrary interleavings and the empty input
are included.

Source: constructive upper bound and telescoping one-swap lower bound proved here. -/
theorem solve_spec (w : Fin n → ℕ) (start goal : Perm (Fin n)) :
    let (v,s) := solve w start goal
    replay start s = goal ∧ bill w s = v ∧
      (v : ℤ) = potential w (light w univ) (start * goal⁻¹) ∧
      ∀ t, replay start t = goal → v ≤ bill w t := by
  let p := start * goal⁻¹; let ids := List.finRange n
  by_cases empty : ids = []
  · have len := congrArg List.length empty; simp [ids] at len; subst n
    have equal : start = goal := Equiv.ext (fun i => Fin.elim0 i)
    subst goal; simp [solve,replay,bill,potential_one]
  · let z := ids.minOn w empty
    have cheap (x : Fin n) : w z ≤ w x := List.apply_minOn_le_of_mem (List.mem_finRange x)
    have eq : w z = light w univ := by
      obtain ⟨⟨a,_,hit⟩,lo⟩ := light_spec w
        (show (univ : Finset (Fin n)).Nonempty from ⟨z,mem_univ _⟩)
      exact le_antisymm (hit ▸ cheap a) (lo _ (mem_univ _))
    have out : solve w start goal = (bill w (script p w z),script p w z) := by
      unfold solve
      change (bill w _,match ids.minOn? w with | none => [] | some j => script p w j) = _
      rw [List.minOn?_eq_some_minOn empty]
    obtain ⟨net,cost⟩ := script_spec p w z cheap
    rw [out]; dsimp only; refine ⟨?_,rfl,eq ▸ cost,?_⟩
    · rw [replay_eq,net]; simp [p,mul_assoc]
    · intro t reaches
      have sortRel : replay p t = 1 := by rw [replay_eq] at reaches ⊢; simp [p,← mul_assoc,reaches]
      have lb := bill_lower w (w z) cheap p t sortRel; rw [← cost] at lb; exact_mod_cast lb

/-- **Exact affordability threshold**, for a budget on total item weight exchanged,
not a bound on the number of swaps.

Source: decision consequence of `solve_spec`. -/
theorem budget_iff (w : Fin n → ℕ) (start goal : Perm (Fin n)) (B : ℕ) :
    (solve w start goal).1 ≤ B ↔ ∃ s, replay start s = goal ∧ bill w s ≤ B := by
  obtain ⟨reaches,billEq,_,optimal⟩ := solve_spec w start goal; constructor
  · exact fun h => ⟨_,reaches,billEq.trans_le h⟩
  · rintro ⟨s,endAt,le⟩; exact (optimal s endAt).trans le

end Cslib.Algorithms.Lean.ItemSwap
