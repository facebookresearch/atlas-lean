/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Graph.TreeInducedMatching
meta import CSLibExt.Algorithms.Lean.Graph.TreeInducedMatching
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Algebra.Group.Fin.Basic

/-! An ordinary maximum matching need not be induced, and the heaviest single edge can lose. -/

namespace Cslib.Algorithms.Lean.TreeInducedMatching.Tests

open Finset SimpleGraph

private def E : Finset (Sym2 (Fin 6)) := {s(0, 1),s(1, 2),s(2, 3),s(3, 4),s(4, 5)}
private def G := fromEdgeSet (E : Set (Sym2 (Fin 6)))
private instance : DecidableRel G.Adj := fun _ _ => decidable_of_iff' _ (fromEdgeSet_adj _)
private def w (e : Sym2 (Fin 6)) : ℤ :=
  if e = s(2, 3) then 11 else if e = s(0, 1) ∨ e = s(4, 5) then 6 else -2
private def ends : Finset (Sym2 (Fin 6)) := {s(0, 1),s(4, 5)}

example : ¬ Induced E ({s(0, 1),s(2, 3)} : Finset (Sym2 (Fin 6))) := by
  intro h; have eq := h.2 s(0, 1) (by decide) s(2, 3) (by decide) 1 (by decide) 2 (by decide)
    (Or.inr (by decide))
  exact (by decide : s((0 : Fin 6), 1) ≠ s(2, 3)) eq

-- Check the original-edge optimum without invoking the solver or its recurrence.
example : IsGreatest {k | ∃ M, Induced E M ∧ ∑ e ∈ M, w e = k} 12 := by
  have yes : Induced E ends := by unfold Induced; decide
  refine ⟨⟨ends,yes,by decide⟩,?_⟩
  rintro _ ⟨M,h,rfl⟩
  by_cases mid : s(2, 3) ∈ M
  · have left : s(0, 1) ∉ M := fun hit => (by decide : s((0 : Fin 6), 1) ≠ s(2, 3))
        (h.2 _ hit _ mid 1 (by decide) 2 (by decide) (.inr (by decide)))
    have right : s(4, 5) ∉ M := fun hit => (by decide : s((2 : Fin 6), 3) ≠ s(4, 5))
        (h.2 _ mid _ hit 3 (by decide) 4 (by decide) (.inr (by decide)))
    calc ∑ e ∈ M, w e ≤ ∑ e ∈ M, (if e = s(2, 3) then (11 : ℤ) else 0) := by
           apply sum_le_sum; intro e he; by_cases c : e = s(2, 3)
           · simp [w,c]
           · have a : e ≠ s(0, 1) := fun eq => left (eq ▸ he)
             have b : e ≠ s(4, 5) := fun eq => right (eq ▸ he)
             simp [w,c,a,b]
         _ ≤ 12 := by simp [mid]
  · calc ∑ e ∈ M, w e ≤ ∑ e ∈ M, ((if e = s(0, 1) then (6 : ℤ) else 0) +
              (if e = s(4, 5) then 6 else 0)) := by
           apply sum_le_sum; intro e he; have c : e ≠ s(2, 3) := fun eq => mid (eq ▸ he)
           by_cases a : e = s(0, 1) <;> by_cases b : e = s(4, 5) <;> simp [w,c,a,b]
         _ ≤ 12 := by rw [sum_add_distrib]; simp only [sum_ite_eq']; split <;> split <;> decide

private def check : IO Unit := do
  unless (List.finRange 6).all (fun r => solve G w r == some (12,ends)) do
    throw (IO.userError "two separated end edges beat the center edge")
  unless solve G (fun _ => (-1 : ℤ)) 3 == some (0,∅) do throw (IO.userError "negative weights")
  let cycle := SimpleGraph.fromRel (fun a b : Fin 3 => a ≠ b)
  unless (solve cycle (fun _ => (1 : ℕ)) 0).isNone &&
      (solve (⊥ : SimpleGraph (Fin 3)) (fun _ => (1 : ℕ)) 0).isNone do
    throw (IO.userError "a cycle and a disconnected graph are not trees")
  unless solve (⊥ : SimpleGraph (Fin 1)) (fun _ => (1 : ℕ)) 0 == some (0,∅) do
    throw (IO.userError "single vertex permits only the empty matching")

  -- Fin 3 has a linear order, but addition need not preserve it. The singleton
  -- first edge costs 2. The table also has the fourth edge available at cost 1;
  -- adding it wraps the pair's cost to 0 and discards the better singleton.
  let modCost := fun e : Sym2 (Fin 6) =>
    if e = s(0, 1) then (2 : Fin 3) else if e = s(3, 4) then 1 else 0
  unless (solve G modCost 0).map Prod.fst == some 1 && modCost s(0, 1) == 2 do
    throw (IO.userError "the optimality theorem needs an order preserved by addition")

#eval check

end Cslib.Algorithms.Lean.TreeInducedMatching.Tests
