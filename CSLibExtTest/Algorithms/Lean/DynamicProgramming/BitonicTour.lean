/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.DynamicProgramming.BitonicTour
meta import CSLibExt.Algorithms.Lean.DynamicProgramming.BitonicTour
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Data.Nat.Dist
meta import Mathlib.Data.Nat.Dist

/-! Endpoint recurrence, realized tour cost, and separation from unrestricted TSP. -/

namespace Cslib.Algorithms.Lean.BitonicTour.Tests

open MetricTSP

-- A symmetric five-city instance. Edges of 0–2–1–4–3–0 cost 1; other off-diagonal edges cost 2.
private def cheap : List (ℕ × ℕ) := [(0,2),(1,2),(1,4),(3,4),(0,3)]
private def d (x y : ℕ) : ℕ :=
  if x = y then 0 else if (min x y,max x y) ∈ cheap then 1 else 2

private theorem dsym (x y : ℕ) : d x y = d y x := by
  simp only [d,min_comm y x,max_comm y x,@eq_comm _ y x]

private theorem seven : (solve d 3).1 = 7 := by
  simp only [solve,row,List.minOn?_cons_eq_some_minOn,List.minOn_cons_cons,List.minOn_singleton,
    List.map_cons,List.map_nil,Option.getD_some,minOn_eq_ite]
  decide

-- The optimum is against every bitonic competitor, not merely the returned tour's value.
example : IsLeast {v | ∃ t, IsBitonic 4 t ∧ tourCost d t = v} 7 := by
  obtain ⟨_,_,_,best⟩ := solve_spec d dsym 3
  exact seven ▸ best

-- A strictly cheaper Hamiltonian cycle exists but it is not bitonic for this input order.
private def cheaper : List ℕ := [0,2,1,4,3]
example : cheaper.Perm (List.range 5) ∧ tourCost d cheaper = 5 ∧ ¬ IsBitonic 4 cheaper := by
  refine ⟨by decide,by decide,?_⟩
  intro h; have lb := (solve_spec d dsym 3).2.2.2.2 ⟨_,h,rfl⟩
  rw [seven] at lb; exact (by decide : ¬ 7 ≤ tourCost d cheaper) lb

-- Symmetry is necessary when the second outward arm is traversed in reverse.
private def directed (i j : ℕ) : ℕ :=
  if i = 1 ∧ j = 0 then 10 else if i = 1 ∧ j = 2 then 1 else 0

private def require (ok : Bool) (msg : String) : IO Unit :=
  unless ok do throw (IO.userError msg)

private def check : IO Unit := do
  let cells := row d 3
  require (cells.map (fun c => c.side.headD 0) == [3,2,1,0]) "one state per second endpoint"
  require (cells.map Cell.cost == [6,5,6,6]) "interior carry and boundary minimum"
  let ans := solve d 3
  require (ans.1 == 7 && ans.2 == [0,1,2,4,3] && tourCost d ans.2 == ans.1)
    "reconstructed minimizing chains, not an open path"
  require (solveOn d ([] : List ℕ) == (0,[])) "empty input"
  require (solveOn (fun _ _ : ℕ => (4 : ℕ)) [9] == (4,[9])) "singleton closure charges diagonal"
  require (solveOn (fun _ _ : ℕ => (-3 : ℤ)) [9,1] == (-6,[9,1])) "two-city round trip"
  let line := solveOn Nat.dist [2,5,7,10]
  require (line.1 == 16 && tourCost Nat.dist line.2 == 16) "collinear points, tied optima"
  let repeated := solveOn Nat.dist [3,3,11,11]
  require (repeated.1 == 16 && repeated.2.count 3 == 2 && repeated.2.count 11 == 2)
    "input positions remain distinct when city labels agree"
  require ((List.range 5).permutations.all (fun w => 5 ≤ tourCost d w))
    "the exhibited cost 5 attains the unrestricted optimum"
  let asym := solveOn directed [0,1,2]
  require (asym == (0,[0,2,1]) && tourCost directed asym.2 == 10 &&
    tourCost directed [0,1,2] == 1) "directed costs need not match the reported value"

#eval check

end Cslib.Algorithms.Lean.BitonicTour.Tests
