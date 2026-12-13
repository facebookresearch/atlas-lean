/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.SimpleGraph.HennebergLaman

open SimpleGraph.Henneberg Finset
namespace HennebergLamanTest

-- K₃,₃ has no possible last type I move. Build it on the given labels: the
-- final move splits edge 3--4, turning that edge into the two links through 0.
private abbrev V := Fin 6
private def bip : Frame V := (univ,
  {s(0, 3), s(0, 4), s(0, 5), s(1, 3), s(1, 4), s(1, 5), s(2, 3), s(2, 4), s(2, 5)})
private def script : List (Move V) :=
  [(1, {3, 4}, none), (2, {3, 4}, none), (5, {1, 2}, none), (0, {3, 4, 5}, some s(3, 4))]
example : replay (seed 3 4) script = some bip := by decide +kernel
private theorem bipLaman : Laman bip.1 bip.2 := (check_iff bip).mp (by decide +kernel)
example : ∀ v : V, ((univ.erase v).filter (fun w => s(v, w) ∈ bip.2)).card = 3 := by
  decide +kernel
example : reductions bip 0 =
    {(0, {3, 4, 5}, some s(3, 4)), (0, {3, 4, 5}, some s(3, 5)), (0, {3, 4, 5}, some s(4, 5))} := by
  decide +kernel
-- An edge of the *final* graph can instead be protected for the entire construction.
example : ∃ l : List (Move V), replay (seed 1 4) l = some bip ∧
    ∀ m ∈ l, m.2.2 ≠ some s(1, 4) := from_prescribed_edge bip bipLaman 1 4 (by decide +kernel)

-- Both 0 and 1 attach to 2 and 3, but 0--1 is absent. The four induce a tight
-- diamond. Deleting vertex 5 leaves neighbors 0,1,4; restoring 0--1 overfills
-- the diamond even though it is a nonedge. Exactly the other two pairs work.
private def blocked : Frame V := (univ,
  {s(2, 3), s(0, 2), s(0, 3), s(1, 2), s(1, 3), s(2, 4), s(5, 0), s(5, 1), s(5, 4)})
private def wrong : Move V := (5, {0, 1, 4}, some s(0, 1))
example : check blocked = true ∧ s(0, 1) ∉ blocked.2 ∧
    check (previous blocked wrong) = false := by decide +kernel
example : reductions blocked 5 = {(5, {0, 1, 4}, some s(0, 4)), (5, {0, 1, 4}, some s(1, 4))} := by
  decide +kernel
example : Tight blocked.2 ({0, 1, 2, 3} : Finset V) := by unfold Tight; decide +kernel

-- Right total, wrong local count: a K₄ and three other edges on six vertices.
private def overfull : Frame V := (univ,
  {s(0, 1), s(0, 2), s(0, 3), s(1, 2), s(1, 3), s(2, 3), s(3, 4), s(4, 5), s(5, 0)})
example : overfull.2.card = 2 * overfull.1.card - 3 ∧ check overfull = false := by decide +kernel
example : ¬∃ a b, a ≠ b ∧ ∃ l : List (Move V), replay (seed a b) l = some overfull := by
  rw [← laman_iff_constructible, ← check_iff]; decide +kernel

-- Independent enumeration on the triangle: three choices for the last vertex,
-- two orders for the remaining seed. The six certificates describe one graph.
private def triangle : Frame (Fin 3) := (univ, {s(0, 1), s(1, 2), s(2, 0)})
example : (certificates triangle 0).card = 0 ∧ (certificates triangle 1).card = 6 := by
  decide +kernel
example : replay (seed (0 : Fin 4) 1) [(2, {0, 1}, none), (3, {0, 1, 2}, some s(0, 3))] = none := by
  decide +kernel

end HennebergLamanTest
