/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.SimpleGraph.CircularImbalance

open SimpleGraph SimpleGraph.CircularImbalance

-- Orient the pentagon by comparing the representatives 0,2,4,1,3. At the exact threshold
-- there are two edges in one direction and three in the other. Scaling both parameters
-- preserves feasibility; the smaller ratio 7/3 fails for this orientation and for every other.
private abbrev pent := cycleGraph 5
private def turn (i j : Fin 5) := decide
  (pent.Adj i j ∧ (2 * i.val) % 5 < (2 * j.val) % 5)

example : check pent turn 5 2 = true ∧ check pent turn 10 4 = true ∧
    check pent turn 7 3 = false := by decide +kernel

example : CircularColorable pent 5 2 ∧ ¬CircularColorable pent 7 3 := by
  constructor
  · exact (circular_iff (by decide) (by decide)).mpr
      ⟨turn, (check_spec turn (by decide : 2 * 2 ≤ 5)).mp (by decide +kernel)⟩
  · intro color; have h := (odd_cycle_iff 1 (by decide : 0 < 3) (by decide : 2 * 3 ≤ 7)).mp color
    omega

-- The actual recovered heights are negative. Reducing modulo 5 wraps them back into the
-- interval of representatives, producing a rotation of the initial coloring.
example : ([0, 1, 2, 3, 4] : List (Fin 5)).map (height pent turn 5 2) = [-4, -2, 0, -3, -1] ∧
    ([0, 1, 2, 3, 4] : List (Fin 5)).map
      (fun v => (residue 5 (by decide) (height pent turn 5 2 v)).val) = [1, 3, 0, 2, 4] := by
  decide +kernel

-- A cyclically directed pentagon has a zero backward count and is a bad certificate even
-- for a large circumference. An empty orientation on a nonempty graph is rejected as well.
example : check pent (fun i j => decide (j = i + 1)) 12 1 = false ∧
    check pent (fun _ _ => false) 5 2 = false := by decide +kernel

-- The cycle bound is vacuous on a single edge; its two-step reversal is harmless at p=2q.
-- Supplying an arc at a nonedge, on the other hand, must fail the orientation check.
example : check (⊤ : SimpleGraph (Fin 2)) (fun i j => decide (i < j)) 4 2 = true ∧
    check (⊥ : SimpleGraph (Fin 1)) (fun _ _ => true) 4 2 = false ∧
    check (⊥ : SimpleGraph (Fin 0)) (fun _ _ => false) 4 2 = true := by decide +kernel

-- The threshold is exactly 7/3 on the next odd cycle, not its ordinary chromatic number 3.
example : CircularColorable (cycleGraph 7) 7 3 ∧ ¬CircularColorable (cycleGraph 7) 9 4 := by
  constructor
  · exact (odd_cycle_iff 2 (by decide) (by decide)).mpr (by decide)
  · intro color; have h := (odd_cycle_iff 2 (by decide : 0 < 4) (by decide : 2 * 4 ≤ 9)).mp color
    omega
