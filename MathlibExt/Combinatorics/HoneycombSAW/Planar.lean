/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.HoneycombSAW.Turning

/-!
# Winding of loops and of walks in a parallelogram

Planar input for the parafermionic observable: the winding of a simple loop closed at a vertex
that a self-avoiding walk from the boundary reaches, and the winding of self-avoiding walks
from the bottom of a parallelogram to each of its sides.

The parallelogram `InPara T L` is `0 ≤ y < T`, `-L ≤ x ≤ L` in lattice coordinates. Walks
start at the origin, entered from `below`.
-/

@[expose] public section

namespace Combinatorics.HoneycombSAW

open MathlibExt.Combinatorics
open HoneycombConnectiveConstantWanted.Combinatorics.HoneycombConnectiveConstant
open Combinatorics.HoneycombBridge

/-- A simple loop through `v`, closed by a self-avoiding walk from the origin in the upper
half-plane that reaches `v`, winds once, with the sign opposite to the walk's turn at `v`. -/
theorem loop_winding (pre rest : List HoneycombVertex) (v w₁ : HoneycombVertex)
    (hsaw : IsSAWList (pre ++ v :: w₁ :: rest))
    (hhead : (pre ++ v :: w₁ :: rest).head? = some origin)
    (hy : ∀ u ∈ pre ++ v :: w₁ :: rest, 0 ≤ u.y)
    (hlen : 1 ≤ rest.length)
    (hclose : Adjacent ((w₁ :: rest).getLast (List.cons_ne_nil _ _)) v) :
    cycleWinding (v :: w₁ :: rest) =
      -6 * turn ((below :: pre).getLast (List.cons_ne_nil _ _)) v w₁ := by
  sorry

/-- The parallelogram `0 ≤ y < T`, `-L ≤ x ≤ L`. -/
def InPara (T L : ℕ) (v : HoneycombVertex) : Prop :=
  0 ≤ v.y ∧ v.y < T ∧ -(L : ℤ) ≤ v.x ∧ v.x ≤ L

/-- Self-avoiding walks from the origin inside the parallelogram. -/
def ParaWalk (T L : ℕ) (l : List HoneycombVertex) : Prop :=
  IsSAWList l ∧ l.head? = some origin ∧ ∀ v ∈ l, InPara T L v

theorem winding_exit_top {T L : ℕ} {l : List HoneycombVertex} (hl : ParaWalk T L l) {i : ℤ}
    (hz : l.getLast? = some ⟨i, (T : ℤ) - 1, true⟩) :
    winding (below :: (l ++ [⟨i, T, false⟩])) = 0 := by
  sorry

theorem winding_exit_bottom {T L : ℕ} {l : List HoneycombVertex} (hl : ParaWalk T L l)
    {i : ℤ} (hi : i ≠ 0) (hz : l.getLast? = some ⟨i, 0, false⟩) :
    winding (below :: (l ++ [⟨i, -1, true⟩])) = if i < 0 then 3 else -3 := by
  sorry

theorem winding_exit_left {T L : ℕ} {l : List HoneycombVertex} (hl : ParaWalk T L l) {j : ℤ}
    (hz : l.getLast? = some ⟨-(L : ℤ), j, false⟩) :
    winding (below :: (l ++ [⟨-(L : ℤ) - 1, j, true⟩])) = 1 := by
  sorry

theorem winding_exit_right {T L : ℕ} {l : List HoneycombVertex} (hl : ParaWalk T L l) {j : ℤ}
    (hz : l.getLast? = some ⟨(L : ℤ), j, true⟩) :
    winding (below :: (l ++ [⟨(L : ℤ) + 1, j, false⟩])) = -2 := by
  sorry

end Combinatorics.HoneycombSAW
