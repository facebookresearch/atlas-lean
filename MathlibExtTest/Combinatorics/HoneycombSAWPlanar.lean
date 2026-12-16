/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.HoneycombSAW.Planar
meta import MathlibExt.Combinatorics.HoneycombSAW.Planar

/-!
# Finite checks of the planar winding statements

Enumerate the self-avoiding walks from the origin in small parallelograms and check the four
exit windings, and enumerate the loops closed by walks in the upper half-plane and check
`loop_winding`. Each check reports `(cases checked, failures)`. A control with a shifted expected
value shows that the exit check can fail.
-/

namespace MetaMathlibExt
namespace HoneycombSAWPlanarTest

open MathlibExt.Combinatorics
open HoneycombConnectiveConstantWanted.Combinatorics.HoneycombConnectiveConstant
open Combinatorics.HoneycombSAW

private def dirs : List (Fin 3) := [0, 1, 2]

/-- One-step extensions of a walk stored last vertex first. -/
private def extend (ok : HoneycombVertex → Bool) :
    List HoneycombVertex → List (List HoneycombVertex)
  | [] => []
  | r@(u :: _) => dirs.filterMap fun d ↦
      let w := step u d
      if ok w && !r.contains w then some (w :: r) else none

/-- The walks with at most `n` more layers, starting from `layer`, stored last vertex first. -/
private def walks (ok : HoneycombVertex → Bool) :
    ℕ → List (List HoneycombVertex) → List (List HoneycombVertex)
  | 0, _ => []
  | n + 1, layer => layer ++ walks ok n (layer.flatMap (extend ok))

/-- The self-avoiding walks from the origin through `ok` vertices with at most `cap` vertices. -/
private def sawsFrom (ok : HoneycombVertex → Bool) (cap : ℕ) : List (List HoneycombVertex) :=
  (walks ok cap [[origin]]).map List.reverse

private def inPara (T L : ℕ) (v : HoneycombVertex) : Bool :=
  decide (0 ≤ v.y) && decide (v.y < T) && decide (-(L : ℤ) ≤ v.x) && decide (v.x ≤ L)

private def tally (ws : List (List HoneycombVertex))
    (P : List HoneycombVertex → Option Bool) : ℕ × ℕ :=
  ws.foldl (fun (c, f) l ↦ match P l with
    | none => (c, f)
    | some b => (c + 1, if b then f else f + 1)) (0, 0)

/-- `(checked, failures)` for the top, bottom, left and right exit windings, with `δ` added to
every expected value (`δ = 0` checks the statements). -/
private def exitCounts (T L cap : ℕ) (δ : ℤ := 0) : List (ℕ × ℕ) :=
  let ws := sawsFrom (inPara T L) cap
  [tally ws fun l ↦ match l.getLast? with
      | some ⟨i, y, true⟩ =>
        if y = (T : ℤ) - 1 then some (winding (below :: (l ++ [⟨i, T, false⟩])) == 0 + δ)
        else none
      | _ => none,
    tally ws fun l ↦ match l.getLast? with
      | some ⟨i, y, false⟩ =>
        if y = 0 ∧ i ≠ 0 then
          some (winding (below :: (l ++ [⟨i, -1, true⟩])) == (if i < 0 then 3 else -3) + δ)
        else none
      | _ => none,
    tally ws fun l ↦ match l.getLast? with
      | some ⟨x, j, false⟩ =>
        if x = -(L : ℤ) then
          some (winding (below :: (l ++ [⟨-(L : ℤ) - 1, j, true⟩])) == 1 + δ)
        else none
      | _ => none,
    tally ws fun l ↦ match l.getLast? with
      | some ⟨x, j, true⟩ =>
        if x = (L : ℤ) then
          some (winding (below :: (l ++ [⟨(L : ℤ) + 1, j, false⟩])) == -2 + δ)
        else none
      | _ => none]

private def adjB (u v : HoneycombVertex) : Bool := dirs.any fun d ↦ step u d == v

/-- `(checked, failures)` for `loop_winding` over every loop closed at an earlier vertex by a
walk from the origin in the upper half-plane with at most `cap` vertices. -/
private def loopCounts (cap : ℕ) : ℕ × ℕ :=
  (sawsFrom (fun v ↦ decide (0 ≤ v.y)) cap).foldl (fun acc l ↦
    (List.range l.length).foldl (fun (c, f) k ↦
      match l.drop k with
      | v :: w₁ :: rest =>
        match rest.getLast? with
        | some z =>
          if adjB z v then
            let ok := cycleWinding (v :: w₁ :: rest) ==
              -6 * turn ((l.take k).getLastD below) v w₁
            (c + 1, if ok then f else f + 1)
          else (c, f)
        | none => (c, f)
      | _ => (c, f)) acc) (0, 0)

-- Full enumeration: every parallelogram here has at most 30 vertices.
/-- info: [(1, 0), (0, 0), (1, 0), (1, 0)] -/
#guard_msgs in #eval exitCounts 1 0 31
/-- info: [(3, 0), (2, 0), (1, 0), (1, 0)] -/
#guard_msgs in #eval exitCounts 1 1 31
/-- info: [(5, 0), (4, 0), (1, 0), (1, 0)] -/
#guard_msgs in #eval exitCounts 1 2 31
/-- info: [(1, 0), (0, 0), (2, 0), (2, 0)] -/
#guard_msgs in #eval exitCounts 2 0 31
/-- info: [(11, 0), (7, 0), (6, 0), (8, 0)] -/
#guard_msgs in #eval exitCounts 2 1 31
/-- info: [(46, 0), (37, 0), (16, 0), (24, 0)] -/
#guard_msgs in #eval exitCounts 2 2 31
/-- info: [(1, 0), (0, 0), (3, 0), (3, 0)] -/
#guard_msgs in #eval exitCounts 3 0 31
/-- info: [(40, 0), (20, 0), (28, 0), (40, 0)] -/
#guard_msgs in #eval exitCounts 3 1 31
/-- info: [(592, 0), (434, 0), (278, 0), (431, 0)] -/
#guard_msgs in #eval exitCounts 3 2 31

-- Walks with at most 20 vertices in the 4 by 7 parallelogram.
/-- info: [(3942, 0), (1785, 0), (916, 0), (2682, 0)] -/
#guard_msgs in #eval exitCounts 4 3 20

-- Control: shifting every expected winding by one makes every case fail.
/-- info: [(592, 592), (434, 434), (278, 278), (431, 431)] -/
#guard_msgs in #eval exitCounts 3 2 31 1

-- Loops closed by upper half-plane walks with at most 16 vertices.
/-- info: (2486, 0) -/
#guard_msgs in #eval loopCounts 16

end HoneycombSAWPlanarTest
end MetaMathlibExt
