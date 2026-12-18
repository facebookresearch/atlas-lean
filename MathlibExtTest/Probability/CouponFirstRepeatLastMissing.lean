/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.CouponFirstRepeatLastMissing
import Mathlib.Tactic.NormNum

/-! # Birthday and missing-type histograms on complete finite word spaces -/

open MathlibExt.Probability.CouponFirstRepeatLastMissing

namespace MathlibExtTest.Probability.CouponFirstRepeatLastMissing

-- Bit w represents the unique length-t word whose base-n digits spell w. Position i
-- equals label a on a repeated block of width n^i, shifted by a such blocks.
private def full (n t : ℕ) := (1 <<< n ^ t) - 1

private def letter (n t i a : ℕ) :=
  let width := n ^ i
  ((full n t / ((1 <<< (n * width)) - 1)) * ((1 <<< width) - 1)) <<< (a * width)

private def addBit (v : ℕ) : List ℕ → List ℕ
  | [] => [v]
  | w :: ws => (v ^^^ w) :: addBit (v &&& w) ws

private def pop (x : ℕ) := (List.range 17).foldl (fun s j ↦
  let h := 2 ^ j
  let low := ((1 <<< 131072) - 1) / ((1 <<< h) + 1)
  (s &&& low) + ((s >>> h) &&& low)) x

private def hist (n k t : ℕ) := Id.run do
  let all := full n t
  let mut repeated := 0
  let mut count := []
  for a in List.range n do
    let mut seen := 0
    for i in List.range t do
      let has := letter n t i a
      if i < k then repeated := repeated ||| (seen &&& has)
      seen := seen ||| has
    count := addBit (all ^^^ seen) count
  let values := (List.range (n + 1)).map (fun j ↦ count.zipIdx.foldl (fun s (v, i) ↦
    s &&& (if j.testBit i then v else all ^^^ v)) all)
  return (values.map pop, values.map (fun s ↦ pop (s &&& (all ^^^ repeated))))

example : hist 3 2 5 = ([150, 90, 3, 0], [114, 48, 0, 0]) := by decide +kernel

example : hist 4 2 6 = ([1560, 2160, 372, 4, 0], [1320, 1560, 192, 0, 0]) := by decide +kernel

example : hist 5 3 7 = ([16800, 42000, 18060, 1260, 5, 0], [11640, 21000, 4860, 0, 0, 0]) := by
  decide +kernel

-- The public atom theorem independently recovers the five-type cover probability with
-- and without conditioning on the three-draw prefix.
example : joint 5 3 7 0 / survival 5 3 = 194 / 625 := by
  rw [joint_atom (by decide : 3 ≤ 7)]
  norm_num [Finset.sum_range_succ, Nat.choose, Nat.descFactorial_succ, survival]

example : joint 5 3 7 0 - survival 5 3 * joint 5 0 7 0 = 3576 / 78125 := by
  rw [joint_atom (by decide : 3 ≤ 7), joint_atom (by decide : 0 ≤ 7)]
  norm_num [Finset.sum_range_succ, Nat.choose, Nat.descFactorial_succ, survival]

example : joint 3 4 4 0 = 0 := by
  rw [joint_atom (by decide : 4 ≤ 4)]
  norm_num [survival, Nat.descFactorial_succ]

end MathlibExtTest.Probability.CouponFirstRepeatLastMissing
