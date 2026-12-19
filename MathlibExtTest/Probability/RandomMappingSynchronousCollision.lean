/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.RandomMappingSynchronousCollision
import Mathlib.Tactic.NormNum

/-! # Five-label synchronous collisions -/

open MathlibExt.Probability.RandomMappingSynchronousCollision Function

namespace MathlibExtTest.Probability.RandomMappingSynchronousCollision

-- Each of the 5^5 distinct function tables is visited once. Follow the traces directly;
-- the census never calls the counting formula. Pack counts in base 4096 to avoid carries.
private def sample (f : ℕ → ℕ) : ℕ := Id.run do
  let xs := (List.range 6).map (fun t ↦ f^[t] 0)
  let ys := (List.range 6).map (fun t ↦ f^[t] 1)
  let touch := xs.any (fun i ↦ ys.contains i)
  let some t := (List.range 6).find? (fun i ↦ xs[i]! == ys[i]!) | return touch.toNat
  let k := (xs ++ ys).eraseDups.length
  let z := xs[5]!
  let r := (List.range 5).find? (fun i ↦ f^[i + 1] z == z)
  let len := r.getD 5 + 1
  return touch.toNat + 4096 + 4096 ^ (1 + t) + 4096 ^ (6 + 5 * (k - 2) + (len - 1))

private def census := (List.range 3125).foldl (fun a w ↦
  a + sample (fun i ↦ w / 5 ^ i % 5)) 0

private def pack (counts : List ℕ) := counts.foldr (fun n acc ↦ n + 4096 * acc) 0

set_option maxRecDepth 16000 in
set_option maxHeartbeats 12000000 in
example : census = pack [2280, 1351, 625, 450, 228, 48,
    250, 0, 0, 0, 0, 375, 150, 0, 0, 0, 270, 90, 60, 0, 0, 84, 42, 18, 12, 0] := by
  decide +kernel

-- Intersecting orbits need not collide: the seeds have different phases on a 5-cycle.
example : ¬collide (fun i : Fin 5 ↦ i + 1) 0 1 := by
  rw [collide_iff]
  decide +kernel

example : collide (fun _ : Fin 5 ↦ 3) 0 1 := ⟨1, rfl⟩

-- An interior cell and a full-span cell exercise the public formula independently of the census.
example : probability (fun f : Fin 5 → Fin 5 ↦ span f 0 1 = 4 ∧ collide f 0 1 ∧ period f 0 = 2) =
    90 / 3125 := by
  rw [joint_atom (by decide : (0 : Fin 5) ≠ 1) (by decide) (by decide) (by decide) (by decide)]
  rw [show phaseCount 4 2 = 3 by decide +kernel]
  norm_num [Nat.descFactorial_succ]

example : probability (fun f : Fin 5 → Fin 5 ↦ span f 0 1 = 5 ∧ collide f 0 1 ∧ period f 0 = 4) =
    12 / 3125 := by
  rw [joint_atom (by decide : (0 : Fin 5) ≠ 1) (by decide) (by decide) (by decide) (by decide)]
  rw [show phaseCount 5 4 = 2 by decide +kernel]
  norm_num [Nat.descFactorial_succ]

-- The phase count is defined for all naturals; a zero period is not a realizable cell.
example : phaseCount 3 0 = 1 := by decide +kernel

-- For a nonpositive cutoff the CDF uses an empty set, not an oriented integral.
example : (∫ z in Set.Ioc (0 : ℝ) (-1), Real.sqrt (2 / Real.pi) * z ^ 2 *
    Real.exp (-z ^ 2 / 2)) = 0 := by
  rw [Set.Ioc_eq_empty_of_le (by norm_num : (-1 : ℝ) ≤ 0)]
  simp

end MathlibExtTest.Probability.RandomMappingSynchronousCollision
