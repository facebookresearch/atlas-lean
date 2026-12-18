/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.Enumerative.CatalanSubleadingCapacity
import Mathlib.Data.Fin.VecNotation

/-! # Catalan words one cell short of the maximum -/

open MetaMathlibExt

-- At length four even the strictly increasing word is one below the maximum. It has
-- no valley: the ridge classification for lengths at least seven does not apply.
example : (fun i : Fin 4 => i.val + 1) ∈ catalanWords 4 ∧
    wordCapacity (fun i : Fin 4 => i.val + 1) = 0 ∧
    (capacityDist (catalanWords 4)).coeff 0 = 13 := by
  refine ⟨(mem_catalanWords_iff _).mpr (by decide), by decide +kernel, ?_⟩
  have h := catalanWords_capacity_subleading_coeff 4 (by decide)
  have deg : (capacityDist (catalanWords 4)).natDegree = 1 :=
    (catalanWords_capacity_natDegree 1).2.1.trans (by decide)
  rw [deg] at h; exact h

-- At length eight the maximum is seven. Raising one floor entry on the best ridge,
-- or leaving the neighboring ridge unchanged, gives capacity six in both cases.
example :
    let bumped : Fin 8 → ℕ := ![1, 2, 3, 1, 2, 1, 2, 3]
    let other : Fin 8 → ℕ := ![1, 2, 3, 4, 1, 2, 3, 4]
    bumped ≠ other ∧ bumped ∈ catalanWords 8 ∧ other ∈ catalanWords 8 ∧
      wordCapacity bumped = 6 ∧ wordCapacity other = 6 ∧
      (capacityDist (catalanWords 8)).coeff 6 = 4 := by
  intro bumped other
  refine ⟨?_, (mem_catalanWords_iff bumped).mpr ?_, (mem_catalanWords_iff other).mpr ?_,
    ?_, ?_, ?_⟩
  · intro eqn; have h := congrFun eqn 3; exact (by decide : (1 : ℕ) ≠ 4) h
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  have h := catalanWords_capacity_subleading_coeff 8 (by decide)
  have deg : (capacityDist (catalanWords 8)).natDegree = 7 :=
    (catalanWords_capacity_natDegree 2).2.2.trans (by decide)
  simp only [deg, Nat.reduceSub] at h
  rw [h]; norm_num

-- The exceptional n=6 and the generic n=9 are both multiples of three, but obey
-- different formulas. Their subleading exponents are two and eight respectively.
example : (capacityDist (catalanWords 6)).coeff 2 = 8 ∧
    (capacityDist (catalanWords 9)).coeff 8 = 6 := by
  have a := catalanWords_capacity_subleading_coeff 6 (by decide)
  have b := catalanWords_capacity_subleading_coeff 9 (by decide)
  have d₆ : (capacityDist (catalanWords 6)).natDegree = 3 :=
    (catalanWords_capacity_natDegree 2).1.trans (by decide)
  have d₉ : (capacityDist (catalanWords 9)).natDegree = 9 :=
    (catalanWords_capacity_natDegree 3).1.trans (by decide)
  simp only [d₆, Nat.reduceSub] at a
  simp only [d₉, Nat.reduceSub] at b
  rw [a, b]; norm_num
