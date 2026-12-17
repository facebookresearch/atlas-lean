/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.PrescribedCycleDerivative
import Mathlib.Tactic.NormNum

/-!
# A distinguished pair and triple

Require label zero to lie in a two-cycle and label one to lie in a separate three-cycle.
After the two derivatives, three ordinary partners are required. At excedance weight two,
the correction factor is $6u^3$: the second Eulerian polynomial evaluates to three, and
the two partners of the triple contribute a factorial divisor of two.
-/

namespace MathlibExtTest.PrescribedCycleDerivative

open Equiv Finset MetaMathlibExt PowerSeries

private def lengths (i : ℕ) : ℕ := if i = 0 then 2 else 3

private abbrev prescribed (n : ℕ) (σ : Perm (Fin n)) := FirstPointsInDistinctCycles 2 n σ ∧
  ∀ i : Fin n, i.val < 2 → (univ.filter (σ.SameCycle i)).card = lengths i.val

example : (derivative (R := ℚ))^[2] (permExcedanceCycleEGF prescribed (2 : ℚ) 1) =
    C 6 * X ^ 3 * permExcedanceCycleEGF (fun _ _ => True) 2 1 := by
  have he := prescribedCyclePermEGF_iterate_derivative (2 : ℚ) 2 lengths
    (fun i _ => by unfold lengths; split <;> decide)
  have e1 : (∑ σ : Perm (Fin 1), (2 : ℚ) ^ excedanceCount 1 σ) = 1 := by
    exact_mod_cast (show (∑ σ : Perm (Fin 1), (2 : ℕ) ^ excedanceCount 1 σ) = 1 by decide)
  have e2 : (∑ σ : Perm (Fin 2), (2 : ℚ) ^ excedanceCount 2 σ) = 3 := by
    exact_mod_cast (show (∑ σ : Perm (Fin 2), (2 : ℕ) ^ excedanceCount 2 σ) = 3 by decide)
  rw [he, prod_range_succ, prod_range_succ, prod_range_zero, one_mul]
  change C ((2 : ℚ) ^ 2) * ((C (((1 : ℕ).factorial : ℚ)⁻¹ • _) * X ^ 1) *
    (C (((2 : ℕ).factorial : ℚ)⁻¹ • _) * X ^ 2)) * _ = _
  change (∑ σ : Perm (Fin (lengths 0 - 1)), (2 : ℚ) ^ excedanceCount _ σ) = 1 at e1
  change (∑ σ : Perm (Fin (lengths 1 - 1)), (2 : ℚ) ^ excedanceCount _ σ) = 3 at e2
  rw [e1, e2]; congr 1
  norm_num [Nat.factorial, smul_eq_mul]
  have ec : (C (4 : ℚ) * C (3 / 2) : PowerSeries ℚ) = C 6 := by
    rw [← map_mul]; norm_num
  rw [← ec]; ring

-- Count by excedances directly at the first nonempty size; there are three choices
-- of partner for zero, and both orientations of the remaining three-cycle occur.
example : (univ.filter fun σ : Perm (Fin 5) => prescribed 5 σ ∧ excedanceCount 5 σ = 2).card = 3 ∧
    (univ.filter fun σ : Perm (Fin 5) => prescribed 5 σ ∧ excedanceCount 5 σ = 3).card = 3 ∧
    (univ.filter (prescribed 5)).card = 6 := by decide

end MathlibExtTest.PrescribedCycleDerivative
