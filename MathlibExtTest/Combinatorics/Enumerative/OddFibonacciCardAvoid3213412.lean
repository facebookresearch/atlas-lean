/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.OddFibonacciCardAvoid3213412
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Fib.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Combinatorics.Enumerative.DyckWord
import MathlibExt.Combinatorics.Enumerative.Avoid3214123
import MathlibExt.Combinatorics.NoncrossingPartition.Basic
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Algebra.Polynomial.Basic

open MathlibExt.Combinatorics.Enumerative.OddFibonacciWanted

namespace MathlibExtTest.Combinatorics.Enumerative.OddFibonacciCardAvoid3213412

private def avoiders (n : ℕ) : Finset (Equiv.Perm (Fin n)) :=
  Finset.univ.filter fun σ => ¬ HasPattern σ pat321 ∧ ¬ HasPattern σ pat3412

-- Enumerate permutations directly, without the insertion recurrence.
example : ((avoiders 1).card) = 1 ∧ (avoiders 2).card = 2 ∧ (avoiders 3).card = 5 := by
  decide

-- The double transposition `2301` on `Fin 4`.
private def dt : Equiv.Perm (Fin 4) :=
  (Equiv.swap (0 : Fin 4) 2).trans (Equiv.swap (1 : Fin 4) 3)

-- A double transposition exhibits the pattern 3412 at the first four positions.
example : HasPattern dt pat3412 := by
  rw [hasPattern_iff_exists_orderEmbedding]
  refine ⟨OrderEmbedding.ofStrictMono ![0, 1, 2, 3]
    (Fin.strictMono_iff_lt_succ.2 (by decide)), ?_⟩
  intro i j
  fin_cases i <;> fin_cases j <;> decide

-- `avoiders 4` excludes the double transposition since it contains `3412`.
example : dt ∉ avoiders 4 := by
  simp only [avoiders, Finset.mem_filter, Finset.mem_univ, true_and]
  decide

-- The `321`-avoider filter alone keeps the double transposition.
example : dt ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin 4) => ¬ HasPattern σ pat321) := by
  decide

-- The identity avoids 3412: positions increase while the values would have to fall.
example : ¬ HasPattern (1 : Equiv.Perm (Fin 4)) pat3412 := by
  rintro ⟨e, he, hv⟩
  have hpos : e 0 < e 3 := lt_trans (he 0 1 (by decide))
    (lt_trans (he 1 2 (by decide)) (he 2 3 (by decide)))
  have hval : e 3 < e 0 := by
    have h := (hv 3 0).2 (by decide : pat3412 3 < pat3412 0)
    simpa using h
  exact absurd hval (not_lt_of_gt hpos)

-- A client of the theorem can use the original statement without a conversion lemma.
example : Nat.card {σ : Equiv.Perm (Fin 3) // ¬ HasPattern σ pat321 ∧ ¬ HasPattern σ pat3412} =
    5 := by
  have h := card_avoid_321_3412 3 (by decide)
  rwa [show 2 * 3 - 1 = 5 by decide, show Nat.fib 5 = 5 by decide] at h

example : Nat.card {σ : Equiv.Perm (Fin 4) // ¬ HasPattern σ pat321 ∧ ¬ HasPattern σ pat3412} =
    13 := by
  have h := card_avoid_321_3412 4 (by decide)
  rwa [show 2 * 4 - 1 = 7 by decide, show Nat.fib 7 = 13 by decide] at h

example : Nat.card {σ : Equiv.Perm (Fin 5) // ¬ HasPattern σ pat321 ∧ ¬ HasPattern σ pat3412} =
    34 := by
  have h := card_avoid_321_3412 5 (by decide)
  rwa [show 2 * 5 - 1 = 9 by decide, show Nat.fib 9 = 34 by decide] at h

end MathlibExtTest.Combinatorics.Enumerative.OddFibonacciCardAvoid3213412
