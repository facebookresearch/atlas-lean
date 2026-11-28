/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Random.LocalitySensitiveHashing
import Mathlib.Tactic.NormNum

/-!
# Tests for locality-sensitive hash families

The Boolean fixtures test both inclusive thresholds, the open gap, and strict threshold
ordering. An independent enumeration of the permutations of `Fin 3` checks the MinHash
example's collision counts. A client of the sensitivity theorem checks the near bound for
a partially overlapping pair at its upper near threshold.
-/

open Cslib.Algorithms.Lean.LocalitySensitiveHashing
open Cslib.Bioinformatics.Sketching.MinHash (minHash)
open Finset MeasureTheory ProbabilityTheory

private noncomputable def boolDist (x y : Bool) : ℝ := if x = y then 0 else 1

-- The deterministic identity hash collides exactly on the diagonal.
example : IsLocalitySensitive boolDist (PMF.pure id) 0 1 1 0 := by
  rw [isLocalitySensitive_iff]
  refine ⟨zero_lt_one, ?_, ?_⟩ <;> intro x y <;> cases x <;> cases y <;>
    norm_num [boolDist, PMF.pure_map, PMF.pure_apply]

-- A pair at exactly the near threshold must satisfy the lower bound.
example : ¬ IsLocalitySensitive boolDist (PMF.pure id) 1 2 1 0 := by
  intro hs
  have h := ((isLocalitySensitive_iff _ _ _ _ _ _).mp hs).2.1 false true (by norm_num [boolDist])
  norm_num [PMF.pure_map, PMF.pure_apply] at h

-- A pair at exactly the far threshold must satisfy the upper bound.
example : ¬ IsLocalitySensitive boolDist (PMF.pure (fun _ => false)) 0 1 1 0 := by
  intro hs
  have h := ((isLocalitySensitive_iff _ _ _ _ _ _).mp hs).2.2 false true (by norm_num [boolDist])
  norm_num [PMF.pure_map, PMF.pure_apply] at h

-- The same certain collision is allowed when the pair lies strictly between the thresholds.
example : IsLocalitySensitive boolDist (PMF.pure (fun _ => false)) 0 2 1 0 := by
  rw [isLocalitySensitive_iff]
  refine ⟨by norm_num, ?_, ?_⟩ <;> intro x y <;> cases x <;> cases y <;>
    norm_num [boolDist, PMF.pure_map, PMF.pure_apply]

-- The bounds are vacuous on an empty input, but threshold ordering is not.
example : IsLocalitySensitive (fun _ _ : Empty => 0) (PMF.pure (fun _ => false)) 0 1 1 0 := by
  rw [isLocalitySensitive_iff]
  exact ⟨zero_lt_one, fun x => x.elim, fun x => x.elim⟩

example : ¬ IsLocalitySensitive (fun _ _ : Empty => 0) (PMF.pure (fun _ => false)) 0 0 1 0 := by
  intro hs
  exact (lt_irrefl _) ((isLocalitySensitive_iff _ _ _ _ _ _).mp hs).1

section MinHash

-- Compute the reference outcomes by taking the minimum of each permuted image; no library
-- MinHash definition or collision theorem is used in these counts.
private def countCollisions (A B : Finset (Fin 3)) : ℕ :=
  (univ.filter fun π : Equiv.Perm (Fin 3) => (A.image π).min = (B.image π).min).card

example : Fintype.card (Equiv.Perm (Fin 3)) = 6 := by decide
example : countCollisions {0, 1} {0, 1} = 6 := by decide
example : countCollisions {0, 1} {2} = 0 := by decide
example : countCollisions {0, 1} {1, 2} = 2 := by decide

local instance : MeasurableSpace (Equiv.Perm (Fin 3)) := ⊤
local instance : MeasurableSingletonClass (Equiv.Perm (Fin 3)) :=
  ⟨fun _ => MeasurableSpace.measurableSet_top⟩

private abbrev NonemptySubset := {A : Finset (Fin 3) // A.Nonempty}
private def leftSet : NonemptySubset := ⟨{0, 1}, ⟨0, by decide⟩⟩
private def rightSet : NonemptySubset := ⟨{1, 2}, ⟨1, by decide⟩⟩

private noncomputable def minHashLaw : PMF (NonemptySubset → WithTop (Fin 3)) :=
  (uniformOn (Set.univ : Set (Equiv.Perm (Fin 3)))).toPMF.map fun π A => minHash π A.val

-- Client: the pair shares one of three elements, so its distance is exactly `2 / 3`.
example : (1 / 3 : ℝ) ≤ ((minHashLaw.map fun h => decide (h leftSet = h rightSet)) true).toReal := by
  have hs := isLocalitySensitive_minHash (U := Fin 3) (d₁ := 2 / 3) (d₂ := 1)
    (by norm_num) (by norm_num) le_rfl
  have h := ((isLocalitySensitive_iff _ _ _ _ _ _).mp hs).2.1 leftSet rightSet
  have hdist : (1 : ℝ) - ((leftSet.val ∩ rightSet.val).card : ℝ) /
      (leftSet.val ∪ rightSet.val).card ≤ 2 / 3 := by
    rw [show (leftSet.val ∩ rightSet.val).card = 1 by decide,
      show (leftSet.val ∪ rightSet.val).card = 3 by decide]
    norm_num
  convert h hdist using 1 <;> norm_num [minHashLaw]

end MinHash

#print axioms Cslib.Algorithms.Lean.LocalitySensitiveHashing.IsLocalitySensitive
#print axioms Cslib.Algorithms.Lean.LocalitySensitiveHashing.isLocalitySensitive_iff
#print axioms Cslib.Algorithms.Lean.LocalitySensitiveHashing.isLocalitySensitive_minHash
