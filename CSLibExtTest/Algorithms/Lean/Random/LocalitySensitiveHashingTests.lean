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
example's collision counts. The actual collision mass is checked against `1 / 3` for a
partially overlapping pair, and separate clients apply the near and far bounds at equality.
-/

open Cslib.Algorithms.Lean.LocalitySensitiveHashing
open Cslib.Bioinformatics.Sketching.MinHash (minHash uniformOn_minHash_collision)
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

private theorem inter_card : (leftSet.val ∩ rightSet.val).card = 1 := by decide
private theorem union_card : (leftSet.val ∪ rightSet.val).card = 3 := by decide

private theorem overlap_dist : (1 : ℝ) - ((leftSet.val ∩ rightSet.val).card : ℝ) /
    (leftSet.val ∪ rightSet.val).card = 2 / 3 := by
  norm_num [inter_card, union_card]

private noncomputable def collisionMass : ℝ :=
  ((minHashLaw.map fun h => decide (h leftSet = h rightSet)) true).toReal

-- Check the actual hash law without the sensitivity theorem: two of the six orders collide.
example : collisionMass = 1 / 3 := by
  unfold collisionMass minHashLaw
  rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply,
    PMF.toOuterMeasure_map_apply, ← PMF.toMeasure_apply_eq_toOuterMeasure,
    Measure.toPMF_toMeasure]
  change (uniformOn Set.univ {π : Equiv.Perm (Fin 3) |
    decide (minHash π leftSet.val = minHash π rightSet.val) = true}).toReal = _
  simp only [decide_eq_true_eq]
  rw [uniformOn_minHash_collision _ _ (leftSet.property.mono subset_union_left)]
  norm_num [inter_card, union_card, ENNReal.toReal_div]

-- Client: the pair at distance `2 / 3` is included in the near bound.
example : (1 / 3 : ℝ) ≤ collisionMass := by
  have hs := isLocalitySensitive_minHash (U := Fin 3) (d₁ := 2 / 3) (d₂ := 1)
    (by norm_num) (by norm_num) le_rfl
  have h := ((isLocalitySensitive_iff _ _ _ _ _ _).mp hs).2.1 leftSet rightSet
  convert h (by rw [overlap_dist]) using 1 <;> norm_num [collisionMass, minHashLaw]

-- Client: the same pair is included in the far bound when `d₂ = 2 / 3`.
example : collisionMass ≤ (1 / 3 : ℝ) := by
  have hs := isLocalitySensitive_minHash (U := Fin 3) (d₁ := 0) (d₂ := 2 / 3)
    le_rfl (by norm_num) (by norm_num)
  have h := ((isLocalitySensitive_iff _ _ _ _ _ _).mp hs).2.2 leftSet rightSet
  convert h (by rw [overlap_dist]) using 1 <;> norm_num [collisionMass, minHashLaw]

end MinHash

#print axioms Cslib.Algorithms.Lean.LocalitySensitiveHashing.IsLocalitySensitive
#print axioms Cslib.Algorithms.Lean.LocalitySensitiveHashing.isLocalitySensitive_iff
#print axioms Cslib.Algorithms.Lean.LocalitySensitiveHashing.isLocalitySensitive_minHash
