/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.Coalescent.InfinitelyManySitesHistory

/-!
# Tests for ordered genetree histories in the infinitely-many-sites model

Check label renaming, both kinds of mutation, duplicate insertion destinations, mergers of
multiple lineages, and the sampling conventions at the root.
-/

@[expose] public section

open MeasureTheory unitInterval
open scoped ENNReal NNReal

namespace MathlibExt.Biology.PopulationGenetics.Coalescent.InfinitelyManySites

open LambdaCoalescent

-- Mutation labels do not affect the canonical genetree; type order does.
example : canonicalize [([42, 7], 1), ([88, 7], 2), ([], 3)] =
    canonicalize [([8, 9], 1), ([5, 9], 2), ([], 3)] := by decide

example : canonicalize [([42, 7], 1), ([88, 7], 2), ([], 3)] ≠
    canonicalize [([88, 7], 2), ([42, 7], 1), ([], 3)] := by decide

-- A mutation of a singleton replaces the type in place, regardless of the gap.
example : mutateType [([0], 1), ([], 3)] 0 2 = [([0, 1], 1), ([], 3)] := by decide

-- Mutation from a repeated type splits off one new lineage; the old type stays present.
example : mutateType [([], 3)] 0 1 = [([], 2), ([0], 1)] := by decide

example : mutateType [([], 3)] 0 2 = [([], 3)] := by decide

-- Two gaps around an immediately descended singleton give the same canonical state.
example : mutateType [([], 2), ([0], 1)] 0 1 = mutateType [([], 2), ([0], 1)] 0 2 := by
  decide

example : sampleSize (expandType [([0], 2), ([], 1)] 0 2) = 5 := by decide

-- Kingman's block count cannot jump from three straight to one.
example : blockJumpRate (Measure.dirac (0 : I)) 3 1 = 0 := by
  simp [blockJumpRate, mergerRate_dirac_zero]

-- The star coalescent can jump directly from three lineages to one.
example : blockJumpRate (Measure.dirac (1 : I)) 3 1 = 1 := by
  norm_num [blockJumpRate, mergerRate_of_le _ (by decide : 2 ≤ 3) (le_refl 3), integral_dirac]

-- Both mutation insertion gaps contribute to the same destination; the third does not.
example (Λ : Measure I) [IsFiniteMeasure Λ] (r : ℝ≥0) (hg : blockGreen Λ 3 3 ≠ 0) :
    forwardStep Λ r 3 [([], 2), ([0], 1)] [([], 1), ([0], 1), ([1], 1)] =
      ((r : ℝ≥0∞) * 2 / 3) / eventRate Λ r 3 + ((r : ℝ≥0∞) * 2 / 3) / eventRate Λ r 3 := by
  simp [forwardStep, sampleSize, hg, Finset.sum_range_succ, show
    mutateType [([], 2), ([0], 1)] 0 0 = [([0], 1), ([], 1), ([1], 1)] by decide, show
    mutateType [([], 2), ([0], 1)] 0 1 = [([], 1), ([0], 1), ([1], 1)] by decide, show
    mutateType [([], 2), ([0], 1)] 0 2 = [([], 1), ([0], 1), ([1], 1)] by decide, show
    mutateType [([], 2), ([0], 1)] 1 0 = [([], 2), ([0, 1], 1)] by decide, root]

variable (Λ : Measure I) [IsFiniteMeasure Λ] (r : ℝ≥0)

-- The first step, including a possible multiple merger, uses the starting law in A.1.
example : forwardStep Λ r 3 root [([], 3)] = blockGreen Λ 3 3 * blockJumpRate Λ 3 1 := by
  simp [forwardStep, sampleSize]

-- After a count is skipped, no mutation or expansion is possible there.
example (hg : blockGreen Λ 3 2 = 0) : forwardStep Λ r 3 [([], 2)] [([], 3)] = 0 := by
  simp [forwardStep, sampleSize, root, hg]

-- No mutation is generated on the one-lineage root; the size-one history stops immediately.
example : forwardStep Λ r 1 root [([0], 1)] = 0 := by simp [forwardStep, sampleSize]

example : forwardHistoryMass Λ r 1 [root] = 1 := by
  simp [forwardHistoryMass, pathProduct, stopMass]

example : targetHistoryMass Λ r root [root, [([], 2)]] = 0 := by
  norm_num [targetHistoryMass, forwardHistoryMass, root]

open scoped Classical in
-- At the root the target measure is a point mass on the one-state history.
private theorem root_target (h : List Genetree) :
    targetHistoryMass Λ r root h = if h = [root] then 1 else 0 := by
  have hz (a b : Genetree) : forwardStep Λ r 1 a b = 0 := by
    have hs (s : Genetree) (P : Prop) : ¬(2 ≤ sampleSize s ∧ sampleSize s ≤ 1 ∧ P) := by
      rintro ⟨h₁, h₂, _⟩
      omega
    simp [forwardStep, hs]
  have hprod (s : List Genetree) (hs : 2 ≤ s.length) :
      pathProduct (forwardStep Λ r 1) s = 0 := by
    rcases s with _ | ⟨a, _ | ⟨b, tail⟩⟩
    · simp at hs
    · simp at hs
    · simp [pathProduct, hz]
  rcases h with _ | ⟨a, _ | ⟨b, tail⟩⟩
  · simp [targetHistoryMass]
  · by_cases ha : a = root
    · subst a
      simp [targetHistoryMass, forwardHistoryMass, pathProduct, stopMass, sampleSize, root]
    · simp [targetHistoryMass, ha]
  · have hzero : pathProduct (forwardStep Λ r 1) (a :: b :: tail).reverse = 0 :=
      hprod _ (by simp)
    have hsize : sampleSize root = 1 := rfl
    have hne : a :: b :: tail ≠ [root] := by simp
    rw [ite_eq_right hne]
    unfold targetHistoryMass
    rw [hsize]
    by_cases ha : a = root
    · have hhead : (a :: b :: tail).head? = some root := by simp [ha]
      rw [ite_eq_left hhead]
      unfold forwardHistoryMass
      split_ifs
      · split <;> simp only [hzero, zero_mul]
      · rfl
    · simp [ha]

example : optimalHistoryMass Λ r root [root] = 1 := by
  classical
  have hp : samplingMass Λ r root = 1 := by
    simp only [samplingMass, root_target Λ r]
    rw [tsum_eq_single [root]]
    · simp
    · intro h hh
      simp [hh]
  simp [optimalHistoryMass, hp, root_target]

example : backwardStep Λ r 3 root root = 1 := by simp [backwardStep]

-- The Green function omits the absorption time at count one and larger counts than the start.
example : blockGreen Λ 3 1 = 0 := by simp [blockGreen]

example : blockGreen Λ 3 4 = 0 := by simp [blockGreen]

end MathlibExt.Biology.PopulationGenetics.Coalescent.InfinitelyManySites
