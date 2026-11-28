/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.BranchingProcess.Genealogy

@[expose] public section

open MeasureTheory MathlibExt.Probability.GaltonWatson
open scoped ENNReal

namespace MathlibExtTest.Probability.BranchingProcess.Genealogy

/-! ### Depth zero: the root is the only tip -/

/-- Keeping every tip, the genealogy of depth `0` is the single node depth `0` of the root. -/
example (ν : PMF ℕ) : genealogy ν (PMF.pure true) 0 = PMF.pure [0] := by
  rw [genealogy_zero, PMF.pure_map]
  rfl

/-- Dropping every tip leaves the empty genealogy. -/
example (ν : PMF ℕ) : genealogy ν (PMF.pure false) 0 = PMF.pure [] := by
  rw [genealogy_zero, PMF.pure_map]
  rfl

/-! ### Binary splitting: the full binary tree -/

/-- With two children for every individual, the two tips of generation `1` coalesce at the root,
one generation back. -/
example : genealogy (PMF.pure 2) (PMF.pure true) 1 = PMF.pure [1, 1] := by
  simp [genealogy_succ, genealogy_zero, concatPow_succ, concatPow_zero, PMF.pure_map,
    PMF.pure_bind]

/-- In generation `2` of the full binary tree, the four tips read `[2, 1, 2, 1]`: tips `1` and
`2` are cousins, the others are sisters. -/
example : genealogy (PMF.pure 2) (PMF.pure true) 2 = PMF.pure [2, 1, 2, 1] := by
  simp [genealogy_succ, genealogy_zero, concatPow_succ, concatPow_zero, PMF.pure_map,
    PMF.pure_bind]

/-- The number of tips of generation `2` of the full binary tree has the generation-size law
`δ₄`. -/
example : law (PMF.pure 2 : PMF ℕ).toMeasure 2 = Measure.dirac 4 := by
  rw [← toMeasure_map_length_genealogy]
  simp [genealogy_succ, genealogy_zero, concatPow_succ, concatPow_zero, PMF.pure_map,
    PMF.pure_bind, PMF.toMeasure_pure]

/-! ### A sterile root -/

/-- With no children, generation `1` is empty. -/
example (keep : PMF Bool) : genealogy (PMF.pure 0) keep 1 = PMF.pure [] := by
  rw [genealogy_succ, PMF.pure_bind, concatPow_zero]

/-! ### Shape of the genealogy -/

/-- A genealogy of depth `3` that is not empty starts with `3`, and its coalescence times lie in
`[1, 3]`. -/
example (ν : PMF ℕ) (keep : PMF Bool) (h : ℕ) (xs : List ℕ)
    (hτ : h :: xs ∈ (genealogy ν keep 3).support) : h = 3 ∧ ∀ x ∈ xs, 1 ≤ x ∧ x ≤ 3 := by
  rcases genealogy_support 3 (h :: xs) hτ with h' | ⟨ys, h', hys⟩
  · exact absurd h' (List.cons_ne_nil _ _)
  · simp only [List.cons.injEq] at h'
    obtain ⟨rfl, rfl⟩ := h'
    exact ⟨rfl, hys⟩

/-- A list starting with the wrong depth has probability `0`. -/
example (ν : PMF ℕ) (keep : PMF Bool) : genealogy ν keep 2 [1, 1] = 0 := by
  rw [PMF.apply_eq_zero_iff]
  intro h
  rcases genealogy_support 2 _ h with h' | ⟨ys, h', -⟩ <;> simp at h'

/-! ### The branching property at the root -/

/-- `Z_2` is the sum of `ξ` independent copies of `Z_1`. -/
example (ν : Measure ℕ) [IsProbabilityMeasure ν] :
    law ν 2 = ν.bind (Measure.convPow (law ν 1)) :=
  law_succ_eq_bind_convPow ν 1

end MathlibExtTest.Probability.BranchingProcess.Genealogy
