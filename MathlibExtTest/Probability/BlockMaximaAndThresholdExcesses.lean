/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.BlockMaximaAndThresholdExcesses
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Comparing the two extraction lists -/

open WantedExt.Probability.BlockMaximaAndThresholdExcesses

-- An excess above any nonnegative level occurs exactly when a block maximum exceeds
-- the threshold plus that level. The statement also covers an empty record.
example (b m : ℕ) (hb : 0 < b) (u δ : ℝ) (hδ : 0 ≤ δ) (x : Fin (m * b) → ℝ) :
    let p := (extractBlockMaximaAndStrictThresholdExcesses b m hb u x).val
    (∃ y ∈ p.2, δ < y) ↔ ∃ z ∈ p.1, u + δ < z := by
  let p := extractBlockMaximaAndStrictThresholdExcesses b m hb u x
  obtain ⟨hB, hmax, hE⟩ := p.property
  change (∃ y ∈ p.val.2, δ < y) ↔ ∃ z ∈ p.val.1, u + δ < z
  rw [hE]
  constructor
  · rintro ⟨y, hy, hδy⟩
    obtain ⟨v, hv, he⟩ := List.mem_filterMap.mp hy
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hv
    obtain ⟨⟨j, r⟩, rfl⟩ := finProdFinEquiv.surjective i
    split at he
    · have hxy := Option.some.inj he
      exact ⟨_, List.get_mem _ (j.cast hB.symm), lt_of_lt_of_le (by linarith) ((hmax j).1 r)⟩
    · contradiction
  · rintro ⟨z, hz, hδz⟩
    obtain ⟨idx, rfl⟩ := List.get_of_mem hz
    obtain ⟨r, he⟩ := (hmax (idx.cast hB)).2
    simp only [Fin.cast_cast, Fin.cast_refl, id_eq] at he
    rw [he] at hδz
    refine ⟨_, List.mem_filterMap.mpr ⟨_, List.mem_ofFn.mpr ⟨finProdFinEquiv (_, r), rfl⟩,
      ite_eq_left (by linarith)⟩, by linarith⟩

-- The two blocks are (-3,-1,-1) and (-4,0,-2). The first maximum is negative,
-- the repeated excess survives, and the observation at the threshold contributes nothing.
private def sample : Fin 6 → ℝ := ![-3, -1, -1, -4, 0, -2]

example : (extractBlockMaximaAndStrictThresholdExcesses 3 2 (by decide) (-2) sample).val =
    ([-1, 0], [1, 1, 2]) := by
  let p := extractBlockMaximaAndStrictThresholdExcesses 3 2 (by decide) (-2) sample
  change p.val = _
  obtain ⟨hB, hm, he⟩ := p.property
  apply Prod.ext
  · have eqMax (j : Fin 2) : p.val.1.get (j.cast hB.symm) = (![-1, 0] : Fin 2 → ℝ) j := by
      have upper := (hm j).1 (1 : Fin 3)
      obtain ⟨r, attained⟩ := (hm j).2
      apply le_antisymm
      · rw [attained]; fin_cases j <;> fin_cases r <;> norm_num [sample, finProdFinEquiv]
      · convert upper using 1; fin_cases j <;> rfl
    apply List.ext_get (by simpa using hB); intro i hi hi'
    have h : i < 2 := hB ▸ hi
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
    · exact eqMax 0
    · exact eqMax 1
  · rw [he]
    change List.filterMap (fun v : ℝ ↦ if -2 < v then some (v - -2) else none)
      [-3, -1, -1, -4, 0, -2] = [1, 1, 2]
    norm_num [List.filterMap]
