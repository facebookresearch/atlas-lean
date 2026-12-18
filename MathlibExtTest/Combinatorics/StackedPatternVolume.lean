/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.StackedPatternVolume
import all MathlibExt.Combinatorics.ContinuousTuranOpxDDilateLe
import Mathlib.MeasureTheory.Constructions.Pi

/-! # The additive volume term is needed even for a singleton base -/

open MetaMathlibExt Set MeasureTheory

private abbrev twoLevels : Set (Fin 3 → ℝ) :=
  {v | Fin.init v ∈ ({0} : Set (Fin 2 → ℝ)) ∧ ∃ i : ℕ, 1 ≤ i ∧ i ≤ 2 ∧ v (Fin.last 2) = i * 2}

-- The first term of the bound vanishes. The new theorem gives an O(n²) upper bound.
example : ∃ K : ℝ, ∀ n : ℝ, 0 < n → opxD 3 n twoLevels ≤ K * n ^ 2 := by
  obtain ⟨K, hK⟩ := opxD_stack_le 2 2 le_rfl le_rfl (by norm_num : (0 : ℝ) < 2)
  refine ⟨K, fun n hn => ?_⟩
  simpa only [opxD_subsingleton n (subsingleton_singleton (a := (0 : Fin 2 → ℝ))), Nat.cast_ofNat,
    Real.zero_rpow (by norm_num : (1 / (2 : ℝ)) ≠ 0), zero_mul, zero_add] using
    hK ({0} : Set (Fin 2 → ℝ)) n hn

-- Conversely a slab of thickness one avoids the levels 2 and 4 and has volume n².
example {n : ℝ} (hn : 1 ≤ n) : n ^ 2 ≤ opxD 3 n twoLevels := by
  let side : Fin 3 → Set ℝ := ![Ioo 0 n, Ioo 0 n, Ioo 0 1]
  let U := univ.pi side
  have hU : IsOpen U := isOpen_set_pi finite_univ (fun i _ => by fin_cases i <;> exact isOpen_Ioo)
  have hsub : U ⊆ Icc 0 (fun _ => n) := by
    intro p hp
    have h (i) : 0 ≤ p i ∧ p i ≤ n := by
      have hi := hp i (mem_univ i)
      fin_cases i <;> first | exact ⟨hi.1.le, hi.2.le⟩ | exact ⟨hi.1.le, hi.2.le.trans hn⟩
    exact ⟨fun i => (h i).1, fun i => (h i).2⟩
  let p (x : ℝ) : Fin 3 → ℝ := ![0, 0, x]
  have init (x) : Fin.init (p x) = 0 := by funext i; fin_cases i <;> rfl
  have p2 : p 2 ∈ twoLevels := ⟨init _, 1, by decide, by decide, by simp [p]⟩
  have p4 : p 4 ∈ twoLevels := ⟨init _, 2, by decide, by decide, by norm_num [p]⟩
  have avoid : ¬ ContainsPatternD U twoLevels := by
    rintro ⟨g, gap, image⟩
    have lo : g (Fin.last 2) ((p 2) (Fin.last 2)) ∈ Ioo 0 1 := image _ p2 (Fin.last 2) (mem_univ _)
    have hi : g (Fin.last 2) ((p 4) (Fin.last 2)) ∈ Ioo 0 1 := image _ p4 (Fin.last 2) (mem_univ _)
    have hh := gap (Fin.last 2) _ p4 _ p2 (by norm_num [p])
    change 4 - 2 ≤ g (Fin.last 2) 4 - g (Fin.last 2) 2 at hh
    have hl : 0 < g (Fin.last 2) 2 := lo.1
    have hu : g (Fin.last 2) 4 < 1 := hi.2
    linarith
  have V : volume.real U = n ^ 2 := by
    simp [measureReal_def, U, volume_pi_pi, Fin.prod_univ_succ, side, Real.volume_Ioo,
      ENNReal.toReal_ofReal (by linarith : 0 ≤ n), sq]
  exact V ▸ volumeReal_le_opxD hU hsub avoid
