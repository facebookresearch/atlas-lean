/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Tactic.NormNum
import MathlibExt.Combinatorics.ContinuousTuranOpxDilateLe

open MetaMathlibExt

namespace MathlibExtTest.Combinatorics.ContinuousTuranOpxDilateLe

-- The empty pattern via `opx_dilate_le`: the subsingleton branch gives nine times zero.
example : opx 10 ((fun p : ℝ × ℝ => (2 : ℝ) • p) '' (∅ : Set (ℝ × ℝ)))
    ≤ 9 * opx 4 (∅ : Set (ℝ × ℝ)) := by
  have hx : ∀ p ∈ (∅ : Set (ℝ × ℝ)), ∀ p' ∈ (∅ : Set (ℝ × ℝ)),
      p.1 < p'.1 → (∀ r ∈ (∅ : Set (ℝ × ℝ)), ¬ (p.1 < r.1 ∧ r.1 < p'.1)) →
      (1 : ℝ) ≤ p'.1 - p.1 ∧ p'.1 - p.1 ≤ 1 := by
    simp
  have hy : ∀ p ∈ (∅ : Set (ℝ × ℝ)), ∀ p' ∈ (∅ : Set (ℝ × ℝ)),
      p.2 < p'.2 → (∀ r ∈ (∅ : Set (ℝ × ℝ)), ¬ (p.2 < r.2 ∧ r.2 < p'.2)) →
      (1 : ℝ) ≤ p'.2 - p.2 ∧ p'.2 - p.2 ≤ 1 := by
    simp
  have hP : (∅ : Set (ℝ × ℝ)).Finite := by simp
  have h := opx_dilate_le hP (c := 1) (d := 1) (q := 2) (n := 10)
    (by norm_num) (by norm_num) (by norm_num) hx hy
  have hk : ((⌈(2 : ℝ) * 1 / 1⌉ : ℝ) + 1) ^ 2 = (9 : ℝ) := by norm_num
  have hm : (⌈(⌈(10 : ℝ) / 1⌉ : ℝ) / ((⌈(2 : ℝ) * 1 / 1⌉ : ℝ) + 1)⌉ : ℝ) * (1 : ℝ)
      = (4 : ℝ) := by norm_num
  simpa only [hk, hm] using h

-- A single point via `opx_dilate_le`: consecutive gaps are vacuous, same numeric bound.
example : opx 10 ((fun p : ℝ × ℝ => (2 : ℝ) • p) '' ({(0, 0)} : Set (ℝ × ℝ)))
    ≤ 9 * opx 4 ({(0, 0)} : Set (ℝ × ℝ)) := by
  have hx : ∀ p ∈ ({(0, 0)} : Set (ℝ × ℝ)), ∀ p' ∈ ({(0, 0)} : Set (ℝ × ℝ)),
      p.1 < p'.1 → (∀ r ∈ ({(0, 0)} : Set (ℝ × ℝ)), ¬ (p.1 < r.1 ∧ r.1 < p'.1)) →
      (1 : ℝ) ≤ p'.1 - p.1 ∧ p'.1 - p.1 ≤ 1 := by
    intro p hp p' hp' hlt hnone
    simp at hp hp'
    rcases hp with rfl
    rcases hp' with rfl
    norm_num at hlt
  have hy : ∀ p ∈ ({(0, 0)} : Set (ℝ × ℝ)), ∀ p' ∈ ({(0, 0)} : Set (ℝ × ℝ)),
      p.2 < p'.2 → (∀ r ∈ ({(0, 0)} : Set (ℝ × ℝ)), ¬ (p.2 < r.2 ∧ r.2 < p'.2)) →
      (1 : ℝ) ≤ p'.2 - p.2 ∧ p'.2 - p.2 ≤ 1 := by
    intro p hp p' hp' hlt hnone
    simp at hp hp'
    rcases hp with rfl
    rcases hp' with rfl
    norm_num at hlt
  have hP : ({(0, 0)} : Set (ℝ × ℝ)).Finite := by simp
  have h := opx_dilate_le hP (c := 1) (d := 1) (q := 2) (n := 10)
    (by norm_num) (by norm_num) (by norm_num) hx hy
  have hk : ((⌈(2 : ℝ) * 1 / 1⌉ : ℝ) + 1) ^ 2 = (9 : ℝ) := by norm_num
  have hm : (⌈(⌈(10 : ℝ) / 1⌉ : ℝ) / ((⌈(2 : ℝ) * 1 / 1⌉ : ℝ) + 1)⌉ : ℝ) * (1 : ℝ)
      = (4 : ℝ) := by norm_num
  simpa only [hk, hm] using h

-- Two diagonal points with unit gaps dilate by two: the bound is nine times the number at side 4.
example : opx 10 ((fun p : ℝ × ℝ => (2 : ℝ) • p) '' ({(0, 0), (1, 1)} : Set (ℝ × ℝ)))
    ≤ 9 * opx 4 ({(0, 0), (1, 1)} : Set (ℝ × ℝ)) := by
  have hx : ∀ p ∈ ({(0, 0), (1, 1)} : Set (ℝ × ℝ)), ∀ p' ∈ ({(0, 0), (1, 1)} : Set (ℝ × ℝ)),
      p.1 < p'.1 → (∀ r ∈ ({(0, 0), (1, 1)} : Set (ℝ × ℝ)), ¬ (p.1 < r.1 ∧ r.1 < p'.1)) →
      (1 : ℝ) ≤ p'.1 - p.1 ∧ p'.1 - p.1 ≤ 1 := by
    intro p hp p' hp' hlt hnone
    simp at hp hp'
    rcases hp with rfl | rfl <;> rcases hp' with rfl | rfl
    · norm_num at hlt
    · constructor <;> norm_num
    · norm_num at hlt
    · norm_num at hlt
  have hy : ∀ p ∈ ({(0, 0), (1, 1)} : Set (ℝ × ℝ)), ∀ p' ∈ ({(0, 0), (1, 1)} : Set (ℝ × ℝ)),
      p.2 < p'.2 → (∀ r ∈ ({(0, 0), (1, 1)} : Set (ℝ × ℝ)), ¬ (p.2 < r.2 ∧ r.2 < p'.2)) →
      (1 : ℝ) ≤ p'.2 - p.2 ∧ p'.2 - p.2 ≤ 1 := by
    intro p hp p' hp' hlt hnone
    simp at hp hp'
    rcases hp with rfl | rfl <;> rcases hp' with rfl | rfl
    · norm_num at hlt
    · constructor <;> norm_num
    · norm_num at hlt
    · norm_num at hlt
  have hP : ({(0, 0), (1, 1)} : Set (ℝ × ℝ)).Finite := by simp
  have h := opx_dilate_le hP (c := 1) (d := 1) (q := 2) (n := 10)
    (by norm_num) (by norm_num) (by norm_num) hx hy
  have hk : ((⌈(2 : ℝ) * 1 / 1⌉ : ℝ) + 1) ^ 2 = (9 : ℝ) := by norm_num
  have hm : (⌈(⌈(10 : ℝ) / 1⌉ : ℝ) / ((⌈(2 : ℝ) * 1 / 1⌉ : ℝ) + 1)⌉ : ℝ) * (1 : ℝ)
      = (4 : ℝ) := by norm_num
  simpa only [hk, hm] using h

end MathlibExtTest.Combinatorics.ContinuousTuranOpxDilateLe
