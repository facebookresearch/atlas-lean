/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Order.Monotone.ExtremalExtension

open Set Real

-- For empty data and bounds 0 and 1 the least extension is identically zero.
example : IsLeast {g : ℝ → ℝ | Monotone g ∧ ∀ x, g x ∈ Icc 0 1} (fun _ => 0) := by
  have h := isLeast_bounded_monotone_extension (S := ∅) (f := fun _ => (0 : ℝ))
    (L := 0) (U := 1) zero_le_one (fun _ _ _ _ _ => le_rfl) (by simp)
  simpa using h

-- Equal data at the two endpoints force every nondecreasing extension to agree between them.
example {g : ℝ → ℝ} (hg : Monotone g) (h0 : g 0 = 3) (h1 : g 1 = 3) : g (1 / 2) = 3 := by
  have agree : EqOn g (fun _ => 3) ({0, 1} : Set ℝ) := by
    rintro x (rfl | hx)
    · exact h0
    · exact mem_singleton_iff.mp hx ▸ h1
  apply monotone_extension_eqOn_plateau (S := {0, 1}) (a := 0) (b := 1) (f := fun _ => 3)
    (by simp) (fun ε hε => ⟨1, by simp, le_rfl, by linarith⟩) hg agree
  constructor <;> norm_num

-- Strictly increasing bounded data do not guarantee a strictly increasing extension.
example : ¬ ∀ (S : Set ℝ) (f : ℝ → ℝ), StrictMonoOn f S → BddBelow (f '' S) →
    BddAbove (f '' S) → ∃ g : ℝ → ℝ, StrictMono g ∧ EqOn g f S := by
  obtain ⟨S, f, hstrict, hlo, hhi, _, hn⟩ := exists_strictMonoOn_bounded_no_strictMono_extension
  exact fun hall => hn (hall S f hstrict hlo hhi)

-- A nondecreasing extension does exist in that counterexample; it must identify two points.
example : ∃ (S : Set ℝ) (f g : ℝ → ℝ), StrictMonoOn f S ∧ EqOn g f S ∧ Monotone g ∧
    ∃ x y, x < y ∧ g x = g y := by
  obtain ⟨S, f, hs, _, _, ⟨g, hg, heq⟩, hn⟩ := exists_strictMonoOn_bounded_no_strictMono_extension
  refine ⟨S, f, g, hs, heq, hg, ?_⟩
  by_contra! h
  exact hn ⟨g, fun x y hxy => lt_of_le_of_ne (hg hxy.le) (h x y hxy), heq⟩
