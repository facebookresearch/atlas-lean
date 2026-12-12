/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Phylogenetics.TropicalPCA
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for the tropical metric and projection
-/

open Finset Domains.Biology.Phylogenetics.TropicalPCA

private def x : Fin 3 → ℝ
  | 0 => 0
  | 1 => 2
  | 2 => 5

private def y : Fin 3 → ℝ
  | 0 => 0
  | 1 => 1
  | 2 => 1

-- d_tr(x, y) = max(0, 1, 4) − min(0, 1, 4) = 4 − 0 = 4.
example : tropicalDist x y = 4 := by
  have hs : (univ.sup' univ_nonempty fun i => x i - y i) = 4 := by
    apply le_antisymm
    · exact sup'_le _ _ fun i _ => by fin_cases i <;> norm_num [x, y]
    · have h := le_sup' (fun i => x i - y i) (mem_univ (2 : Fin 3))
      have e : x (2 : Fin 3) - y (2 : Fin 3) = 4 := by norm_num [x, y]
      rw [e] at h; exact h
  have hi : (univ.inf' univ_nonempty fun i => x i - y i) = 0 := by
    apply le_antisymm
    · have h := inf'_le (fun i => x i - y i) (mem_univ (0 : Fin 3))
      have e : x (0 : Fin 3) - y (0 : Fin 3) = 0 := by norm_num [x, y]
      rw [e] at h; exact h
    · exact le_inf' _ _ fun i _ => by fin_cases i <;> norm_num [x, y]
  rw [tropicalDist, hs, hi]; norm_num

-- The tropical metric vanishes on the diagonal and is nonnegative.
example : tropicalDist x x = 0 := tropicalDist_self x

example : 0 ≤ tropicalDist x y := tropicalDist_nonneg x y

-- Symmetry holds concretely.
example : tropicalDist x y = tropicalDist y x := tropicalDist_comm x y

-- A single vertex `s 0 = y`: the projection never exceeds `x`, and it lies in the span.
private def s : Fin 1 → Fin 3 → ℝ
  | 0 => y

example : ∀ i, tropicalProjection s x i ≤ x i := fun i => tropicalProjection_le s x i

example : InTropicalSpan s (tropicalProjection s x) := tropicalProjection_mem_span s x

-- Two generators `(2,1,2)` and `(-2,1,1)` against `x = (0,2,5)`: the shifts are `-2` and `1`, and
-- the projection is `(0,2,2)`, so both generators win somewhere.
private def g : Fin 2 → Fin 3 → ℝ
  | 0 => fun i => match i with | 0 => 2 | 1 => 1 | 2 => 2
  | 1 => fun i => match i with | 0 => -2 | 1 => 1 | 2 => 1

private theorem infEq (f : Fin 3 → ℝ) (a : ℝ) (i₀ : Fin 3) (h₀ : f i₀ = a) (h : ∀ i, a ≤ f i) :
    univ.inf' univ_nonempty f = a := by
  apply le_antisymm
  · have := inf'_le f (mem_univ i₀)
    rw [h₀] at this; exact this
  · exact le_inf' _ _ fun i _ => h i

private theorem lam0 : (univ.inf' univ_nonempty fun j => x j - g 0 j) = -2 :=
  infEq _ _ 0 (by norm_num [x, g]) fun i => by fin_cases i <;> norm_num [x, g]

private theorem lam1 : (univ.inf' univ_nonempty fun j => x j - g 1 j) = 1 :=
  infEq _ _ 1 (by norm_num [x, g]) fun i => by fin_cases i <;> norm_num [x, g]

private theorem projEq (i : Fin 3) (a : ℝ) (l₀ : Fin 2)
    (hle : ∀ l, (univ.inf' univ_nonempty fun j => x j - g l j) + g l i ≤ a)
    (hat : (univ.inf' univ_nonempty fun j => x j - g l₀ j) + g l₀ i = a) :
    tropicalProjection g x i = a := by
  apply le_antisymm (sup'_le _ _ fun l _ => hle l)
  calc a = (univ.inf' univ_nonempty fun j => x j - g l₀ j) + g l₀ i := hat.symm
    _ ≤ _ := le_sup' (fun l => (univ.inf' univ_nonempty fun j => x j - g l j) + g l i)
      (mem_univ l₀)

-- Coordinate 0 is `0`, won by the first generator.
example : tropicalProjection g x 0 = 0 :=
  projEq 0 0 0
    (Fin.forall_fin_two.mpr ⟨by rw [lam0]; norm_num [g], by rw [lam1]; norm_num [g]⟩)
    (by rw [lam0]; norm_num [g])

-- Coordinates 1 and 2 are both `2`, won by the second generator.
example : tropicalProjection g x 1 = 2 :=
  projEq 1 2 1
    (Fin.forall_fin_two.mpr ⟨by rw [lam0]; norm_num [g], by rw [lam1]; norm_num [g]⟩)
    (by rw [lam1]; norm_num [g])

example : tropicalProjection g x 2 = 2 :=
  projEq 2 2 1
    (Fin.forall_fin_two.mpr ⟨by rw [lam0]; norm_num [g], by rw [lam1]; norm_num [g]⟩)
    (by rw [lam1]; norm_num [g])
