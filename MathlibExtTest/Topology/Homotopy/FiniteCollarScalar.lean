/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Scalar coordinates for a collar retraction onto the time-zero and inside faces. -/

noncomputable section

namespace FiniteCollarScalar

def sOut (s t : ℝ) : ℝ := s - min s (min t (1 - s))
def tOut (s t : ℝ) : ℝ := max 0 (t - 2 * s)
def collar (s t : ℝ) : ℝ × ℝ := (sOut s t, tOut s t)

/-- Neither coordinate increases on the collar domain. -/
theorem coordinate_bounds {s t : ℝ} (hs₀ : 0 ≤ s) (hs₁ : s ≤ 1) (ht₀ : 0 ≤ t) :
    (0 ≤ sOut s t ∧ sOut s t ≤ s) ∧ (0 ≤ tOut s t ∧ tOut s t ≤ t) := by
  have hm : 0 ≤ min s (min t (1 - s)) :=
    le_min hs₀ (le_min ht₀ (sub_nonneg.mpr hs₁))
  have htime : t - 2 * s ≤ t := by linarith
  unfold sOut tOut
  exact ⟨⟨sub_nonneg.mpr (min_le_left _ _), sub_le_self _ hm⟩,
    ⟨le_max_left _ _, max_le ht₀ htime⟩⟩

/-- The scalar retraction takes the unit square into itself. -/
theorem unit_square_bounds {s t : ℝ} (hs₀ : 0 ≤ s) (hs₁ : s ≤ 1) (ht₀ : 0 ≤ t)
    (ht₁ : t ≤ 1) :
    (0 ≤ sOut s t ∧ sOut s t ≤ 1) ∧ (0 ≤ tOut s t ∧ tOut s t ≤ 1) := by
  obtain ⟨⟨hs', hs'le⟩, ⟨ht', ht'le⟩⟩ := coordinate_bounds hs₀ hs₁ ht₀
  exact ⟨⟨hs', hs'le.trans hs₁⟩, ⟨ht', ht'le.trans ht₁⟩⟩

/-- A positive output time forces the spatial output onto the inside face. -/
theorem sOut_eq_zero_of_tOut_pos {s t : ℝ} (hs₀ : 0 ≤ s) (ht₁ : t ≤ 1)
    (h : 0 < tOut s t) : sOut s t = 0 := by
  have hpos : 0 < t - 2 * s := by
    rcases lt_or_ge 0 (t - 2 * s) with hp | hn
    · exact hp
    · rw [tOut, max_eq_left hn] at h
      exact (lt_irrefl (0 : ℝ) h).elim
  have hm : s ≤ min t (1 - s) := le_min (by linarith) (by linarith)
  simp only [sOut, min_eq_left hm, sub_self]

theorem fixes_time_zero {s : ℝ} (hs₀ : 0 ≤ s) (hs₁ : s ≤ 1) :
    collar s 0 = (s, 0) := by
  have ht : 0 - 2 * s ≤ 0 := by linarith
  unfold collar sOut tOut
  rw [min_eq_left (sub_nonneg.mpr hs₁), min_eq_right hs₀, sub_zero, max_eq_left ht]

theorem fixes_inside_face {t : ℝ} (ht₀ : 0 ≤ t) : collar 0 t = (0, t) := by
  have hm : (0 : ℝ) ≤ min t (1 - 0) := le_min ht₀ (by norm_num)
  unfold collar sOut tOut
  rw [min_eq_left hm]
  simp [max_eq_right ht₀]

theorem agrees_with_exterior {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    collar 1 t = (1, 0) := by
  have hm : min t (1 - (1 : ℝ)) = 0 := by rw [sub_self, min_eq_right ht₀]
  have ht : t - 2 * (1 : ℝ) ≤ 0 := by linarith
  unfold collar sOut tOut
  rw [hm, min_eq_right (show (0 : ℝ) ≤ 1 by norm_num), sub_zero, max_eq_left ht]

/-- On the unit interval the PL height change has vertices
`(0,0)`, `(1/8,1/4)`, `(1/2,1/2)`, `(1,1)`. -/
def q (h : ℝ) : ℝ := max h (min (2 * h) (2 * h / 3 + 1 / 6))

/-- In the first subdivided tail chart the collar coordinate is `s = 4h`. -/
def tailCollar (h t : ℝ) : ℝ × ℝ := (sOut (4 * h) t / 4, tOut (4 * h) t)
def mapHeight (p : ℝ × ℝ) : ℝ × ℝ := (q p.1, p.2)

theorem retract_then_q : mapHeight (tailCollar (1 / 16) (3 / 4)) = (0, 1 / 4) := by
  norm_num [mapHeight, tailCollar, q, sOut, tOut, min_def, max_def]

theorem q_then_retract : tailCollar (q (1 / 16)) (3 / 4) = (0, 0) := by
  norm_num [tailCollar, q, sOut, tOut, min_def, max_def]

/-- The two routes keep the same spatial point but have distinct output times. -/
theorem q_does_not_commute :
    mapHeight (tailCollar (1 / 16) (3 / 4)) ≠ tailCollar (q (1 / 16)) (3 / 4) := by
  rw [retract_then_q, q_then_retract]
  intro h
  have ht := congrArg (fun p : ℝ × ℝ => p.2) h
  norm_num at ht

end FiniteCollarScalar
