/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.RectangularSubgamePayoffs
import Mathlib.Tactic

/-! # Tests for rectangular SPE payoff sets -/

open Set MathlibExt.GameTheory MathlibExt.GameTheory.RectangularSubgamePayoffs

private def pt (x y : ℝ) (d : Bool) : ℝ := if d then y else x
private abbrev PayoffTree := PerfectInfoGame Bool
private def fork (d : Bool) (L R : PayoffTree) : PayoffTree := .node d ![L, R]
private def band (l h y : ℝ) : PayoffTree := fork true (.leaf (pt l y)) (.leaf (pt h y))

private theorem terminal {z u : Bool → ℝ} : z ∈ payoffs (.leaf u) ↔ z = u :=
  ⟨fun ⟨_, _, h⟩ => h.symm, fun h => ⟨(), trivial, h.symm⟩⟩

private theorem band_spec (l h y : ℝ) (hl : l ≤ h) (z : Bool → ℝ) :
    z ∈ payoffs (band l h y) ↔ z true = y ∧ z false ∈ Icc l h := by
  rw [band, fork, binary_merge]
  constructor
  · rintro ⟨x, hx, r, hr, hm⟩
    obtain rfl := terminal.mp hx
    obtain rfl := terminal.mp hr
    rcases hm with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨_, he, hm⟩
    · exact ⟨rfl, le_rfl, hl⟩
    · exact ⟨rfl, hl, le_rfl⟩
    · exact ⟨he, uIcc_of_le hl ▸ hm⟩
  · rintro ⟨ey, hz⟩
    exact ⟨_, terminal.mpr rfl, _, terminal.mpr rfl,
      Or.inr (Or.inr ⟨rfl, ey, (uIcc_of_le hl).symm ▸ hz⟩)⟩

-- Both children have a continuum of optimal behaviors. Their overlapping mover values
-- generate an entire two-dimensional rectangle, not merely a union of leaf points or segments.
private def game : PayoffTree := fork false (band (-2) 4 6) (band 1 7 (-1))

private theorem game_spec (z : Bool → ℝ) : z ∈ payoffs game ↔
    (z false ∈ Icc 1 4 ∧ z true ∈ Icc (-1) 6) ∨ (z false ∈ Icc 4 7 ∧ z true = -1) := by
  rw [game, fork, binary_merge]
  simp only [band_spec (-2) 4 6 (by norm_num), band_spec 1 7 (-1) (by norm_num)]
  constructor
  · rintro ⟨x, ⟨ex, hx⟩, y, ⟨ey, hy⟩, hm⟩
    rw [Bool.not_false, ex, ey, uIcc_of_ge (by norm_num : (-1 : ℝ) ≤ 6)] at hm
    rcases hm with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨e, ez, he⟩ <;> simp_all only [mem_Icc] <;> grind
  · rintro (⟨hx, hy⟩ | ⟨hx, hy⟩)
    · refine ⟨pt (z false) 6, ⟨rfl, by change z false ∈ Icc (-2) 4; exact ⟨by linarith [hx.1], hx.2⟩⟩,
        pt (z false) (-1), ⟨rfl, by change z false ∈ Icc 1 7; exact ⟨hx.1, by linarith [hx.2]⟩⟩,
        Or.inr (Or.inr ⟨rfl, rfl, ?_⟩)⟩
      simpa [pt, uIcc_of_ge (by norm_num : (-1 : ℝ) ≤ 6)] using hy
    · exact ⟨pt (-2) 6, ⟨rfl, le_rfl, by norm_num [pt]⟩, z,
        ⟨hy, by exact ⟨by linarith [hx.1], hx.2⟩⟩,
        Or.inr (Or.inl ⟨rfl, by change -2 ≤ z false; linarith [hx.1]⟩)⟩

example : ∃ R ⊆ intervals (grid game false) ×ˢ intervals (grid game true), R.card ≤ 64 ∧
    (∃ r ∈ R, (3 : ℝ) ∈ Icc r.1.1 r.1.2 ∧ (2 : ℝ) ∈ Icc r.2.1 r.2.2) ∧
    ¬ ∃ r ∈ R, (5 : ℝ) ∈ Icc r.1.1 r.1.2 ∧ (2 : ℝ) ∈ Icc r.2.1 r.2.2 := by
  obtain ⟨R, hs, hc, he⟩ := equilibrium_payoff_rectangles game
  refine ⟨R, hs, ?_, (he (pt 3 2)).mp ?_, fun h => ?_⟩
  · simpa [leaves, game, fork, band, Fin.sum_univ_two] using hc
  · rw [game_spec]; norm_num [pt]
  · have := (game_spec _).mp ((he (pt 5 2)).mpr h)
    norm_num [pt] at this

-- An off-path threat would allow the right leaf if the other player chose the low left
-- payoff. That action is strictly suboptimal in the left subtree, so the right leaf is not SPE.
example : pt 2 (-1) ∉ payoffs (fork false (fork true (.leaf (pt 0 0)) (.leaf (pt 4 9)))
    (.leaf (pt 2 (-1)))) := by
  simp only [fork, binary_merge, terminal]
  norm_num [pt, funext_iff]
  grind
