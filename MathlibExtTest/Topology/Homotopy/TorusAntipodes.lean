/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Topology.Homotopy.TorusAntipodes
import Mathlib.Tactic

/-! Separating torus observations need not avoid the origin. -/

open TorusAntipodes ContinuousMap
noncomputable section
namespace TorusAntipodesTest

private def u := character 2 (-3)
private lemma eu : Equivariant u := (character_equivariant_iff ..).mpr ⟨-1, by norm_num⟩
private def shifted : C(T, ℂ) := planar u - .const T (planar u 0)
private lemma separates : Separates shifted := by
  intro x h
  exact planar_separates eu x (sub_left_inj.mp h)
private lemma samePhase : phase shifted separates = u := by
  rw [← phase_planar eu]
  apply ContinuousMap.ext; intro x; apply AddCircle.injective_toCircle one_ne_zero
  apply Subtype.ext
  rw [phase_direction, phase_direction]; congr 1
  change planar u x - planar u 0 - (planar u (antipode x) - planar u 0) = _
  abel

-- Ordinary radial normalization of this plane map at the origin is impossible. Its
-- difference-direction nevertheless has the mixed pair of signed windings (2,-3).
example : shifted 0 = 0 ∧ windings (phase shifted separates) = (2, -3) :=
  ⟨sub_self _, samePhase ▸ windings_character 2 (-3)⟩

-- Translation is allowed, but changing the direction class is not. In particular the
-- separating map with degrees (-3,2) lies in a different component although the sums agree.
example : Nonempty (shifted.HomotopyWith (planar u) (fun f ↦ Separates f)) ∧
    ¬ Nonempty (shifted.HomotopyWith (planar (character (-3) 2)) (fun f ↦ Separates f)) := by
  refine ⟨(separating_homotopy_iff _ _ separates (planar_separates eu)).mpr ?_, ?_⟩
  · rw [samePhase, phase_planar eu]
  · have h := (character_equivariant_iff (-3) 2).mpr (show Odd ((-3 : ℤ)+2) from ⟨-1, by decide⟩)
    intro e
    have w := (separating_homotopy_iff _ _ separates (planar_separates h)).mp e
    rw [samePhase, phase_planar h, u, windings_character, windings_character] at w
    norm_num at w

-- Both coordinates may be negative, but a pair with even sum is impossible for *any*
-- separating continuous plane map, not just for the displayed characters.
example : (∃ (f : C(T, ℂ)) (h : Separates f), windings (phase f h) = (-2, -5)) ∧
    ¬ ∃ (f : C(T, ℂ)) (h : Separates f), windings (phase f h) = (1, 1) := by
  rw [realized_iff, realized_iff]
  exact ⟨⟨-4, by decide⟩, by rintro ⟨k, h⟩; omega⟩

end TorusAntipodesTest
