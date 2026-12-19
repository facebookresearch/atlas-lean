/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Covering.PowerCylinder
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Tactic

open Set MappingCylinder MappingCylinder.CirclePower
open scoped unitInterval

noncomputable section

private abbrev S (m : ℕ) := TopCat.of (ZMod m)
private abbrev Total (m : ℕ) := ℝ × ↥(TopCat.cone (S m))
private abbrev powMap (m : ℕ) := m • ContinuousMap.id UnitAddCircle
private abbrev foot (m : ℕ) (j : ZMod m) : ↥(TopCat.cone (S m)) := TopCat.coneBase (S m) j

private lemma projection_foot (m : ℕ) [NeZero m] (t : ℝ) (j : ZMod m) :
    projection m (t, foot m j) = source (powMap m) (↑(t / (m : ℝ)) + j.toAddCircle) := by
  obtain ⟨h, h'⟩ := boundaryLines_coordinates m t j
  rwa [h] at h'

private lemma deck_foot (m : ℕ) [NeZero m] (k : ℤ) (t : ℝ) (j : ZMod m) :
    deckEquiv m (Multiplicative.ofAdd k) • (t, foot m j) = (t + k, foot m (j - k)) := by
  have h := deckEquiv_spoke m k t j 0
  have h₀ : TopCat.I.homeomorph.symm 0 = (0 : TopCat.I.{0}) :=
    TopCat.I.homeomorph.injective (by simp)
  rw [h₀] at h
  exact h

-- A positive turn along the outer circle lifts with displacement m, not 1. This
-- checks the chosen covering's actual path lift from the foot of spoke zero.
private def outerLoop (m : ℕ) : C(I, MappingCylinder (powMap m)) :=
  (source (powMap m)).comp ⟨fun s ↦ ((s : ℝ) : UnitAddCircle),
    (AddCircle.continuous_mk' 1).comp continuous_subtype_val⟩

private def outerLift (m : ℕ) : C(I, Total m) :=
  ⟨fun s ↦ ((m : ℝ) * (s : ℝ), foot m 0), by fun_prop⟩

example (m : ℕ) [NeZero m] :
    ∃ h₀ : outerLoop m 0 = projection m (0, foot m 0),
      (universalCover m).1.liftPath (outerLoop m) (0, foot m 0) h₀ 1 =
        deckEquiv m (Multiplicative.ofAdd (m : ℤ)) • ((0 : ℝ), foot m 0) := by
  have h (s : I) : projection m (outerLift m s) = outerLoop m s := by
    change projection m (_, foot m 0) = source (powMap m) ((s : ℝ) : UnitAddCircle)
    rw [projection_foot, map_zero, add_zero, mul_div_cancel_left₀ _ (by exact_mod_cast NeZero.ne m)]
  have hs : outerLift m 0 = (0, foot m 0) := Prod.ext (mul_zero _) rfl
  have h₀ := (h 0).symm.trans (congrArg (projection m) hs)
  refine ⟨h₀, ?_⟩
  have e := ((universalCover m).1.eq_liftPath_iff' h₀ (Γ := outerLift m)).mpr ⟨funext h, hs⟩
  rw [← e, deck_foot]
  apply Prod.ext
  · simp [outerLift]
  · change foot m 0 = foot m (0 - ((m : ℤ) : ZMod m))
    simp

-- Different outer lines cannot be joined *within* the inverse image of the outer circle,
-- even though the total covering space is contractible. On the same line the real coordinate
-- puts no restriction on the endpoints.
example (m : ℕ) [NeZero m] (t v : ℝ) (i j : ZMod m) :
    Joined (boundaryLines m (t, i)) (boundaryLines m (v, j)) ↔ i = j := by
  let e := boundaryLines m
  constructor
  · intro h
    have hh := (h.map e.symm.continuous).map continuous_snd
    change Joined ((e.symm (e (t, i))).2) ((e.symm (e (v, j))).2) at hh
    rw [e.symm_apply_apply, e.symm_apply_apply] at hh
    obtain ⟨γ⟩ := hh
    exact (isPreconnected_range γ.continuous).subsingleton ⟨0, γ.source⟩ ⟨1, γ.target⟩
  · rintro rfl
    exact (PathConnectedSpace.joined t v).map (e.continuous.comp (continuous_id.prodMk
      (continuous_const (y := i))))

-- In the three-spoke case the generator sends spoke zero to two, not one.
example : deckEquiv 3 (Multiplicative.ofAdd 1) • ((0 : ℝ), foot 3 0) = (1, foot 3 2) := by
  rw [deck_foot]
  norm_num
  exact congrArg (foot 3) (by decide : (-1 : ZMod 3) = 2)

end
