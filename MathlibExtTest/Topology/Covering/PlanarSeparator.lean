/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Covering.PlanarSeparator
import Mathlib.Tactic

noncomputable section

open DoubleCoverSeparator
local notation "T" => UnitAddCircle
local notation "sq" => (2 • · : T → T)
local notation "cov" => IsAddQuotientCoveringMap.isCoveringMap _ _
  (AddCircle.isAddQuotientCoveringMap_nsmul_of_ne_zero (1 : ℝ) 2)
local notation "loop₁" => AddCircle.zsmulLoop 1 0 1

namespace PlanarSeparatorTest

-- A separator may itself vanish: subtract the constant 1 from the unit observation.
private abbrev F := CircleCover.oddObservation 0
private def shifted : C(T, ℂ) := F + (ContinuousMap.const T (-1 : ℂ)).comp ⟨sq, (cov).continuous⟩
private lemma shifted_sep : Separates CircleCover.two_sheets shifted :=
  translate_separates cov _ _ (CircleCover.odd_separates 0) _

example : shifted 0 = 0 ∧ shifted ((1 / 2 : ℝ) : T) ≠ 0 := by
  have hz : shifted 0 = 0 := by
    change F 0 + -1 = 0
    rw [CircleCover.observation_at]; simp
  refine ⟨hz, ?_⟩
  have hn := shifted_sep 0
  rw [CircleCover.other_half, zero_add, hz] at hn
  exact Ne.symm hn

example : phase cov _ shifted shifted_sep = phase cov _ F (CircleCover.odd_separates 0) :=
  translated_phase cov _ F (CircleCover.odd_separates 0) _

-- The same connected cover has separators of degree +1 and -1; the cover alone does not
-- classify the homotopies of its planar observations.
private abbrev G := CircleCover.oddObservation (-1)
example : ¬ Nonempty (F.HomotopyWith G (fun H ↦ Separates CircleCover.two_sheets H)) := by
  intro h
  have e := (CircleCover.classes_by_degree cov _ F G (CircleCover.odd_separates 0)
    (CircleCover.odd_separates (-1))).mp h
  rw [CircleCover.observation_degree, CircleCover.observation_degree] at e
  norm_num at e

example (e : sq ⁻¹' {(0 : T)}) : ((cov).monodromy (.mk loop₁) e).val =
    (e.val + ((1 / 2 : ℝ) : T)) := by
  rw [← CircleCover.other_half]
  apply (exchanges_iff_odd cov _ G (CircleCover.odd_separates (-1)) loop₁ e).mpr
  rw [CircleCover.observation_degree]; exact ⟨-1, by norm_num⟩

example : ∃ H : T ≃ₜ Function.Pullback (⇑((3 : ℤ) • ContinuousMap.id T)) sq,
    ∀ x, (H x).fst = sq x := by
  apply (realization cov CircleCover.two_sheets _).mp
  refine ⟨CircleCover.oddObservation 1, CircleCover.odd_separates 1, ?_⟩
  rw [CircleCover.odd_discriminant]; norm_num

example : ¬ ∃ (f : C(T, ℂ)) (hf : Separates CircleCover.two_sheets f),
    winding (discriminant cov _ f hf) loop₁ = -2 := by
  rw [CircleCover.odd_degrees]; decide

example : ∃ (f : C(T × Bool, ℂ)) (hf : Separates (Split.two_sheets T) f),
    winding (discriminant (Split.covering T) _ f hf) loop₁ = -2 := by
  apply (Split.even_degrees (-2)).mpr
  exact ⟨-1, by norm_num⟩

-- On a disconnected base the two possible signs can be chosen independently. They give
-- the same discriminant without forcing the observations themselves to agree.
private def flag : C(Bool, T) :=
  ⟨fun b ↦ if b then ((1 / 2 : ℝ) : T) else 0, continuous_of_discreteTopology⟩
private def u : C(Bool × Bool, T) := flag.comp ContinuousMap.snd
private lemma half_add : ((1 / 2 : ℝ) : T) + ((1 / 2 : ℝ) : T) = 0 := by
  rw [← AddCircle.coe_add, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, AddCircle.coe_period]
private lemma hu : OddPhase (Split.two_sheets Bool) u := by
  rintro ⟨b, i⟩; rw [Split.other_flip]; cases i
  · exact (zero_add _).symm
  · exact half_add.symm
private abbrev A := planar u
private lemma hA : Separates (Split.two_sheets Bool) A := planar_sep _ _ hu
private abbrev K := twist (Split.covering Bool) _ A hA flag
private lemma hK : Separates (Split.two_sheets Bool) K :=
  twist_sep (Split.covering Bool) _ A hA flag
private lemma flag_two : 2 • flag = 0 := by
  ext b; cases b
  · exact nsmul_zero 2
  · exact (two_nsmul _).trans half_add

example : Nonempty (A.HomotopyWith K (fun v ↦ Separates (Split.two_sheets Bool) v)) := by
  apply (separating_homotopy_iff (Split.covering Bool) _ _ _ hA hK).mpr
  rw [disc_twist, flag_two, add_zero]

example : phase (Split.covering Bool) _ K hK (true, false) = ((1 / 2 : ℝ) : T) ∧
    phase (Split.covering Bool) _ K hK (false, false) = 0 := by
  rw [twist_phase, phase_planar (Split.covering Bool) _ _ hu]
  change (0 : T) + ((1 / 2 : ℝ) : T) = _ ∧ (0 : T) + 0 = 0
  simp

-- An actual unit-discriminant model is ruled out on the real projective plane, not merely
-- an injective map of the whole sphere into the plane.
open scoped LinearAlgebra.Projectivization in
example (d : C(ℙ ℝ (EuclideanSpace ℝ (Fin 3)), T)) : ¬ ∃ H :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₜ Function.Pullback (⇑d) sq,
    ∀ v, (H v).fst = Projectivization.mk ℝ v.val (ne_zero_of_mem_sphere one_ne_zero v) :=
  ProjectivePlane.no_root_model d

end PlanarSeparatorTest
