/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Homotopy.GroupBasepointTracks
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.GroupTheory.Perm.Basic

/-! # Exact traces and noncommutative marked coordinates -/

noncomputable section

open ContinuousMap ContinuousMap.MarkedGroup Set
open scoped unitInterval

namespace MarkedGroupTest

private abbrev S₃ := Equiv.Perm (Fin 3)
local instance : TopologicalSpace S₃ := ⊥
local instance : DiscreteTopology S₃ := ⟨rfl⟩
private def s : S₃ := Equiv.swap 0 1
private def u : S₃ := Equiv.swap 1 2
private def first : C(Bool, S₃) := const _ s
private def second : C(Bool, S₃) := ⟨fun b => if b then u else 1, continuous_of_discreteTopology⟩

-- At false the first function is a noncentral transposition. Multiplying residuals
-- componentwise gives u, while the actual residual at true is its conjugate, (0 2).
example : (normalized false (first * second)).val true = Equiv.swap 0 2 ∧
    (normalized false (first * second)).val true ≠
      (normalized false first).val true * (normalized false second).val true := by
  rw [(coordinates_mul false first second).1 true]
  simp only [normalized_apply]; change s * s⁻¹ * (s * (u * 1⁻¹) * s⁻¹) = Equiv.swap 0 2 ∧ _
  constructor <;> decide

-- The normalized maps of two distinct constants agree. The missing component of S₃
-- really prevents a free homotopy: the basepoint track would join two discrete values.
example : (normalized false first).val = (normalized false (const Bool u)).val ∧
    ¬ first.Homotopic (const Bool u) := by
  constructor
  · ext b; simp [first]
  · intro H; obtain ⟨p⟩ := ((homotopic_iff_normalized false).mp H).1
    have h := isPreconnected_range p.continuous
    have h' : p 0 = p 1 := h.subsingleton (mem_range_self 0) (mem_range_self 1)
    rw [p.source, p.target] at h'; exact (by decide : s ≠ u) h'

private def turn : Path (1 : Circle) 1 where
  toFun t := Circle.exp (2 * Real.pi * (t : ℝ))
  continuous_toFun := Circle.exp.continuous.comp (continuous_const.mul continuous_subtype_val)
  source' := by simp
  target' := by simp

private def half : I := ⟨1 / 2, by constructor <;> norm_num⟩
private abbrev project : C(ℚ × Circle, Circle) := ContinuousMap.snd
private abbrev mark : ℚ × Circle := (0, 1)

-- On a non-locally-compact source, replace the stationary trace of a nonconstant
-- projection by a full positive circle turn. The correction moves the unmarked
-- point too: halfway through, its original value -1 has become +1.
example : let K := withTrack mark (Homotopy.refl project) turn
    K.evalAt mark = turn ∧ K (half, (7, -1)) = 1 ∧
    withTrack mark K (Path.refl 1) = Homotopy.refl project := by
  intro K; refine ⟨(withTrack_spec mark (Homotopy.refl project) turn).1, ?_, ?_⟩
  · have mid : turn half = -1 := by
      apply Circle.ext; change (Circle.exp (2 * Real.pi * (1 / 2)) : ℂ) = -1
      rw [show 2 * Real.pi * (1 / 2) = Real.pi by ring, Circle.coe_exp]
      exact Complex.exp_pi_mul_I
    refine (withTrack_apply mark (Homotopy.refl project) turn half (7, -1)).trans ?_
    change (-1 : Circle) * 1⁻¹ * turn half = 1; simp [mid]
  · exact (withTrack_overwrite mark (Homotopy.refl project) turn (Path.refl 1)).trans
      (withTrack_evalAt mark (Homotopy.refl project))

-- Different endpoint maps on the same domain: at (1,1) the last map is not 1.
-- They still induce the same homotopy-group maps at (0,1) in every cubical degree.
private def tilted : C(ℚ × Circle, Circle) where
  toFun p := p.2 * Circle.exp (Real.pi * (p.1 : ℝ))
  continuous_toFun := continuous_snd.mul (Circle.exp.continuous.comp
    (continuous_const.mul (Rat.continuous_coe_real.comp continuous_fst)))

private def tiltHomotopy : project.Homotopy tilted where
  toFun p := p.2.2 * Circle.exp ((p.1 : ℝ) * (Real.pi * (p.2.1 : ℝ)))
  continuous_toFun := continuous_snd.snd.mul (Circle.exp.continuous.comp
    (continuous_fst.subtype_val.mul (continuous_const.mul
      (Rat.continuous_coe_real.comp continuous_snd.fst))))
  map_zero_left x := by simp [project]
  map_one_left x := by simp [tilted]

example (N : Type*) : let h : tilted mark = 1 := by simp [tilted, mark]
    project ≠ tilted ∧ project.HomotopicRel tilted {mark} ∧
    HomotopyGroup.mapOfEq (N := N) project (x := mark) (y := 1) rfl =
      HomotopyGroup.mapOfEq tilted h := by
  intro h; refine ⟨?_, (homotopicRel_iff mark h.symm).2 ⟨tiltHomotopy⟩,
    induced_eq mark rfl h ⟨tiltHomotopy⟩⟩
  intro e; apply Circle.exp_pi_ne_one
  simpa [project, tilted] using (DFunLike.congr_fun e ((1 : ℚ), (1 : Circle))).symm

end MarkedGroupTest
