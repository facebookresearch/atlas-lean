/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Bioinformatics.Motifs.PWMJaccard

/-! # Boundary and concrete checks for aligned threshold events -/

open Cslib.Bioinformatics.Motifs.PWM Cslib.Bioinformatics.Motifs.PWM.Alignment
open MeasureTheory Set

private noncomputable abbrev single (a : Fin 4) : Model where
  width := 1
  matrix := fun _ b => if b = a then 1 else 0
  threshold := 1
  inhabited := ⟨fun _ => a, by simp [score]⟩

private theorem single_words (a : Fin 4) : (single a).words = {u : Fin 1 → Fin 4 | u 0 = a} := by
  ext u
  change (1 : ℝ) ≤ (∑ i : Fin 1, if u i = a then 1 else 0) ↔ u 0 = a
  rw [Fin.sum_univ_one]
  by_cases h : u 0 = a <;> simp [h]

private theorem single_mass (B : Background) (a : Fin 4) :
    wordMass B.law (single a).words = (B.law a).toReal := by
  have h : (single a).words = {fun _ => a} := by
    rw [single_words]
    ext u
    change u 0 = a ↔ u = _
    constructor
    · intro hu
      funext i
      rw [Subsingleton.elim i 0]
      exact hu
    · rintro rfl
      rfl
  rw [h]
  simp [wordMass, bgLik, single]

private noncomputable def uniform : Background where
  law := PMF.ofFintype (fun _ => (4 : ENNReal)⁻¹) (by
    norm_num [ENNReal.mul_inv_cancel (by norm_num : (4 : ENNReal) ≠ 0) (by finiteness)])
  positive _ := by change (4 : ENNReal)⁻¹ ≠ 0; simp
  strand _ := rfl

-- A non-overlapping alignment of two singleton letters has distance 6/7, not 1.
example : dist ((single 0).event uniform) (alignment uniform (.r 1) ((single 1).event uniform)) =
    6 / 7 := by
  rw [disjoint_distance]
  · rw [single_mass, single_mass]
    norm_num [uniform, PMF.ofFintype_apply, ENNReal.toReal_inv]
  · apply Finset.disjoint_left.mpr
    intro z hz hz'
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hz
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hz'
    change (0 : ℤ) + i.val = z at hi
    change (1 : ℤ) + j.val = z at hj
    have : i.val < 1 := i.isLt
    have : j.val < 1 := j.isLt
    omega

-- Quotient equality is not equality of matrices or even equality of widths.
example (B : Background) : single 0 ≠ (single 0).pad 2 1 ∧
    distance B ((single 0).pad 2 1) (single 0) = 0 := by
  constructor
  · intro h
    have := congrArg Model.width h
    norm_num [single, Model.pad] at this
  · rw [distance, IsometryEquiv.orbitDist_eq_zero_iff _ (finite_distances _ _ _)]
    exact ⟨_, (single 0).event_pad B 2 1⟩

example (B : Background) (M : Model) : distance B M.reverseComplement M = 0 := by
  rw [distance, IsometryEquiv.orbitDist_eq_zero_iff _ (finite_distances _ _ _)]
  exact ⟨_, M.event_reverseComplement B⟩

-- Empty-width words have score zero. A positive threshold would accept no word, and is
-- excluded rather than assigning a value to the ratio 0/0.
example (W : Fin 0 → Fin 4 → ℝ) : ¬ ∃ u, 1 ≤ score W u := by simp [score]
example (p : PMF (Fin 4)) (W : Fin 0 → Fin 4 → ℝ) :
    wordMass p {x | (0 : ℝ) ≤ score W x} = 1 := by
  simp [wordMass, score, bgLik]
