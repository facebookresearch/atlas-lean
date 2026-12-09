/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.Relativity.TwistorIncidenceTwistorLineAtInfinityEqProjectiveLine
import Mathlib.Tactic.FinCases

/-! # Tests for the line at infinity of projective twistor space

These tests exercise membership and nonmembership for nonzero twistors, membership after
rescaling by `2`, and a two-dimensional subspace containing two linearly independent vectors
with vanishing `π` but excluding a vector with nonzero `π`.

Sources: R. Penrose, *Twistor algebra*, Journal of Mathematical Physics 8 (1967), 345–366;
R. Penrose and W. Rindler, *Spinors and Space-Time, Volume 2: Spinor and Twistor Methods in
Space-Time Geometry*, Cambridge University Press, 1986, Chapter 6; S. A. Huggett and K. P. Tod,
*An Introduction to Twistor Theory*, 2nd edition, Cambridge University Press, 1994;
M. Atiyah, M. Dunajski and L. J. Mason, *Twistor theory at fifty: from contour integrals to
twistor strings*, Proceedings of the Royal Society A 473 (2017), 20170530, Section 2.1,
eq. (2.7) (the incidence relation); M. Dunajski, *Twistor theory and differential equations*,
Journal of Physics A 42 (2009), 404004, eq. (1.4).
-/

namespace MathlibExtTest.Physics.TwistorIncidenceTwistorLineAtInfinityEqProjectiveLine

open WantedExt.Physics
open scoped LinearAlgebra.Projectivization

example :
    Projectivization.mk ℂ ![1, Complex.I, 0, 0]
      (by intro h; simpa using congr_fun h 0) ∈ twistorLineAtInfinity := by
  obtain ⟨_, _, _, hmem⟩ := twistorLineAtInfinity_eq_projective_line
  rw [hmem]
  ext i
  fin_cases i <;> rfl

example :
    Projectivization.mk ℂ ![1, Complex.I, 1, Complex.I]
      (by intro h; simpa using congr_fun h 0) ∉ twistorLineAtInfinity := by
  obtain ⟨_, _, _, hmem⟩ := twistorLineAtInfinity_eq_projective_line
  rw [hmem]
  intro h
  simpa [twistorPi] using congr_fun h 0

example :
    Projectivization.mk ℂ ((2 : ℂ) • ![1, Complex.I, 0, 0])
      (by intro h; simpa using congr_fun h 0) ∈ twistorLineAtInfinity := by
  obtain ⟨_, _, _, hmem⟩ := twistorLineAtInfinity_eq_projective_line
  rw [hmem]
  ext i
  fin_cases i <;> simp [twistorPi]

example :
    ∃ W : Submodule ℂ (Fin 4 → ℂ), Module.finrank ℂ W = 2 ∧
      ![1, Complex.I, 0, 0] ∈ W ∧ ![0, 1, 0, 0] ∈ W ∧
      ![1, Complex.I, 1, Complex.I] ∉ W := by
  obtain ⟨W, hdim, hW, _⟩ := twistorLineAtInfinity_eq_projective_line
  refine ⟨W, hdim, ?_, ?_, ?_⟩
  · rw [hW]
    ext i
    fin_cases i <;> rfl
  · rw [hW]
    ext i
    fin_cases i <;> rfl
  · rw [hW]
    intro h
    simpa [twistorPi] using congr_fun h 0

end MathlibExtTest.Physics.TwistorIncidenceTwistorLineAtInfinityEqProjectiveLine
