/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.Relativity.TwistorIncidenceMemProjTwistorIffTwistorForm
import Mathlib.Tactic.FinCases


/-! # The line at infinity of projective twistor space

This module defines the line at infinity by the vanishing of the spinor `π` and proves that
its vectors form a two-dimensional complex subspace. The proof identifies that subspace with
`Fin 2 → ℂ` and transfers vanishing of `π` across a nonzero change of projective representative.

Sources: R. Penrose, *Twistor algebra*, Journal of Mathematical Physics 8 (1967), 345–366;
R. Penrose and W. Rindler, *Spinors and Space-Time, Volume 2: Spinor and Twistor Methods in
Space-Time Geometry*, Cambridge University Press, 1986, Chapter 6; S. A. Huggett and K. P. Tod,
*An Introduction to Twistor Theory*, 2nd edition, Cambridge University Press, 1994;
M. Atiyah, M. Dunajski and L. J. Mason, *Twistor theory at fifty: from contour integrals to
twistor strings*, Proceedings of the Royal Society A 473 (2017), 20170530, Section 2.1,
eq. (2.7) (the incidence relation); M. Dunajski, *Twistor theory and differential equations*,
Journal of Physics A 42 (2009), 404004, eq. (1.4).
-/

@[expose] public section

namespace WantedExt.Physics

open scoped LinearAlgebra.Projectivization

/-- The line at infinity `I = {[Z] : π_{A'} = 0}`, tested on the chosen representative. -/
noncomputable def twistorLineAtInfinity : Set (ℙ ℂ (Fin 4 → ℂ)) :=
  {p | twistorPi p.rep = 0}

private def infinityEmbedding : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 4 → ℂ) where
  toFun ω := ![ω 0, ω 1, 0, 0]
  map_add' ω η := by
    ext i
    fin_cases i <;> simp
  map_smul' c ω := by
    ext i
    fin_cases i <;> simp

/-- **The line at infinity of projective twistor space.** The twistors with `π_{A'} = 0` form a
two-dimensional subspace `W` of `𝕋`, and for every nonzero twistor `Z`, `[Z]` lies on the line at
infinity `I` exactly when `π_{A'} = 0`.

Source: R. Penrose, *Twistor algebra*, Journal of Mathematical Physics 8 (1967), 345–366.

Source: R. Penrose and W. Rindler, *Spinors and Space-Time, Volume 2: Spinor and Twistor Methods in
Space-Time Geometry*, Cambridge University Press, 1986, Chapter 6.

Source: S. A. Huggett and K. P. Tod, *An Introduction to Twistor Theory*, 2nd edition,
Cambridge University Press, 1994.

Source: M. Atiyah, M. Dunajski and L. J. Mason, *Twistor theory at fifty: from contour integrals to
twistor strings*, Proceedings of the Royal Society A 473 (2017), 20170530, Section 2.1,
eq. (2.7) (the incidence relation).

Source: M. Dunajski, *Twistor theory and differential equations*, Journal of Physics A 42 (2009),
404004, eq. (1.4). -/
public theorem twistorLineAtInfinity_eq_projective_line :
    ∃ W : Submodule ℂ (Fin 4 → ℂ), Module.finrank ℂ W = 2 ∧
      (∀ Z : Fin 4 → ℂ, Z ∈ W ↔ twistorPi Z = 0) ∧
      ∀ (Z : Fin 4 → ℂ) (hZ : Z ≠ 0),
        Projectivization.mk ℂ Z hZ ∈ twistorLineAtInfinity ↔ twistorPi Z = 0
    := by
  have hinj : Function.Injective infinityEmbedding := by
    intro ω η h
    ext i
    fin_cases i
    · exact congr_fun h 0
    · exact congr_fun h 1
  refine ⟨LinearMap.range infinityEmbedding, ?_, ?_, ?_⟩
  · rw [LinearMap.finrank_range_of_inj hinj]
    exact Module.finrank_fin_fun ℂ
  · intro Z
    constructor
    · rintro ⟨ω, rfl⟩
      ext i
      fin_cases i <;> rfl
    · intro h
      have h2 : Z 2 = 0 := congr_fun h 0
      have h3 : Z 3 = 0 := congr_fun h 1
      refine ⟨![Z 0, Z 1], ?_⟩
      ext i
      fin_cases i <;> simp [infinityEmbedding, h2, h3]
  · intro Z hZ
    obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep ℂ Z hZ
    have hpi : twistorPi ((a : ℂ) • Z) = (a : ℂ) • twistorPi Z := by
      ext i
      fin_cases i <;> rfl
    change twistorPi (Projectivization.mk ℂ Z hZ).rep = 0 ↔ twistorPi Z = 0
    rw [← ha, Units.smul_def, hpi]
    simp [a.ne_zero]

end WantedExt.Physics
