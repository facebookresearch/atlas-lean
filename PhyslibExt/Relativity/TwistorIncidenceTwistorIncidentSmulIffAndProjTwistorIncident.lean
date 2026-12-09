/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.Relativity.TwistorIncidenceMemProjTwistorIffTwistorForm

/-! # Incidence as a relation between points of `ℂ𝕄` and points of `ℙ𝕋`

This module defines incidence of a point `x` of complexified Minkowski space `ℂ𝕄` with a
twistor `Z` and with a point of projective twistor space `ℙ𝕋`, and proves incidence is
unchanged by `Z ↦ c • Z` for `c ≠ 0`, so `x` is incident with `[Z]` exactly when it is
incident with `Z`. The proof pushes the scaling through both spinors and cancels the nonzero
scalar; the projective case rewrites the chosen representative as a unit scaling.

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

open Matrix
open scoped LinearAlgebra.Projectivization

/-- A point `x = x^{AA'}` of complexified Minkowski space is incident with the twistor `Z` when
`ω^A = i x^{AA'} π_{A'}`. -/
def TwistorIncident (x : Matrix (Fin 2) (Fin 2) ℂ) (Z : Fin 4 → ℂ) : Prop :=
  twistorOmega Z = Complex.I • (x *ᵥ twistorPi Z)

/-- Incidence between a point `x` of complexified Minkowski space and a point `[Z]` of projective
twistor space, tested on the chosen representative. -/
noncomputable def ProjTwistorIncident (x : Matrix (Fin 2) (Fin 2) ℂ)
    (p : ℙ ℂ (Fin 4 → ℂ)) : Prop :=
  TwistorIncident x p.rep

private theorem twistorOmega_smul (c : ℂ) (Z : Fin 4 → ℂ) :
    twistorOmega (c • Z) = c • twistorOmega Z := by
  ext i
  fin_cases i <;> simp [twistorOmega, Pi.smul_apply, smul_eq_mul]

private theorem twistorPi_smul (c : ℂ) (Z : Fin 4 → ℂ) :
    twistorPi (c • Z) = c • twistorPi Z := by
  ext i
  fin_cases i <;> simp [twistorPi, Pi.smul_apply, smul_eq_mul]

private theorem twistorIncident_smul_aux (x : Matrix (Fin 2) (Fin 2) ℂ) (c : ℂ)
    (Z : Fin 4 → ℂ) (hc : c ≠ 0) :
    TwistorIncident x (c • Z) ↔ TwistorIncident x Z := by
  unfold TwistorIncident
  rw [twistorOmega_smul, twistorPi_smul, Matrix.mulVec_smul, smul_comm Complex.I c]
  exact (smul_right_injective (Fin 2 → ℂ) hc).eq_iff

/-- **Incidence is a relation between points of `ℂ𝕄` and points of `ℙ𝕋`.** The incidence
`ω^A = i x^{AA'} π_{A'}` of a point `x` of complexified Minkowski space with a twistor `Z` is
unchanged by `Z ↦ λ Z` for `λ ∈ ℂˣ`, and for every nonzero `Z`, `x` is incident with `[Z]` exactly
when it is incident with `Z`.

Sources: R. Penrose, *Twistor algebra*, Journal of Mathematical Physics 8 (1967), 345–366;
R. Penrose and W. Rindler, *Spinors and Space-Time, Volume 2: Spinor and Twistor Methods in
Space-Time Geometry*, Cambridge University Press, 1986, Chapter 6; S. A. Huggett and K. P. Tod,
*An Introduction to Twistor Theory*, 2nd edition, Cambridge University Press, 1994;
M. Atiyah, M. Dunajski and L. J. Mason, *Twistor theory at fifty: from contour integrals to
twistor strings*, Proceedings of the Royal Society A 473 (2017), 20170530, Section 2.1,
eq. (2.7) (the incidence relation); M. Dunajski, *Twistor theory and differential equations*,
Journal of Physics A 42 (2009), 404004, eq. (1.4). -/
public theorem twistorIncident_smul_iff_and_projTwistorIncident :
    (∀ (x : Matrix (Fin 2) (Fin 2) ℂ) (c : ℂ) (Z : Fin 4 → ℂ), c ≠ 0 →
      (TwistorIncident x (c • Z) ↔ TwistorIncident x Z)) ∧
    ∀ (x : Matrix (Fin 2) (Fin 2) ℂ) (Z : Fin 4 → ℂ) (hZ : Z ≠ 0),
      ProjTwistorIncident x (Projectivization.mk ℂ Z hZ) ↔ TwistorIncident x Z := by
  refine ⟨fun x c Z hc => twistorIncident_smul_aux x c Z hc, ?_⟩
  intro x Z hZ
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep ℂ Z hZ
  unfold ProjTwistorIncident
  rw [← ha, Units.smul_def]
  exact twistorIncident_smul_aux x _ Z a.ne_zero

end WantedExt.Physics
