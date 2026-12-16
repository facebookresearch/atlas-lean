/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Projectivization.Basic
import Mathlib.Tactic.Ring


/-! # The sign of the twistor form on projective twistor space

This module defines the two spinors of a twistor, its twistor form, and the positive, null,
and negative subsets of projective twistor space. For a nonzero twistor, membership in these
subsets is equivalent to the corresponding sign of the real part of its twistor form.
The proof uses multiplication by the positive squared norm of a nonzero change of representative.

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

open ComplexConjugate
open scoped LinearAlgebra.Projectivization

/-- The spinor `ω^A = (Z 0, Z 1)` of a twistor `Z = (ω^A, π_{A'}) ∈ ℂ⁴`. -/
def twistorOmega (Z : Fin 4 → ℂ) : Fin 2 → ℂ := ![Z 0, Z 1]

/-- The spinor `π_{A'} = (Z 2, Z 3)` of a twistor `Z = (ω^A, π_{A'}) ∈ ℂ⁴`. -/
def twistorPi (Z : Fin 4 → ℂ) : Fin 2 → ℂ := ![Z 2, Z 3]

/-- The twistor form `Σ(Z) = ω^A π̄_A + π_{A'} ω̄^{A'}`, where complex conjugation exchanges primed
and unprimed indices, so `π̄_A = conj (π_{A'})` and `ω̄^{A'} = conj (ω^A)` for `A = A'`. -/
def twistorForm (Z : Fin 4 → ℂ) : ℂ :=
  ∑ A : Fin 2, twistorOmega Z A * conj (twistorPi Z A) +
    ∑ A : Fin 2, twistorPi Z A * conj (twistorOmega Z A)

/-- `ℙ𝕋⁺ = {[Z] : Σ(Z) > 0}`, tested on the chosen representative of each point. -/
noncomputable def projTwistorPlus : Set (ℙ ℂ (Fin 4 → ℂ)) :=
  {p | 0 < (twistorForm p.rep).re}

/-- `ℙ𝕅 = {[Z] : Σ(Z) = 0}`, tested on the chosen representative of each point. -/
noncomputable def projTwistorNull : Set (ℙ ℂ (Fin 4 → ℂ)) :=
  {p | (twistorForm p.rep).re = 0}

/-- `ℙ𝕋⁻ = {[Z] : Σ(Z) < 0}`, tested on the chosen representative of each point. -/
noncomputable def projTwistorMinus : Set (ℙ ℂ (Fin 4 → ℂ)) :=
  {p | (twistorForm p.rep).re < 0}

private theorem twistorForm_smul_re (a : ℂ) (Z : Fin 4 → ℂ) :
    (twistorForm (a • Z)).re = Complex.normSq a * (twistorForm Z).re := by
  have h : twistorForm (a • Z) = (a * conj a) * twistorForm Z := by
    simp [twistorForm, twistorOmega, twistorPi, Fin.sum_univ_two, map_mul,
      Pi.smul_apply, smul_eq_mul]
    ring
  rw [h, Complex.mul_conj]
  simp

/-- **The sign of the twistor form on projective twistor space.** For every nonzero twistor `Z`,
the point `[Z]` of `ℙ𝕋` lies in `ℙ𝕋⁺`, `ℙ𝕅` or `ℙ𝕋⁻` exactly when the real part of `Σ(Z)` is
positive, zero or negative.

Sources: R. Penrose, *Twistor algebra*, Journal of Mathematical Physics 8 (1967), 345–366;
R. Penrose and W. Rindler, *Spinors and Space-Time, Volume 2: Spinor and Twistor Methods in
Space-Time Geometry*, Cambridge University Press, 1986, Chapter 6; S. A. Huggett and K. P. Tod,
*An Introduction to Twistor Theory*, 2nd edition, Cambridge University Press, 1994;
M. Atiyah, M. Dunajski and L. J. Mason, *Twistor theory at fifty: from contour integrals to
twistor strings*, Proceedings of the Royal Society A 473 (2017), 20170530, Section 2.1,
eq. (2.7) (the incidence relation); M. Dunajski, *Twistor theory and differential equations*,
Journal of Physics A 42 (2009), 404004, eq. (1.4). -/
public theorem mem_projTwistor_iff_twistorForm :
    ∀ (Z : Fin 4 → ℂ) (hZ : Z ≠ 0),
      (Projectivization.mk ℂ Z hZ ∈ projTwistorPlus ↔ 0 < (twistorForm Z).re) ∧
      (Projectivization.mk ℂ Z hZ ∈ projTwistorNull ↔ (twistorForm Z).re = 0) ∧
      (Projectivization.mk ℂ Z hZ ∈ projTwistorMinus ↔ (twistorForm Z).re < 0)
    := by
  intro Z hZ
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep ℂ Z hZ
  have ha_pos : 0 < Complex.normSq (a : ℂ) := Complex.normSq_pos.mpr a.ne_zero
  change (0 < (twistorForm (Projectivization.mk ℂ Z hZ).rep).re ↔ _) ∧
    ((twistorForm (Projectivization.mk ℂ Z hZ).rep).re = 0 ↔ _) ∧
    ((twistorForm (Projectivization.mk ℂ Z hZ).rep).re < 0 ↔ _)
  rw [← ha, Units.smul_def, twistorForm_smul_re]
  exact ⟨mul_pos_iff_of_pos_left ha_pos, mul_eq_zero.trans (by simp [ha_pos.ne']),
    by simpa using (mul_lt_mul_iff_right₀ ha_pos :
      Complex.normSq (a : ℂ) * (twistorForm Z).re < Complex.normSq (a : ℂ) * 0 ↔
        (twistorForm Z).re < 0)⟩

end WantedExt.Physics
