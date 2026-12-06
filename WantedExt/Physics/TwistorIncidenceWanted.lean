/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Complex.BigOperators
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Projectivization.Basic

/-! # Twistor space and the incidence relation

Twistor space is `𝕋 = ℂ⁴ = Fin 4 → ℂ`, a twistor `Z` being written `Z = (ω^A, π_{A'})` with
`ω = (Z 0, Z 1)` and `π = (Z 2, Z 3)`. Complexified Minkowski space `ℂ𝕄` is the space of complex
`2 × 2` matrices `x^{AA'}`, and projective twistor space is `ℙ𝕋 = ℙ ℂ (Fin 4 → ℂ) ≅ ℂℙ³`.
-/

@[expose] public section

namespace WantedExt.Physics

open Matrix ComplexConjugate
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

/-- A point `x = x^{AA'}` of complexified Minkowski space is incident with the twistor `Z` when
`ω^A = i x^{AA'} π_{A'}`. -/
def TwistorIncident (x : Matrix (Fin 2) (Fin 2) ℂ) (Z : Fin 4 → ℂ) : Prop :=
  twistorOmega Z = Complex.I • (x *ᵥ twistorPi Z)

/-- `ℙ𝕋⁺ = {[Z] : Σ(Z) > 0}`, tested on the chosen representative of each point. -/
noncomputable def projTwistorPlus : Set (ℙ ℂ (Fin 4 → ℂ)) :=
  {p | 0 < (twistorForm p.rep).re}

/-- `ℙ𝕅 = {[Z] : Σ(Z) = 0}`, tested on the chosen representative of each point. -/
noncomputable def projTwistorNull : Set (ℙ ℂ (Fin 4 → ℂ)) :=
  {p | (twistorForm p.rep).re = 0}

/-- `ℙ𝕋⁻ = {[Z] : Σ(Z) < 0}`, tested on the chosen representative of each point. -/
noncomputable def projTwistorMinus : Set (ℙ ℂ (Fin 4 → ℂ)) :=
  {p | (twistorForm p.rep).re < 0}

/-- The line at infinity `I = {[Z] : π_{A'} = 0}`, tested on the chosen representative. -/
noncomputable def twistorLineAtInfinity : Set (ℙ ℂ (Fin 4 → ℂ)) :=
  {p | twistorPi p.rep = 0}

/-- Incidence between a point `x` of complexified Minkowski space and a point `[Z]` of projective
twistor space, tested on the chosen representative. -/
noncomputable def ProjTwistorIncident (x : Matrix (Fin 2) (Fin 2) ℂ)
    (p : ℙ ℂ (Fin 4 → ℂ)) : Prop :=
  TwistorIncident x p.rep

/-- **The twistor form is a real Hermitian form of signature `(2, 2)` and bidegree `(1, 1)`.**
On twistor space `𝕋 = ℂ⁴`, with `Z = (ω^A, π_{A'})` and `Σ(Z) = ω^A π̄_A + π_{A'} ω̄^{A'}`:
`Σ(Z)` is real and `Σ(Z) = 2 Re(ω^A π̄_A)`; `Σ(Z) = Z^† H Z` for a Hermitian matrix `H` that is
congruent, `S^† H S = diag(1, 1, -1, -1)` with `S` invertible, to the standard form of signature
`(2, 2)`; and `Σ(λ Z) = λ λ̄ Σ(Z)` for `λ ∈ ℂ`.

Sources: R. Penrose, *Twistor algebra*, Journal of Mathematical Physics 8 (1967), 345–366;
R. Penrose and W. Rindler, *Spinors and Space-Time, Volume 2: Spinor and Twistor Methods in
Space-Time Geometry*, Cambridge University Press, 1986, Chapter 6; S. A. Huggett and K. P. Tod,
*An Introduction to Twistor Theory*, 2nd edition, Cambridge University Press, 1994;
M. Atiyah, M. Dunajski and L. J. Mason, *Twistor theory at fifty: from contour integrals to
twistor strings*, Proceedings of the Royal Society A 473 (2017), 20170530, Section 2.1,
eq. (2.7) (the incidence relation); M. Dunajski, *Twistor theory and differential equations*,
Journal of Physics A 42 (2009), 404004, eq. (1.4). -/
public theorem_wanted twistorForm_real_hermitian_bidegree :
    (∀ Z : Fin 4 → ℂ, (twistorForm Z).im = 0 ∧
      twistorForm Z = ((2 * (∑ A : Fin 2, twistorOmega Z A * conj (twistorPi Z A)).re : ℝ) : ℂ)) ∧
    (∃ H : Matrix (Fin 4) (Fin 4) ℂ, H.IsHermitian ∧
      (∀ Z : Fin 4 → ℂ, twistorForm Z = star Z ⬝ᵥ (H *ᵥ Z)) ∧
      ∃ S : Matrix (Fin 4) (Fin 4) ℂ, IsUnit S ∧ Sᴴ * H * S = diagonal ![1, 1, -1, -1]) ∧
    ∀ (c : ℂ) (Z : Fin 4 → ℂ), twistorForm (c • Z) = c * conj c * twistorForm Z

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
public theorem_wanted mem_projTwistor_iff_twistorForm :
    ∀ (Z : Fin 4 → ℂ) (hZ : Z ≠ 0),
      (Projectivization.mk ℂ Z hZ ∈ projTwistorPlus ↔ 0 < (twistorForm Z).re) ∧
      (Projectivization.mk ℂ Z hZ ∈ projTwistorNull ↔ (twistorForm Z).re = 0) ∧
      (Projectivization.mk ℂ Z hZ ∈ projTwistorMinus ↔ (twistorForm Z).re < 0)

/-- **The line at infinity of projective twistor space.** The twistors with `π_{A'} = 0` form a
two-dimensional subspace `W` of `𝕋`, and for every nonzero twistor `Z`, `[Z]` lies on the line at
infinity `I` exactly when `π_{A'} = 0`.

Sources: R. Penrose, *Twistor algebra*, Journal of Mathematical Physics 8 (1967), 345–366;
R. Penrose and W. Rindler, *Spinors and Space-Time, Volume 2: Spinor and Twistor Methods in
Space-Time Geometry*, Cambridge University Press, 1986, Chapter 6; S. A. Huggett and K. P. Tod,
*An Introduction to Twistor Theory*, 2nd edition, Cambridge University Press, 1994;
M. Atiyah, M. Dunajski and L. J. Mason, *Twistor theory at fifty: from contour integrals to
twistor strings*, Proceedings of the Royal Society A 473 (2017), 20170530, Section 2.1,
eq. (2.7) (the incidence relation); M. Dunajski, *Twistor theory and differential equations*,
Journal of Physics A 42 (2009), 404004, eq. (1.4). -/
public theorem_wanted twistorLineAtInfinity_eq_projective_line :
    ∃ W : Submodule ℂ (Fin 4 → ℂ), Module.finrank ℂ W = 2 ∧
      (∀ Z : Fin 4 → ℂ, Z ∈ W ↔ twistorPi Z = 0) ∧
      ∀ (Z : Fin 4 → ℂ) (hZ : Z ≠ 0),
        Projectivization.mk ℂ Z hZ ∈ twistorLineAtInfinity ↔ twistorPi Z = 0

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
public theorem_wanted twistorIncident_smul_iff_and_projTwistorIncident :
    (∀ (x : Matrix (Fin 2) (Fin 2) ℂ) (c : ℂ) (Z : Fin 4 → ℂ), c ≠ 0 →
      (TwistorIncident x (c • Z) ↔ TwistorIncident x Z)) ∧
    ∀ (x : Matrix (Fin 2) (Fin 2) ℂ) (Z : Fin 4 → ℂ) (hZ : Z ≠ 0),
      ProjTwistorIncident x (Projectivization.mk ℂ Z hZ) ↔ TwistorIncident x Z

/-- **Hermitian parametrisation of real Minkowski space.** With
`x^{AA'} = (1 / √2) !![t + z, x + i y; x - i y, t - z]`, this matrix is Hermitian, every
Hermitian matrix (point of real Minkowski space `𝕄`) arises from exactly one `(t, x, y, z)`, and
`2 det (x^{AA'}) = t² - x² - y² - z²`.

Sources: R. Penrose, *Twistor algebra*, Journal of Mathematical Physics 8 (1967), 345–366;
R. Penrose and W. Rindler, *Spinors and Space-Time, Volume 2: Spinor and Twistor Methods in
Space-Time Geometry*, Cambridge University Press, 1986, Chapter 6; S. A. Huggett and K. P. Tod,
*An Introduction to Twistor Theory*, 2nd edition, Cambridge University Press, 1994;
M. Atiyah, M. Dunajski and L. J. Mason, *Twistor theory at fifty: from contour integrals to
twistor strings*, Proceedings of the Royal Society A 473 (2017), 20170530, Section 2.1,
eq. (2.7) (the incidence relation); M. Dunajski, *Twistor theory and differential equations*,
Journal of Physics A 42 (2009), 404004, eq. (1.4). -/
public theorem_wanted minkowski_hermitian_parametrisation :
    let μ : ℝ → ℝ → ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun t x y z =>
      ((Real.sqrt 2 : ℂ))⁻¹ • !![(t : ℂ) + z, x + y * Complex.I; x - y * Complex.I, t - z]
    (∀ t x y z : ℝ, (μ t x y z).IsHermitian ∧
      2 * (μ t x y z).det = ((t ^ 2 - x ^ 2 - y ^ 2 - z ^ 2 : ℝ) : ℂ)) ∧
    ∀ X : Matrix (Fin 2) (Fin 2) ℂ, X.IsHermitian →
      ∃! v : ℝ × ℝ × ℝ × ℝ, X = μ v.1 v.2.1 v.2.2.1 v.2.2.2

end WantedExt.Physics
