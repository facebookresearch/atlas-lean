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
public import PhyslibExt.Relativity.TwistorIncidenceMemProjTwistorIffTwistorForm
public import PhyslibExt.Relativity.TwistorIncidenceMinkowskiHermitianParametrisation
public import PhyslibExt.Relativity.TwistorIncidenceTwistorIncidentSmulIffAndProjTwistorIncident
public import PhyslibExt.Relativity.TwistorIncidenceTwistorLineAtInfinityEqProjectiveLine

/-! # Twistor space and the incidence relation

Twistor space is `𝕋 = ℂ⁴ = Fin 4 → ℂ`, a twistor `Z` being written `Z = (ω^A, π_{A'})` with
`ω = (Z 0, Z 1)` and `π = (Z 2, Z 3)`. Complexified Minkowski space `ℂ𝕄` is the space of complex
`2 × 2` matrices `x^{AA'}`, and projective twistor space is `ℙ𝕋 = ℙ ℂ (Fin 4 → ℂ) ≅ ℂℙ³`.
-/

@[expose] public section

namespace WantedExt.Physics

open Matrix ComplexConjugate
open scoped LinearAlgebra.Projectivization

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

end WantedExt.Physics
