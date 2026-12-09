/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.Relativity.TwistorIncidenceMinkowskiHermitianParametrisation
import Mathlib.Tactic.NormNum

/-!
# Tests for the Hermitian parametrisation of real Minkowski space

At the non-degenerate parameters `(t, x, y, z) = (1, 2, 3, 4)`, the matrix is Hermitian with
`2 det = -28`, and these parameters are the unique ones giving that matrix.

Sources: R. Penrose, *Twistor algebra*, Journal of Mathematical Physics 8 (1967), 345–366;
R. Penrose and W. Rindler, *Spinors and Space-Time, Volume 2: Spinor and Twistor Methods in
Space-Time Geometry*, Cambridge University Press, 1986, Chapter 6; S. A. Huggett and K. P. Tod,
*An Introduction to Twistor Theory*, 2nd edition, Cambridge University Press, 1994;
M. Atiyah, M. Dunajski and L. J. Mason, *Twistor theory at fifty: from contour integrals to
twistor strings*, Proceedings of the Royal Society A 473 (2017), 20170530, Section 2.1,
eq. (2.7) (the incidence relation); M. Dunajski, *Twistor theory and differential equations*,
Journal of Physics A 42 (2009), 404004, eq. (1.4).
-/

namespace MathlibExtTest.Physics.TwistorIncidenceMinkowskiHermitianParametrisation

/-- The parametrisation at `(t, x, y, z) = (1, 2, 3, 4)`. -/
private noncomputable def testMatrix : Matrix (Fin 2) (Fin 2) ℂ :=
  ((Real.sqrt 2 : ℂ))⁻¹ •
    !![((1 : ℝ) : ℂ) + ((4 : ℝ) : ℂ),
      ((2 : ℝ) : ℂ) + ((3 : ℝ) : ℂ) * Complex.I;
      ((2 : ℝ) : ℂ) - ((3 : ℝ) : ℂ) * Complex.I,
      ((1 : ℝ) : ℂ) - ((4 : ℝ) : ℂ)]

/-- The forward direction of the parametrisation theorem, without the local notation. -/
private theorem forward (t x y z : ℝ) :
    ((((Real.sqrt 2 : ℝ) : ℂ))⁻¹ •
      (!![(t : ℂ) + z, x + y * Complex.I; x - y * Complex.I, t - z] :
        Matrix (Fin 2) (Fin 2) ℂ)).IsHermitian ∧
    2 * (((((Real.sqrt 2 : ℝ) : ℂ))⁻¹ •
      (!![(t : ℂ) + z, x + y * Complex.I; x - y * Complex.I, t - z] :
        Matrix (Fin 2) (Fin 2) ℂ))).det
      = ((t ^ 2 - x ^ 2 - y ^ 2 - z ^ 2 : ℝ) : ℂ) := by
  obtain ⟨hfwd, -⟩ := MathlibExt.Physics.minkowski_hermitian_parametrisation
  exact hfwd t x y z

/-- The test matrix is Hermitian. -/
private theorem test_hermitian : testMatrix.IsHermitian :=
  (forward 1 2 3 4).1

/-- Twice the determinant of the test matrix is `-28`. -/
private theorem test_det : 2 * testMatrix.det = (-28 : ℂ) := by
  have h2 := (forward 1 2 3 4).2
  have heval : (((1 : ℝ) ^ 2 - 2 ^ 2 - 3 ^ 2 - 4 ^ 2 : ℝ) : ℂ) = -28 := by
    norm_num
  rw [heval] at h2
  exact h2

/-- The parameters `(1, 2, 3, 4)` are the unique ones giving the test matrix. -/
private theorem test_unique (v : ℝ × ℝ × ℝ × ℝ)
    (hv : testMatrix = ((((Real.sqrt 2 : ℝ) : ℂ))⁻¹ •
      (!![(v.1 : ℂ) + v.2.2.2, v.2.1 + v.2.2.1 * Complex.I;
        v.2.1 - v.2.2.1 * Complex.I, v.1 - v.2.2.2] :
        Matrix (Fin 2) (Fin 2) ℂ))) :
    v = (1, 2, 3, 4) := by
  obtain ⟨-, hexists⟩ := MathlibExt.Physics.minkowski_hermitian_parametrisation
  have hex := hexists testMatrix test_hermitian
  apply ExistsUnique.unique hex
  · exact hv
  · rfl

end MathlibExtTest.Physics.TwistorIncidenceMinkowskiHermitianParametrisation
