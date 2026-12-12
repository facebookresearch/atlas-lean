/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! # Formal matrix resolvents

The variable `X` records length. The inverse is in matrices over formal power
series, and its existence needs neither a norm bound nor a coefficient field.

Source: Flajolet and Sedgewick, <https://ac.cs.princeton.edu/home/AC.pdf>,
§V.5.1, Proposition V.6(i), pp. 337–338.
-/

@[expose] public section

open scoped BigOperators
open PowerSeries

namespace MetaMathlibExt.WalkSeries

variable {S R : Type*} [Fintype S] [DecidableEq S]

/-- The matrix `I − XA`, with constant entries embedded as power series.

Source: Flajolet and Sedgewick, <https://ac.cs.princeton.edu/home/AC.pdf>,
§V.5.1, Proposition V.6(i), Eq. (80). -/
noncomputable def kernel [CommRing R] (A : Matrix S S R) : Matrix S S (PowerSeries R) :=
  1 - (X : PowerSeries R) • A.map C

/-- The formal series whose degree-`n` matrix coefficient is `Aⁿ`.

Source: Pemantle, Wilson and Melczer,
<https://acsvproject.com/PemantleWilsonMelczer23.pdf#page=410>, §12.4, p. 410. -/
def powers [Semiring R] (A : Matrix S S R) : Matrix S S (PowerSeries R) :=
  fun i j => PowerSeries.mk fun n => (A ^ n) i j

/-- Coefficients of the formal sum of matrix powers, including the identity
matrix in degree zero.

Source: Flajolet and Sedgewick, <https://ac.cs.princeton.edu/home/AC.pdf>,
§V.5.1, Eqs. (79)–(80). -/
theorem coeff_powers [Semiring R] (A : Matrix S S R) (n : ℕ) (i j : S) :
    coeff n (powers A i j) = (A ^ n) i j := coeff_mk _ _

variable [CommRing R]

private theorem coeff_constMatrix_mul_powers (A : Matrix S S R) (n : ℕ) (i j : S) :
    coeff n ((A.map C * powers A) i j) = (A ^ (n + 1)) i j := by
  rw [Matrix.mul_apply, map_sum, pow_succ', Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro k _
  change coeff n (C (A i k) * powers A k j) = A i k * (A ^ n) k j
  rw [coeff_C_mul, coeff_powers]

/-- The formal power sum is a right inverse of `I − XA`. Every positive
length coefficient cancels with the preceding term multiplied by `XA`.

Derived here coefficientwise, so no analytic convergence is used.

Source: Flajolet and Sedgewick, <https://ac.cs.princeton.edu/home/AC.pdf>,
§V.5.1, Proposition V.6(i), proof. -/
theorem kernel_mul_powers (A : Matrix S S R) : kernel A * powers A = 1 := by
  rw [kernel, sub_mul, one_mul, Matrix.smul_mul]
  apply Matrix.ext
  intro i j
  apply PowerSeries.ext
  intro n
  change coeff n (powers A i j - X * ((A.map C * powers A) i j)) =
    coeff n ((1 : Matrix S S (PowerSeries R)) i j)
  rw [map_sub]
  cases n with
  | zero =>
    simp only [coeff_powers, pow_zero, coeff_zero_X_mul, sub_zero]
    by_cases h : i = j <;> simp [Matrix.one_apply, h]
  | succ n =>
    rw [coeff_succ_X_mul, coeff_constMatrix_mul_powers, coeff_powers, sub_self]
    by_cases h : i = j <;> simp [Matrix.one_apply, h]

/-- The formal walk-length power sum is the ordinary nonsingular matrix
inverse over the power-series ring. The right-inverse identity guarantees
that the totalized nonsingular inverse is used on an invertible matrix.

Source: Flajolet and Sedgewick, <https://ac.cs.princeton.edu/home/AC.pdf>,
§V.5.1, Proposition V.6(i), Eq. (80). -/
theorem powers_eq_inv (A : Matrix S S R) : powers A = (kernel A)⁻¹ :=
  (Matrix.inv_eq_right_inv (kernel_mul_powers A)).symm

/-- The formal walk-length power sum also inverts `I − XA` on the left.

Derived here from the matrix inverse law over a commutative coefficient ring.

Source: Flajolet and Sedgewick, <https://ac.cs.princeton.edu/home/AC.pdf>,
§V.5.1, Proposition V.6(i), Eq. (80). -/
theorem powers_mul_kernel (A : Matrix S S R) : powers A * kernel A = 1 := by
  rw [powers_eq_inv]
  exact Matrix.nonsing_inv_mul _ (Matrix.isUnit_det_of_right_inverse (kernel_mul_powers A))

/-- The determinant of `I − XA` has constant coefficient one. In particular
it is a unit even when the coefficient ring is not a field.

Source: Flajolet and Sedgewick, <https://ac.cs.princeton.edu/home/AC.pdf>,
§V.5.1, Proposition V.6(i), proof, pp. 337–338. -/
theorem constantCoeff_det_kernel (A : Matrix S S R) :
    constantCoeff (kernel A).det = 1 := by
  have h : (kernel A).map (constantCoeff (R := R)) = 1 := by
    ext i j
    change constantCoeff ((1 : Matrix S S (PowerSeries R)) i j - X * C (A i j)) = _
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  rw [RingHom.map_det]
  change ((kernel A).map (constantCoeff (R := R))).det = 1
  rw [h, Matrix.det_one]

/-- The adjugate quotient, interpreted by inverting the scalar series whose
constant coefficient is one. This formula does not invert any mark or
matrix entry by scalar division in the coefficient ring.

Source: Flajolet and Sedgewick, <https://ac.cs.princeton.edu/home/AC.pdf>,
§V.5.1, Proposition V.6(i), Eq. (80) and proof. -/
theorem powers_eq_adjugate (A : Matrix S S R) :
    powers A = invOfUnit (kernel A).det 1 • (kernel A).adjugate := by
  let D := (kernel A).det
  let d : (PowerSeries R)ˣ := ⟨D, invOfUnit D 1,
    mul_invOfUnit D 1 (constantCoeff_det_kernel A),
    invOfUnit_mul D 1 (constantCoeff_det_kernel A)⟩
  rw [powers_eq_inv, Matrix.inv_def]
  change Ring.inverse (↑d : PowerSeries R) • _ = (↑d⁻¹ : PowerSeries R) • _
  rw [Ring.inverse_unit]

end MetaMathlibExt.WalkSeries
