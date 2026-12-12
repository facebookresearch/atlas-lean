/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.MvPolynomial.HilbertSeriesRegularSequence

/-!
# Tests for Hilbert series of polynomial quotients cut down by linear forms
-/

@[expose] public section

open MvPolynomial Module

attribute [local instance] MvPolynomial.gradedAlgebra

/-! ### Counting monomials -/

-- There are `C(2 + 3 - 1, 3) = 4` monomials of degree `3` in two variables.
example : finrank ℚ (homogeneousSubmodule (Fin 2) ℚ 3) = 4 := by
  rw [finrank_homogeneousSubmodule, Finset.card_finsuppAntidiag_nat_eq_choose]
  rfl

-- The linear forms in three variables form a three-dimensional space.
example : finrank ℚ (homogeneousSubmodule (Fin 3) ℚ 1) = 3 :=
  finrank_homogeneousSubmodule_one

-- The zero ring `k[x] ⧸ (1)` has zero graded pieces.
example (m : ℕ) : finrank ℚ (gradedPiece (⊤ : Ideal (MvPolynomial (Fin 2) ℚ)) m) = 0 :=
  finrank_gradedPiece_top m

-- The polynomial ring in two variables has `m + 1` monomials of degree `m`.
example (m : ℕ) : finrank ℚ (gradedPiece (⊥ : Ideal (MvPolynomial (Fin 2) ℚ)) m) = m + 1 := by
  have h := finrank_gradedPiece_add_finrank_inf (⊥ : Ideal (MvPolynomial (Fin 2) ℚ)) m
  rw [Submodule.restrictScalars_bot, inf_bot_eq, finrank_bot, add_zero,
    finrank_homogeneousSubmodule, Finset.card_finsuppAntidiag_nat_eq_choose] at h
  rw [h]
  simp [add_comm 1 m, Nat.choose_succ_self_right]

/-! ### Power series identities -/

example : PowerSeries.coeff 2 ((1 - PowerSeries.X : PowerSeries ℤ) ^ 3) = 3 := by
  rw [PowerSeries.coeff_one_sub_X_pow]
  rfl

example : PowerSeries.coeff 4
    ((PowerSeries.X * PowerSeries.mk 1 : PowerSeries ℤ) ^ 3) = 3 := by
  rw [PowerSeries.coeff_succ_X_mul_mk_one_pow_succ]
  rfl

/-! ### Cutting down by a regular linear form -/

-- In one variable, `x₀` is regular on `k[x₀]`, and `k[x₀] ⧸ (x₀)` has Hilbert series
-- `(1 - t)` times that of `k[x₀]`.
example :
    hilbertSeries ((⊥ : Ideal (MvPolynomial (Fin 1) ℚ)) ⊔ Ideal.ofList [X 0]) =
      (1 - PowerSeries.X) * hilbertSeries (⊥ : Ideal (MvPolynomial (Fin 1) ℚ)) := by
  have h := hilbertSeries_sup_ofList (J := (⊥ : Ideal (MvPolynomial (Fin 1) ℚ)))
    (ℓ := [X 0]) (Ideal.IsHomogeneous.bot _) (by simpa using isHomogeneous_X ℚ 0)
    (fun i hi h hmem => by
      obtain rfl : i = 0 := by simpa using hi
      simp_all [X_ne_zero])
  simpa using h

-- With `n = 1` variable and `r = 1` regular form, the bound `C(n - r + j - 1, j)` is
-- `C(j - 1, j) = 0` for `j ≥ 1`: `k[x₀] ⧸ (x₀) = k` vanishes in positive degrees.
example (j : ℕ) :
    finrank ℚ (gradedPiece ((⊥ : Ideal (MvPolynomial (Fin 1) ℚ)) ⊔ Ideal.ofList [X 0])
      (j + 1)) = 0 := by
  have h := finrank_gradedPiece_sup_ofList_le (J := (⊥ : Ideal (MvPolynomial (Fin 1) ℚ)))
    (ℓ := [X 0]) (by simpa using isHomogeneous_X ℚ 0) (fun i hi h hmem => by
      obtain rfl : i = 0 := by simpa using hi
      simp_all [X_ne_zero]) (j + 1)
  simpa [Nat.choose_eq_zero_of_lt] using h

-- Laurent coefficients: at a natural exponent vector they are coefficients, and every vector with
-- a negative entry gets `0`.
example : laurentCoeff (fun v => ((Finsupp.single 0 1 : Fin 2 →₀ ℕ) v : ℤ))
    (X 0 : MvPolynomial (Fin 2) ℚ) = 1 := by
  rw [laurentCoeff_natCast]
  simp [coeff_X]

example (p : MvPolynomial (Fin 2) ℚ) : laurentCoeff ![-1, 2] p = 0 :=
  laurentCoeff_of_not_nonneg (fun h => by simpa using h 0) p

-- Equal kernels give images of equal dimension.
example (p : Submodule ℚ (Fin 2 → ℚ)) (f : (Fin 2 → ℚ) →ₗ[ℚ] ℚ) :
    finrank ℚ (p.map f) = finrank ℚ (p.map (2 • f)) :=
  Submodule.finrank_map_eq_of_ker_eq p f (2 • f) (by
    ext x
    simp)
