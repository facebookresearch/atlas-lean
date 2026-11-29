/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Eigenspace.CommutingRationalEigenvalues
public import Mathlib.Analysis.Complex.Polynomial.Basic

-- An infinite commuting family of rational endomorphisms: all eigenvalues over `ℂ` lie in one
-- finite extension of `ℚ`.
example {V : Type*} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    (T : ℕ → Module.End ℚ V) (hT : ∀ i j, Commute (T i) (T j)) :
    ∃ K : IntermediateField ℚ ℂ, FiniteDimensional ℚ K ∧
      ∀ i (μ : ℂ), Module.End.HasEigenvalue ((T i).baseChange ℂ) μ → μ ∈ K :=
  Module.End.exists_finiteDimensional_intermediateField_hasEigenvalue_mem T hT

-- A complex root of the minimal polynomial of an element of a finite-dimensional commutative
-- `ℚ`-algebra is the value of a `ℚ`-algebra homomorphism into `ℂ`.
example {A : Type*} [CommRing A] [Algebra ℚ A] [FiniteDimensional ℚ A] (a : A) (μ : ℂ)
    (hμ : Polynomial.aeval μ (minpoly ℚ a) = 0) : ∃ χ : A →ₐ[ℚ] ℂ, χ a = μ :=
  minpoly.exists_algHom_apply_eq_of_aeval_eq_zero a hμ

-- An eigenvalue of the complexification is a root of the rational minimal polynomial.
example {V : Type*} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V] (T : Module.End ℚ V)
    (μ : ℂ) (hμ : Module.End.HasEigenvalue (T.baseChange ℂ) μ) :
    Polynomial.aeval μ (minpoly ℚ T) = 0 :=
  Module.End.aeval_minpoly_eq_zero_of_hasEigenvalue_baseChange T hμ
