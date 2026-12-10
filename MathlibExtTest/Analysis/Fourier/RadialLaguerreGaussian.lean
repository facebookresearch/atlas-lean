/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Fourier.RadialLaguerreGaussian

open scoped SchwartzMap FourierTransform
open Polynomial FourierTransform
open MathlibExt.Analysis.Fourier.RadialLaguerreGaussian

noncomputable section

-- The first two Laguerre profiles are `L_0 = 1` and `L_1^{(δ-1)}(2u) = δ - 2u`.
example (δ : ℂ) : laguerreProfile δ 0 = 1 := by
  simp [laguerreProfile, lagCoeff]

example (δ : ℂ) : laguerreProfile δ 1 = C δ - C 2 * X := by
  simp [laguerreProfile, lagCoeff, Finset.sum_range_succ]
  ring

-- In `ℝ⁴` the Gaussian is self-dual and `φ_1` is an eigenfunction with eigenvalue `-1`.
example : 𝓕 (gaussC : 𝓢(EuclideanSpace ℝ (Fin 4), ℂ)) = gaussC := fourier_gaussC

example :
    𝓕 (polyGaussC (laguerreProfile (halfDim (EuclideanSpace ℝ (Fin 4))) 1) :
        𝓢(EuclideanSpace ℝ (Fin 4), ℂ)) =
      -polyGaussC (laguerreProfile (halfDim (EuclideanSpace ℝ (Fin 4))) 1) := by
  rw [fourier_laguerreGaussian]
  simp

-- The sign is not vacuous: `φ_1 ≠ 0`, so `𝓕 φ_1 ≠ φ_1` in every dimension.
example {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] [Nontrivial V] :
    𝓕 (polyGaussC (laguerreProfile (halfDim V) 1) : 𝓢(V, ℂ)) ≠
      polyGaussC (laguerreProfile (halfDim V) 1) := by
  intro h
  rw [fourier_laguerreGaussian, pow_one, neg_one_smul, neg_eq_iff_add_eq_zero,
    ← polyGaussC_add] at h
  have h0 := congrArg (fun q : ℂ[X] ↦ q.coeff 1) (polyGaussC_eq_zero h)
  simp [laguerreProfile, lagCoeff, Finset.sum_range_succ] at h0

-- Laguerre expansions transform coefficientwise by `(-1)^k`.
example (a : ℕ → ℂ) :
    𝓕 (polyGaussC
        (∑ k ∈ Finset.range 3, a k • laguerreProfile (halfDim (EuclideanSpace ℝ (Fin 4))) k) :
        𝓢(EuclideanSpace ℝ (Fin 4), ℂ)) =
      polyGaussC (∑ k ∈ Finset.range 3,
        ((-1 : ℂ) ^ k * a k) • laguerreProfile (halfDim (EuclideanSpace ℝ (Fin 4))) k) :=
  fourier_laguerreSum _ a

-- SOS certificates give the sign conditions.
example (y : ℝ) (hy : 2 ≤ y) : 0 ≤ (∑ _i : Fin 1, (X : ℝ[X]) ^ 2 + (X - C 2) * ∑ _i : Fin 1,
    (1 : ℝ[X]) ^ 2).eval y :=
  eval_nonneg_of_sos (fun _ ↦ X) (fun _ ↦ 1) 2 hy

#print axioms polyGaussR
#print axioms fourier_gaussC
#print axioms laplacian_fourier
#print axioms fourier_laplacian
#print axioms laplacian_polyGaussC
#print axioms fourier_polyGaussC
#print axioms fourier_polyGaussC_of_hamOp
#print axioms hamOp_laguerreProfile
#print axioms fourier_laguerreGaussian
#print axioms fourier_laguerreSum
#print axioms cohnElkies_of_polyGaussR
#print axioms cohnElkies_of_laguerre_sos
