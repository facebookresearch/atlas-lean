/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.InnerProductSpace.SingularValues
public import Mathlib.LinearAlgebra.Matrix.Basis
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Trace

/-! # Generalized matrix decomposition and its biplot -/

@[expose] public section

namespace WantedExt.Biology.GeneralizedMatrixDecompositionWanted

open Matrix
open scoped MatrixOrder

/-- The squared loss associated with sample and variable similarity kernels. -/
noncomputable def weightedSquaredNorm {n p : ℕ} (A : Matrix (Fin n) (Fin p) ℝ)
    (H : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin p) (Fin p) ℝ) : ℝ :=
  (A * R * Aᵀ * H).trace

/-- A diagonal nonnegative scaling is represented by its diagonal entries `s`. -/
def Feasible {n p q : ℕ} (H : Matrix (Fin n) (Fin n) ℝ)
    (R : Matrix (Fin p) (Fin p) ℝ) (U : Matrix (Fin n) (Fin q) ℝ)
    (V : Matrix (Fin p) (Fin q) ℝ) (s : Fin q → ℝ) : Prop :=
  Uᵀ * H * U = 1 ∧ Vᵀ * R * V = 1 ∧ ∀ m, 0 ≤ s m

/-- The rank-at-most-`q` matrix represented by a triple of factors. -/
noncomputable def reconstruction {n p q : ℕ} (U : Matrix (Fin n) (Fin q) ℝ)
    (V : Matrix (Fin p) (Fin q) ℝ) (s : Fin q → ℝ) : Matrix (Fin n) (Fin p) ℝ :=
  U * diagonal s * Vᵀ

/-- A feasible triple whose loss is no greater than that of every feasible triple. -/
noncomputable def GMDSolution {n p q : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (H : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin p) (Fin p) ℝ)
    (U : Matrix (Fin n) (Fin q) ℝ) (V : Matrix (Fin p) (Fin q) ℝ)
    (s : Fin q → ℝ) : Prop :=
  Feasible H R U V s ∧
    ∀ (U' : Matrix (Fin n) (Fin q) ℝ) (V' : Matrix (Fin p) (Fin q) ℝ)
      (s' : Fin q → ℝ), Feasible H R U' V' s' →
      weightedSquaredNorm (X - reconstruction U V s) H R ≤
        weightedSquaredNorm (X - reconstruction U' V' s') H R

/-- Orthonormal singular triplets with the actual first `q` singular values, indexed from zero. -/
noncomputable def LeadingTriplets {n p q : ℕ} (A : Matrix (Fin n) (Fin p) ℝ)
    (U₀ : Matrix (Fin n) (Fin q) ℝ) (V₀ : Matrix (Fin p) (Fin q) ℝ)
    (s : Fin q → ℝ) : Prop :=
  U₀ᵀ * U₀ = 1 ∧ V₀ᵀ * V₀ = 1 ∧
    A * V₀ = U₀ * diagonal s ∧ Aᵀ * U₀ = V₀ * diagonal s ∧
    ∀ m, s m = (Matrix.toEuclideanLin A).singularValues m.val

/-- Distinctness is required only among positive singular values. -/
noncomputable def DistinctPositiveSingularValues {n p : ℕ}
    (A : Matrix (Fin n) (Fin p) ℝ) : Prop :=
  ∀ a b : ℕ, 0 < (Matrix.toEuclideanLin A).singularValues a →
    0 < (Matrix.toEuclideanLin A).singularValues b →
    (Matrix.toEuclideanLin A).singularValues a =
      (Matrix.toEuclideanLin A).singularValues b → a = b

/-- The same permutation and sign act on matching columns of both factors. -/
def EquivalentComponents {n p q : ℕ} (U : Matrix (Fin n) (Fin q) ℝ)
    (V : Matrix (Fin p) (Fin q) ℝ) (s : Fin q → ℝ)
    (U' : Matrix (Fin n) (Fin q) ℝ) (V' : Matrix (Fin p) (Fin q) ℝ)
    (s' : Fin q → ℝ) : Prop :=
  ∃ (π : Equiv.Perm (Fin q)) (ε : Fin q → ℝ),
    (∀ m, ε m = 1 ∨ ε m = -1) ∧
    (∀ i m, U' i m = ε m * U i (π m)) ∧
    (∀ j m, V' j m = ε m * V j (π m)) ∧
    ∀ m, s' m = s (π m)

/-- Linear projection used for both observed and new samples. -/
noncomputable def biplotProjection {p q : ℕ} (V : Matrix (Fin p) (Fin q) ℝ)
    (a b : Fin q) (x : Fin p → ℝ) : ℝ × ℝ :=
  (∑ j, x j * V j a, ∑ j, x j * V j b)

/-- Centering of sample indices. -/
noncomputable def centeringMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  1 - Matrix.of (fun _ _ => (n : ℝ)⁻¹)

/-- The sample similarity kernel obtained by double centering squared dissimilarities. -/
noncomputable def distanceKernel {n : ℕ} (D : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  (- (1 / 2 : ℝ)) • (centeringMatrix n * D * centeringMatrix n)

/-- Squared Euclidean distances between rows of a data matrix. -/
noncomputable def squaredRowDistances {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of (fun i k => ∑ j, (X i j - X k j) ^ 2)

/-- Generalized matrix decomposition of a column-centered real matrix of rank `K`.
For positive definite sample and variable kernels, the leading `q ≤ K` singular triplets
of `H^{1/2} X R^{1/2}` give a global constrained minimizer after multiplication by
`H^{-1/2}` and `R^{-1/2}`. Distinct positive singular values make every minimizer equivalent
under component permutations and common signs. Identity kernels give truncated SVD.
For positive semidefinite `H` and `R = I`, every GMD solution with nonincreasing values
has a two-component GMD solution given by its first two columns when `2 ≤ q`.
These columns define the sample, variable, and new-sample biplot, with explained variability
measured by the decrease in weighted squared loss. Total-energy and variable-share identities
hold for every exact reconstruction with `Uᵀ H U = I` and `Vᵀ V = I`.
Statistical fractions require positive total energy. Semidefinite kernels alone carry
no assertion of feasibility or existence. Double-centered squared Euclidean row distances
recover the sample Gram matrix.

Sources: Y. Wang, T. W. Randolph, A. Shojaie, J. Ma, "The generalized matrix decomposition
biplot and its application to microbiome data", mSystems 4:e00504-19 (2019), Materials
and Methods, Equation 3 and Proposition 1, and Discussion,
https://doi.org/10.1128/mSystems.00504-19;
G. I. Allen, L. Grosenick, J. Taylor, "A generalized least-square matrix decomposition",
Journal of the American Statistical Association 109(505) (2014), 145–159,
Section 2.2, problem (4), and Section 2.3, Theorem 1 and Corollary 4,
https://doi.org/10.1080/01621459.2013.852978. -/
public theorem_wanted generalizedMatrixDecomposition_biplot
    (n p K q : ℕ) (X : Matrix (Fin n) (Fin p) ℝ)
    (H : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin p) (Fin p) ℝ)
    (hcenter : ∀ j, ∑ i, X i j = 0) (hrank : X.rank = K) (hq : q ≤ K)
    (hH : H.PosSemidef) (hR : R.PosSemidef) :
    distanceKernel (squaredRowDistances X) = X * Xᵀ ∧
    (∀ A : Matrix (Fin n) (Fin p) ℝ, 0 ≤ weightedSquaredNorm A H R) ∧
    (H.PosDef → R.PosDef →
      let A := CFC.sqrt H * X * CFC.sqrt R
      (∃ (U₀ : Matrix (Fin n) (Fin q) ℝ) (V₀ : Matrix (Fin p) (Fin q) ℝ)
          (s : Fin q → ℝ), LeadingTriplets A U₀ V₀ s) ∧
      ∀ (U₀ : Matrix (Fin n) (Fin q) ℝ) (V₀ : Matrix (Fin p) (Fin q) ℝ)
        (s : Fin q → ℝ), LeadingTriplets A U₀ V₀ s →
        let U := (CFC.sqrt H)⁻¹ * U₀
        let V := (CFC.sqrt R)⁻¹ * V₀
        GMDSolution X H R U V s ∧
        weightedSquaredNorm (reconstruction U V s) H R = ∑ m, s m ^ 2 ∧
        weightedSquaredNorm X H R =
          weightedSquaredNorm (X - reconstruction U V s) H R + ∑ m, s m ^ 2 ∧
        (DistinctPositiveSingularValues A →
          ∀ (U' : Matrix (Fin n) (Fin q) ℝ) (V' : Matrix (Fin p) (Fin q) ℝ)
            (s' : Fin q → ℝ), GMDSolution X H R U' V' s' →
            EquivalentComponents U V s U' V' s') ∧
        (H = 1 → R = 1 → GMDSolution X 1 1 U₀ V₀ s)) ∧
    (∀ (U : Matrix (Fin n) (Fin q) ℝ) (V : Matrix (Fin p) (Fin q) ℝ)
        (s : Fin q → ℝ), GMDSolution X H 1 U V s → Antitone s →
      (∑ m, s m ^ 2) = ∑ j, ∑ m, V j m ^ 2 * s m ^ 2 ∧
      ∀ htwo : 2 ≤ q,
        let a := Fin.castLE htwo (0 : Fin 2)
        let b := Fin.castLE htwo (1 : Fin 2)
        let U₂ := U.submatrix id (Fin.castLE htwo)
        let V₂ := V.submatrix id (Fin.castLE htwo)
        let s₂ := fun m : Fin 2 => s (Fin.castLE htwo m)
        (∀ i, biplotProjection V a b (X i) = ((X * V) i a, (X * V) i b)) ∧
        (∀ j, biplotProjection V a b (Pi.single j 1) = (V j a, V j b)) ∧
        (∀ x : Fin p → ℝ, biplotProjection V a b x =
          (∑ j, x j * V j a, ∑ j, x j * V j b)) ∧
        GMDSolution X H 1 U₂ V₂ s₂ ∧
        (0 < weightedSquaredNorm X H 1 →
          (weightedSquaredNorm X H 1 -
              weightedSquaredNorm (X - reconstruction U₂ V₂ s₂) H 1) /
              weightedSquaredNorm X H 1 =
            (s a ^ 2 + s b ^ 2) / (X * Xᵀ * H).trace ∧
          0 ≤ (s a ^ 2 + s b ^ 2) / (X * Xᵀ * H).trace ∧
          (s a ^ 2 + s b ^ 2) / (X * Xᵀ * H).trace ≤ 1)) ∧
    (∀ (U : Matrix (Fin n) (Fin q) ℝ) (V : Matrix (Fin p) (Fin q) ℝ)
        (s : Fin q → ℝ), X = reconstruction U V s →
      Uᵀ * H * U = 1 → Vᵀ * V = 1 →
      weightedSquaredNorm X H 1 = ∑ m, s m ^ 2 ∧
      weightedSquaredNorm X H 1 = ∑ j, ∑ m, V j m ^ 2 * s m ^ 2 ∧
      (0 < weightedSquaredNorm X H 1 →
        (∀ j, 0 ≤ (∑ m, V j m ^ 2 * s m ^ 2) / weightedSquaredNorm X H 1) ∧
        (∑ j, (∑ m, V j m ^ 2 * s m ^ 2) / weightedSquaredNorm X H 1) = 1))

end WantedExt.Biology.GeneralizedMatrixDecompositionWanted
