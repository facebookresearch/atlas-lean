/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Tactic

/-!
# The principal-components estimator of the factors

Let `X` be a real `T × N` matrix, whose entry `X t i` is the observation `X_it` of unit `i` at
time `t`. For `k ≤ N`, a matrix of principal-components loadings `Λ̄` has as columns `√N` times
orthonormal eigenvectors of the `N × N` matrix `X'X` for its `k` largest eigenvalues, counted with
multiplicity. The factors `F̄ = X Λ̄ / N` are rescaled to the principal-components estimator
`F̂ = F̄ (F̄'F̄ / T)^{1/2}`, with the positive semidefinite square root. The average squared
residual `V(k, F)` of a `T × k` factor matrix `F` is the minimum, over `N × k` loading matrices `Λ`
with rows `λ_i`, of `(1 / (NT)) ∑_i ∑_t (X_it - λ_i' F_t)²`.

## Main definitions

* `IsPCLoadings X Λ`: `Λ` is a matrix of principal-components loadings of `X`.
* `pcFactorEstimator X Λ`: the estimator `F̂ = F̄ (F̄'F̄ / T)^{1/2}` built from the loadings `Λ`.
* `avgSqResidual X F`: the average squared residual `V(k, F)`.

## Main results

* `exists_isPCLoadings`: every real `T × N` matrix has principal-components loadings with `k`
  columns, for every `k ≤ N`.
* `isLeast_avgSqResidual`: the minimum that defines `V(k, F)` is attained.

## Implementation notes

The estimators depend only on the data matrix, so they are defined for every real `T × N` matrix,
with no assumption of a factor model. The eigenvalues of the symmetric matrix `X'X` are Mathlib's
`Matrix.IsHermitian.eigenvalues₀`, listed in decreasing order with multiplicity. When eigenvalues
are tied, several matrices are principal-components loadings; `IsPCLoadings` admits each of them,
and the estimator is a function of the chosen loadings. Existence of a minimizer for `V(k, F)`
comes, for each unit `i`, from the orthogonal projection of the series `(X_it)_t` onto the
column space of `F`.

## References

* J. Bai and S. Ng, *Determining the number of factors in approximate factor models*,
  Econometrica 70(1) (2002), 191–221, Section 3 (p. 198) and Section 4, equation (7) (p. 199);
  read in the published version posted on S. Ng's web page.
-/

@[expose] public section

open Matrix
open scoped MatrixOrder

namespace MathlibExt.Probability.Statistics.PrincipalComponentsFactors

variable {T N k : ℕ}

-- The matrix `X'X` is symmetric.
theorem isHermitian_transpose_mul_self (X : Matrix (Fin T) (Fin N) ℝ) :
    (Xᵀ * X).IsHermitian := by
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.isHermitian_conjTranspose_mul_self X

/-- **Principal-components loadings.** Let `X` be a real `T × N` matrix, with entry `X t i` the
observation `X_it` of unit `i` at time `t`. An `N × k` matrix `Λ` is a matrix of
principal-components loadings of `X` if `k ≤ N` and its columns are `√N` times orthonormal
eigenvectors of the `N × N` matrix `X'X` for its `k` largest eigenvalues, counted with
multiplicity: `Λ'Λ = N I_k`, and for each `j < k`, column `j` of `Λ` is an eigenvector of `X'X` for
the eigenvalue in position `j` of the list of the eigenvalues of `X'X` in decreasing order, counted
with multiplicity (positions start at `0`). When eigenvalues are tied, several matrices are
principal-components loadings.

Source's version: Bai and Ng take `k < min{N, T}`.

Source: J. Bai and S. Ng, *Determining the number of factors in approximate factor models*,
Econometrica 70(1) (2002), Section 3, p. 198 (the matrix `Λ̄^k`), read in the published version
posted on S. Ng's web page. Derived here: the definition for every `k ≤ N`. -/
def IsPCLoadings (X : Matrix (Fin T) (Fin N) ℝ) (Λ : Matrix (Fin N) (Fin k) ℝ) : Prop :=
  ∃ hk : k ≤ N, Λᵀ * Λ = (N : ℝ) • (1 : Matrix (Fin k) (Fin k) ℝ) ∧
    ∀ j : Fin k, (Xᵀ * X) *ᵥ (fun i => Λ i j) =
      (isHermitian_transpose_mul_self X).eigenvalues₀
        (Fin.cast (Fintype.card_fin N).symm (Fin.castLE hk j)) • fun i => Λ i j

-- The factors `F̄ = X Λ / N` attached to loadings `Λ`, before the rescaling.
noncomputable def pcFactorBar (X : Matrix (Fin T) (Fin N) ℝ) (Λ : Matrix (Fin N) (Fin k) ℝ) :
    Matrix (Fin T) (Fin k) ℝ :=
  (N : ℝ)⁻¹ • (X * Λ)

/-- **Principal-components estimator of the factors.** Let `X` be a real `T × N` matrix, with
entry `X t i` the observation `X_it` of unit `i` at time `t`, let `Λ` be an `N × k` matrix and let
`F̄ = X Λ / N`, a `T × k` matrix. The estimator is the `T × k` matrix
`F̂ = F̄ (F̄'F̄ / T)^{1/2}`, with the positive semidefinite square root of the positive semidefinite
matrix `F̄'F̄ / T`. When `Λ` is a matrix of principal-components loadings of `X` (`IsPCLoadings`),
`F̂` is the principal-components estimator of the factors; when eigenvalues of `X'X` are tied, it
depends on the choice of the loadings.

Source's version: Bai and Ng take `k < min{N, T}`.

Source: J. Bai and S. Ng, *Determining the number of factors in approximate factor models*,
Econometrica 70(1) (2002), Section 3, p. 198 (`F̄^k` and the rescaled estimator `F̂^k`), read in
the published version posted on S. Ng's web page. Derived here: the definition for every
`N × k` matrix `Λ`. -/
noncomputable def pcFactorEstimator (X : Matrix (Fin T) (Fin N) ℝ)
    (Λ : Matrix (Fin N) (Fin k) ℝ) : Matrix (Fin T) (Fin k) ℝ :=
  pcFactorBar X Λ * CFC.sqrt ((T : ℝ)⁻¹ • ((pcFactorBar X Λ)ᵀ * pcFactorBar X Λ))

/-- **Average squared residual with estimated factors.** Let `X` be a real `T × N` matrix, with
entry `X t i` the observation `X_it` of unit `i` at time `t`, and let `F` be a `T × k` matrix with
rows `F_t`. The average squared residual `V(k, F)` is the infimum, over `N × k` loading matrices
`Λ` with rows `λ_i`, of `(1 / (NT)) ∑_i ∑_t (X_it - λ_i' F_t)²`, and this infimum is a minimum
(`isLeast_avgSqResidual`). For the principal-components estimator `F̂`, `V(k, F̂)` is the average
squared residual with `k` estimated factors.

Source: J. Bai and S. Ng, *Determining the number of factors in approximate factor models*,
Econometrica 70(1) (2002), Section 4, equation (7), p. 199, read in the published version posted
on S. Ng's web page. -/
noncomputable def avgSqResidual (X : Matrix (Fin T) (Fin N) ℝ) (F : Matrix (Fin T) (Fin k) ℝ) :
    ℝ :=
  ⨅ Λ : Matrix (Fin N) (Fin k) ℝ, ((N : ℝ) * T)⁻¹ * ∑ i, ∑ t, (X t i - ∑ j, Λ i j * F t j) ^ 2

/-- **Principal-components loadings exist.** Let `X` be a real `T × N` matrix and let `k ≤ N`.
Then `X` has principal-components loadings with `k` columns: an `N × k` matrix whose columns are
`√N` times orthonormal eigenvectors of `X'X` for its `k` largest eigenvalues, counted with
multiplicity.

Source: derived here, from the spectral theorem for the symmetric matrix `X'X`; J. Bai and S. Ng,
*Determining the number of factors in approximate factor models*, Econometrica 70(1) (2002),
Section 3, p. 198, use these eigenvectors. -/
theorem exists_isPCLoadings (X : Matrix (Fin T) (Fin N) ℝ) (hk : k ≤ N) :
    ∃ Λ : Matrix (Fin N) (Fin k) ℝ, IsPCLoadings X Λ := by
  classical
  set hA := isHermitian_transpose_mul_self X
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin N)))
  let c : Fin k → Fin (Fintype.card (Fin N)) := fun j =>
    Fin.cast (Fintype.card_fin N).symm (Fin.castLE hk j)
  have hc : Function.Injective c := fun j j' h => by
    simpa [c, Fin.ext_iff] using h
  let b := hA.eigenvectorBasis
  have hinner : ∀ a a' : Fin N, ∑ i, b a i * b a' i = if a = a' then 1 else 0 := by
    intro a a'
    have h := orthonormal_iff_ite.mp b.orthonormal a a'
    rw [PiLp.inner_apply] at h
    simpa [mul_comm] using h
  have hsq : √(N : ℝ) * √(N : ℝ) = N := Real.mul_self_sqrt (Nat.cast_nonneg N)
  refine ⟨Matrix.of fun i j => √(N : ℝ) * b (e (c j)) i, hk, ?_, fun j => ?_⟩
  · ext j j'
    rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    simp only [Matrix.transpose_apply, Matrix.of_apply]
    calc ∑ i, √(N : ℝ) * b (e (c j)) i * (√(N : ℝ) * b (e (c j')) i)
        = (√(N : ℝ) * √(N : ℝ)) * ∑ i, b (e (c j)) i * b (e (c j')) i := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by ring
      _ = (N : ℝ) * if j = j' then 1 else 0 := by
          rw [hsq, hinner]
          simp only [Equiv.apply_eq_iff_eq, hc.eq_iff]
  · have h := hA.mulVec_eigenvectorBasis (e (c j))
    have hcol : (fun i => (Matrix.of fun i j => √(N : ℝ) * b (e (c j)) i) i j) =
        √(N : ℝ) • ⇑(b (e (c j))) := by
      funext i
      simp [smul_eq_mul]
    have hval : hA.eigenvalues (e (c j)) = hA.eigenvalues₀ (c j) := by
      change hA.eigenvalues₀ (e.symm (e (c j))) = _
      rw [Equiv.symm_apply_apply]
    rw [hcol, Matrix.mulVec_smul, h, hval, smul_comm]

/-- **The minimum defining the average squared residual is attained.** Let `X` be a real `T × N`
matrix, with entry `X t i` the observation `X_it` of unit `i` at time `t`, and let `F` be a `T × k`
matrix with rows `F_t`. Then some `N × k` loading matrix `Λ`, with rows `λ_i`, attains the
infimum `V(k, F)` of `(1 / (NT)) ∑_i ∑_t (X_it - λ_i' F_t)²`: `V(k, F)` is the least value of this
quantity over all loading matrices.

Source: derived here, from the orthogonal projection of each series `(X_it)_t` onto the column
space of `F`; J. Bai and S. Ng, *Determining the number of factors in approximate factor models*,
Econometrica 70(1) (2002), Section 4, equation (7), p. 199, write `V(k, F)` as this minimum. -/
theorem isLeast_avgSqResidual (X : Matrix (Fin T) (Fin N) ℝ) (F : Matrix (Fin T) (Fin k) ℝ) :
    IsLeast (Set.range fun Λ : Matrix (Fin N) (Fin k) ℝ =>
      ((N : ℝ) * T)⁻¹ * ∑ i, ∑ t, (X t i - ∑ j, Λ i j * F t j) ^ 2) (avgSqResidual X F) := by
  classical
  set val := fun Λ : Matrix (Fin N) (Fin k) ℝ =>
    ((N : ℝ) * T)⁻¹ * ∑ i, ∑ t, (X t i - ∑ j, Λ i j * F t j) ^ 2 with hval
  let L : (Fin k → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin T) :=
    (WithLp.linearEquiv 2 ℝ (Fin T → ℝ)).symm.toLinearMap ∘ₗ F.mulVecLin
  let K : Submodule ℝ (EuclideanSpace ℝ (Fin T)) := LinearMap.range L
  have hK : IsComplete (K : Set (EuclideanSpace ℝ (Fin T))) :=
    Submodule.isComplete_of_finiteDimensional K
  let x : Fin N → EuclideanSpace ℝ (Fin T) := fun i => WithLp.toLp 2 fun t => X t i
  have hL : ∀ (lam : Fin k → ℝ) (t : Fin T), (L lam) t = ∑ j, lam j * F t j := by
    intro lam t
    simp [L, Matrix.mulVec, dotProduct, mul_comm]
  have hsq : ∀ (i : Fin N) (lam : Fin k → ℝ),
      ∑ t, (X t i - ∑ j, lam j * F t j) ^ 2 = ‖x i - L lam‖ ^ 2 := by
    intro i lam
    rw [EuclideanSpace.real_norm_sq_eq]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [PiLp.sub_apply, hL]
  have hmin : ∀ i, ∃ v ∈ K, ‖x i - v‖ = ⨅ w : (K : Set (EuclideanSpace ℝ (Fin T))), ‖x i - w‖ :=
    fun i => K.exists_norm_eq_iInf_of_complete_subspace hK (x i)
  choose v hvK hv using hmin
  choose μ hμ using fun i => LinearMap.mem_range.mp (hvK i)
  have hle : ∀ (i : Fin N) (lam : Fin k → ℝ), ‖x i - v i‖ ≤ ‖x i - L lam‖ := by
    intro i lam
    have hbddK : BddBelow (Set.range fun w : (K : Set (EuclideanSpace ℝ (Fin T))) =>
        ‖x i - (w : EuclideanSpace ℝ (Fin T))‖) :=
      ⟨0, by rintro _ ⟨w, rfl⟩; exact norm_nonneg _⟩
    have hmem : L lam ∈ (K : Set (EuclideanSpace ℝ (Fin T))) := LinearMap.mem_range_self L lam
    rw [hv i]
    exact ciInf_le hbddK ⟨L lam, hmem⟩
  set Λ₀ : Matrix (Fin N) (Fin k) ℝ := fun i j => μ i j
  have hbound : ∀ Λ, val Λ₀ ≤ val Λ := by
    intro Λ
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (by positivity)
    rw [hsq i (fun j => Λ₀ i j), hsq i (fun j => Λ i j)]
    have hΛ₀ : L (fun j => Λ₀ i j) = v i := hμ i
    rw [hΛ₀]
    exact pow_le_pow_left₀ (norm_nonneg _) (hle i _) 2
  have hnonneg : ∀ Λ, 0 ≤ val Λ := fun Λ => by
    positivity
  have hbdd : BddBelow (Set.range val) := ⟨0, by rintro _ ⟨Λ, rfl⟩; exact hnonneg Λ⟩
  have heq : avgSqResidual X F = val Λ₀ :=
    le_antisymm (ciInf_le hbdd Λ₀) (le_ciInf hbound)
  refine ⟨⟨Λ₀, heq.symm⟩, ?_⟩
  rintro _ ⟨Λ, rfl⟩
  exact ciInf_le hbdd Λ

end MathlibExt.Probability.Statistics.PrincipalComponentsFactors
