/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Matrix.ColumnSpaceProjectorGram
public import Mathlib.LinearAlgebra.Matrix.IsDiag
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Covariance

/-!
# Panel data models with interactive fixed effects

Bai's panel model `Y_it = X_it' β + λ_i' F_t + ε_it` with `p` regressors `X_it`, `r` unobserved
factors `F_t` and loadings `λ_i`, and its least-squares estimation. The regressors, factors,
loadings and errors are random arrays indexed by all units `i` and periods `t` in `ℕ`; the
panel of size `(N, T)` is the first `N` units over the first `T` periods.

* `IsNormalized`: the normalizations (6) `F'F/T = I_r` and (7) `Λ'Λ` diagonal.
* `annihilator` and `annihilator_toEuclideanLin`: `M_F = I_T - F F'/T` is the orthogonal projection
  onto the orthogonal complement of the columns of `F` when `F'F/T = I_r`.
* `sumSquaredResiduals` and `IsLeastSquaresEstimate`: the objective (8) and its constrained
  minimizers.
* `identificationMatrix`: the matrix `D(F)`.
* `IsInteractiveEffectsPanel`: the model under Assumptions A–D for a fixed constant `M`.

## References

* [J. Bai, *Panel data models with interactive fixed effects* (§§1, 3 and 4)][bai2009panel]
-/

@[expose] public section

namespace Domains.Economics.InteractiveFixedEffects

open MeasureTheory ProbabilityTheory Filter Topology Matrix

variable {p r N T : ℕ}

/-- **Normalizations of factors and loadings.** A `T × r` factor matrix `F` and an `N × r`
loading matrix `Λ` are normalized when `F'F/T = I_r` and `Λ'Λ` is diagonal.

Source: [J. Bai, *Panel data models with interactive fixed effects* (§3.1, (6) and (7),
p. 1235)][bai2009panel]. -/
def IsNormalized (F : Matrix (Fin T) (Fin r) ℝ) (Λ : Matrix (Fin N) (Fin r) ℝ) : Prop :=
  (1 / (T : ℝ)) • (Fᵀ * F) = 1 ∧ Matrix.IsDiag (Λᵀ * Λ)

/-- **The annihilator of the factors.** For a `T × r` matrix `F`, the `T × T` matrix
`M_F = I_T - F F'/T`. For `F'F/T = I_r` this is the source's `M_F = I_T - F(F'F)⁻¹F'`; for other
`F` the two differ.

Source: [J. Bai, *Panel data models with interactive fixed effects* (§3.2, p. 1236)][bai2009panel],
where `M_F = I_T - F(F'F)⁻¹F' = I_T - FF'/T` for `F'F/T = I_r`. -/
noncomputable def annihilator (F : Matrix (Fin T) (Fin r) ℝ) : Matrix (Fin T) (Fin T) ℝ :=
  1 - (1 / (T : ℝ)) • (F * Fᵀ)

/-- **`M_F` projects onto the orthogonal complement of the factors.** If a `T × r` matrix `F`
satisfies `F'F/T = I_r`, then `M_F = I_T - F F'/T`, acting on `ℝ^T` with its Euclidean inner
product, is the orthogonal projection onto the orthogonal complement of the column space of `F`.

Source: derived here, from `Matrix.starProjection_range_eq_gramInverse` and
`M_F = I_T - F(F'F)⁻¹F'` in [J. Bai, *Panel data models with interactive fixed effects* (§3.2,
p. 1236)][bai2009panel]. -/
theorem annihilator_toEuclideanLin {F : Matrix (Fin T) (Fin r) ℝ}
    (hF : (1 / (T : ℝ)) • (Fᵀ * F) = 1) :
    (annihilator F).toEuclideanLin =
      (LinearMap.range F.toEuclideanLin)ᗮ.starProjection.toLinearMap := by
  have hinv : (Fᴴ * F)⁻¹ = (1 / (T : ℝ)) • (1 : Matrix (Fin r) (Fin r) ℝ) := by
    rw [conjTranspose_eq_transpose_of_trivial]
    refine Matrix.inv_eq_left_inv ?_
    rw [smul_mul_assoc, Matrix.one_mul, hF]
  have hunit : IsUnit (Fᴴ * F) := by
    rw [conjTranspose_eq_transpose_of_trivial]
    refine (Matrix.isUnit_iff_isUnit_det _).mpr (Matrix.isUnit_det_of_left_inverse
      (B := (1 / (T : ℝ)) • (1 : Matrix (Fin r) (Fin r) ℝ)) ?_)
    rw [smul_mul_assoc, Matrix.one_mul, hF]
  have hproj := Matrix.starProjection_range_eq_gramInverse F hunit
  rw [hinv, conjTranspose_eq_transpose_of_trivial, Matrix.mul_smul, Matrix.mul_one,
    Matrix.smul_mul] at hproj
  apply LinearMap.ext
  intro b
  rw [ContinuousLinearMap.coe_coe, Submodule.starProjection_orthogonal_val,
    ← ContinuousLinearMap.coe_coe, hproj, annihilator, map_sub, LinearMap.sub_apply]
  simp

/-- **Sum of squared residuals.** For an `N`-unit, `T`-period panel of outcomes `Y i t` and
regressors `X i t ∈ ℝ^p`, a slope `β ∈ ℝ^p`, a `T × r` factor matrix `F` and an `N × r` loading
matrix `Λ`, the sum over units `i` of `(Y_i - X_i β - F λ_i)'(Y_i - X_i β - F λ_i)`, where `Y_i`
stacks `Y i t` over periods, `X_i` is the `T × p` matrix of the `X i t` and `λ_i` is row `i` of
`Λ`.

Source: [J. Bai, *Panel data models with interactive fixed effects* (§3.2, (8),
p. 1235)][bai2009panel]. -/
noncomputable def sumSquaredResiduals (Y : Fin N → Fin T → ℝ) (X : Fin N → Fin T → Fin p → ℝ)
    (β : Fin p → ℝ) (F : Matrix (Fin T) (Fin r) ℝ) (Λ : Matrix (Fin N) (Fin r) ℝ) : ℝ :=
  ∑ i, ∑ t, (Y i t - X i t ⬝ᵥ β - F t ⬝ᵥ Λ i) ^ 2

/-- **Least-squares estimates of the interactive-effects model.** `(β̂, F̂, Λ̂)` is a least-squares
estimate for an `N`-unit, `T`-period panel when `F̂'F̂/T = I_r`, `Λ̂'Λ̂` is diagonal, and
`(β̂, F̂, Λ̂)` minimizes the sum of squared residuals `SSR(β, F, Λ)` over all `(β, F, Λ)` with
`F'F/T = I_r` and `Λ'Λ` diagonal.

Source: [J. Bai, *Panel data models with interactive fixed effects* (§3.2, (8) and the
constraints that follow it, pp. 1235–1236)][bai2009panel]. -/
def IsLeastSquaresEstimate (Y : Fin N → Fin T → ℝ) (X : Fin N → Fin T → Fin p → ℝ)
    (β : Fin p → ℝ) (F : Matrix (Fin T) (Fin r) ℝ) (Λ : Matrix (Fin N) (Fin r) ℝ) : Prop :=
  IsNormalized F Λ ∧ ∀ (β' : Fin p → ℝ) (F' : Matrix (Fin T) (Fin r) ℝ)
    (Λ' : Matrix (Fin N) (Fin r) ℝ), IsNormalized F' Λ' →
    sumSquaredResiduals Y X β F Λ ≤ sumSquaredResiduals Y X β' F' Λ'

/-- **The identification matrix `D(F)`.** For `T × p` regressor matrices `X_i` of `N` units, an
`N × r` loading matrix `Λ` with rows `λ_i` and a `T × r` matrix `F`, the `p × p` matrix
`D(F) = (NT)⁻¹ ∑_i X_i' M_F X_i - T⁻¹ [N⁻² ∑_i ∑_k X_i' M_F X_k a_ik]` with
`a_ik = λ_i' (Λ'Λ/N)⁻¹ λ_k` and `M_F = I_T - F F'/T`, so it is the source's `D(F)` for
`F'F/T = I_r`. The inverse is the matrix inverse, `0` for a singular `Λ'Λ`.

Source: [J. Bai, *Panel data models with interactive fixed effects* (§4, p. 1240)][bai2009panel]. -/
noncomputable def identificationMatrix (X : Fin N → Matrix (Fin T) (Fin p) ℝ)
    (Λ : Matrix (Fin N) (Fin r) ℝ) (F : Matrix (Fin T) (Fin r) ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  (1 / ((N : ℝ) * T)) • ∑ i, (X i)ᵀ * annihilator F * X i -
    (1 / (T : ℝ)) • ((1 / (N : ℝ) ^ 2) • ∑ i, ∑ k,
      (Λ i ⬝ᵥ ((1 / (N : ℝ)) • (Λᵀ * Λ))⁻¹ *ᵥ Λ k) • ((X i)ᵀ * annihilator F * X k))

-- The `T × p` regressor matrix of unit `i` over the first `T` periods at the outcome `ω`.
@[nolint docBlame]
def regressorMatrix {Ω : Type*} (X : ℕ → ℕ → Ω → Fin p → ℝ) (T i : ℕ) (ω : Ω) :
    Matrix (Fin T) (Fin p) ℝ :=
  Matrix.of fun t k => X i t ω k

-- The `N × r` loading matrix of the first `N` units at the outcome `ω`.
@[nolint docBlame]
def loadingMatrix {Ω : Type*} (L : ℕ → Ω → Fin r → ℝ) (N : ℕ) (ω : Ω) :
    Matrix (Fin N) (Fin r) ℝ :=
  Matrix.of fun i j => L i ω j

/-- **Panel data models with interactive fixed effects.** On a probability space, let `X i t`
be the regressors in `ℝ^p`, `F t` the factors and `L i` the loadings in `ℝ^r`, `ε i t` the
errors and `Y i t` the outcomes, for units `i` and periods `t` in `ℕ`, all measurable, and fix a
constant `M`. The panel of size `(N, T)` consists of the first `N` units over the first `T`
periods; norms are Euclidean, `‖v‖² = ∑ v_k²`, and moments are lower Lebesgue integrals.
The outcomes follow the interactive-effects model when, for all `i`, `t` and outcomes,
`Y_it = X_it' β + λ_i' F_t + ε_it` with `λ_i = L i`, and Assumptions A–D hold:

* **A** `E‖X_it‖⁴ ≤ M` for all `i, t`; and there is `c > 0` such that, with probability tending
  to one as `N` and `T` tend to infinity, `D(F) - c I_p` is positive semidefinite for every
  `T × r` matrix `F` with `F'F/T = I_r`, where `D` is the identification matrix of the panel's
  regressors and loadings.
* **B** `E‖F_t‖⁴ ≤ M` for all `t` and `T⁻¹ ∑_{t < T} F_t F_t'` converges in probability, entry
  by entry, to a positive definite `Σ_F` as `T → ∞`; `E‖λ_i‖⁴ ≤ M` for all `i` and
  `Λ'Λ/N = N⁻¹ ∑_{i < N} λ_i λ_i'` converges in probability to a positive definite `Σ_Λ` as
  `N → ∞`.
* **C** (i) `E ε_it = 0` and `E|ε_it|⁸ ≤ M`; (ii) there are `σ̄_ij` and `τ_ts` with
  `|E ε_it ε_js| ≤ σ̄_ij` and `|E ε_it ε_js| ≤ τ_ts` for all `i, j, t, s`, and, for all `N` and
  `T`, `N⁻¹ ∑_{i,j<N} σ̄_ij ≤ M`, `T⁻¹ ∑_{t,s<T} τ_ts ≤ M` and
  `(NT)⁻¹ ∑_{i,j<N} ∑_{t,s<T} |E ε_it ε_js| ≤ M`; the largest eigenvalue of the `T × T`
  matrix `E ε_i ε_i'` is bounded uniformly in `i` and `T`, as a bound `v' E[ε_i ε_i'] v ≤ C ‖v‖²`;
  (iii) for all `t, s` and `N`, `E|N^{-1/2} ∑_{i<N} [ε_is ε_it - E(ε_is ε_it)]|⁴ ≤ M`;
  (iv) for all `N` and `T`, `T⁻² N⁻¹ ∑_{t,s,u,v<T} ∑_{i,j<N} |cov(ε_it ε_is, ε_ju ε_jv)| ≤ M`
  and `T⁻¹ N⁻² ∑_{t,s<T} ∑_{i,j,k,l<N} |cov(ε_it ε_jt, ε_ks ε_ls)| ≤ M`.
* **D** the errors `(ε_it)` are independent of the regressors, loadings and factors
  `(X_js, λ_j, F_s)` taken together, as two families of random variables.

The source states Assumption A as `inf_{F'F/T = I} D(F) > 0` and explains it as `D(F)` being
positive definite in the limit as `N, T → ∞`; the uniform bound `c`, holding with probability
tending to one, is the reading here. It states Assumption D as "`ε_it` is independent of `X_js`,
`λ_j`, and `F_s` for all `i, t, j`, and `s`"; its variance formula
`var((NT)^{-1/2} ∑_i Z_i' ε_i) = (NT)⁻¹ ∑_{i,j,t,s} σ_ijts E(Z_it Z_js')` (§5, p. 1245) needs the
errors independent of the other variables jointly, which is the reading here. It indexes the
panel from `1`; the arrays here are indexed from `0`, and a panel of size `(N, T)` is their first
`N` units and `T` periods.

Source: [J. Bai, *Panel data models with interactive fixed effects* (§1, (1), p. 1229; §3.1,
(5), p. 1234; §4, Assumptions A–D, pp. 1241–1243)][bai2009panel]. -/
def IsInteractiveEffectsPanel {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (M : ℝ)
    (β : Fin p → ℝ) (X : ℕ → ℕ → Ω → Fin p → ℝ) (F : ℕ → Ω → Fin r → ℝ)
    (L : ℕ → Ω → Fin r → ℝ) (ε : ℕ → ℕ → Ω → ℝ) (Y : ℕ → ℕ → Ω → ℝ) : Prop :=
  IsProbabilityMeasure P ∧
    (∀ i t, Measurable (X i t)) ∧ (∀ t, Measurable (F t)) ∧ (∀ i, Measurable (L i)) ∧
    (∀ i t, Measurable (ε i t)) ∧
    (∀ i t ω, Y i t ω = X i t ω ⬝ᵥ β + L i ω ⬝ᵥ F t ω + ε i t ω) ∧
    -- Assumption A
    ((∀ i t, ∫⁻ ω, ENNReal.ofReal ((∑ k, X i t ω k ^ 2) ^ 2) ∂P ≤ ENNReal.ofReal M) ∧
      ∃ c : ℝ, 0 < c ∧ Tendsto (fun NT : ℕ × ℕ => P {ω | ¬ ∀ G : Matrix (Fin NT.2) (Fin r) ℝ,
          (1 / (NT.2 : ℝ)) • (Gᵀ * G) = 1 →
            (identificationMatrix (fun i : Fin NT.1 => regressorMatrix X NT.2 i ω)
              (loadingMatrix L NT.1 ω) G - c • 1).PosSemidef})
        (atTop ×ˢ atTop) (𝓝 0)) ∧
    -- Assumption B
    ((∀ t, ∫⁻ ω, ENNReal.ofReal ((∑ j, F t ω j ^ 2) ^ 2) ∂P ≤ ENNReal.ofReal M) ∧
      (∃ SF : Matrix (Fin r) (Fin r) ℝ, SF.PosDef ∧ ∀ j k,
        TendstoInMeasure P
          (fun (T : ℕ) ω => (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, F t ω j * F t ω k)
          atTop (fun _ => SF j k)) ∧
      (∀ i, ∫⁻ ω, ENNReal.ofReal ((∑ j, L i ω j ^ 2) ^ 2) ∂P ≤ ENNReal.ofReal M) ∧
      ∃ SL : Matrix (Fin r) (Fin r) ℝ, SL.PosDef ∧ ∀ j k,
        TendstoInMeasure P
          (fun (N : ℕ) ω => (1 / (N : ℝ)) * ∑ i ∈ Finset.range N, L i ω j * L i ω k)
          atTop (fun _ => SL j k)) ∧
    -- Assumption C
    ((∀ i t, ∫ ω, ε i t ω ∂P = 0 ∧
        ∫⁻ ω, ENNReal.ofReal (|ε i t ω| ^ 8) ∂P ≤ ENNReal.ofReal M) ∧
      (∃ σ τ : ℕ → ℕ → ℝ,
        (∀ i j t s, |∫ ω, ε i t ω * ε j s ω ∂P| ≤ σ i j ∧
          |∫ ω, ε i t ω * ε j s ω ∂P| ≤ τ t s) ∧
        ∀ N T : ℕ, (1 / (N : ℝ)) * ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, σ i j ≤ M ∧
          (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, ∑ s ∈ Finset.range T, τ t s ≤ M ∧
          (1 / ((N : ℝ) * T)) * ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
            ∑ t ∈ Finset.range T, ∑ s ∈ Finset.range T, |∫ ω, ε i t ω * ε j s ω ∂P| ≤ M) ∧
      (∃ C : ℝ, ∀ (i T : ℕ) (v : Fin T → ℝ),
        ∑ t : Fin T, ∑ s : Fin T, v t * (∫ ω, ε i t ω * ε i s ω ∂P) * v s ≤
          C * ∑ t, v t ^ 2) ∧
      (∀ t s N : ℕ, ∫⁻ ω, ENNReal.ofReal (|(1 / Real.sqrt N) * ∑ i ∈ Finset.range N,
          (ε i s ω * ε i t ω - ∫ ω', ε i s ω' * ε i t ω' ∂P)| ^ 4) ∂P ≤ ENNReal.ofReal M) ∧
      ∀ N T : ℕ,
        (1 / ((T : ℝ) ^ 2 * N)) * ∑ t ∈ Finset.range T, ∑ s ∈ Finset.range T,
          ∑ u ∈ Finset.range T, ∑ v ∈ Finset.range T, ∑ i ∈ Finset.range N,
            ∑ j ∈ Finset.range N,
              |covariance (fun ω => ε i t ω * ε i s ω) (fun ω => ε j u ω * ε j v ω) P| ≤ M ∧
        (1 / ((T : ℝ) * N ^ 2)) * ∑ t ∈ Finset.range T, ∑ s ∈ Finset.range T,
          ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N,
            ∑ l ∈ Finset.range N,
              |covariance (fun ω => ε i t ω * ε j t ω) (fun ω => ε k s ω * ε l s ω) P| ≤ M) ∧
    -- Assumption D
    IndepFun (fun ω (it : ℕ × ℕ) => ε it.1 it.2 ω)
      (fun ω => ((fun js : ℕ × ℕ => X js.1 js.2 ω), (fun j => L j ω), fun s => F s ω)) P

end Domains.Economics.InteractiveFixedEffects
