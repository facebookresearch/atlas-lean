/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.Econometrics.ApproximateFactorModel

/-!
# Tests for the approximate factor model and its principal components estimator

* The model is the source's: the data matrix is the common component plus the errors, and a
  one-factor model with loading `a` and factor `b` has data `a * b + e`.
* The estimated loadings and common components are what the source's formulas say: with one
  factor and `T = 1`, `Λ̃ᵀ = F̃ᵀ X / T` and `C̃ = F̃ Λ̃ᵀ` compute to their closed forms.
* `eigenvalueMatrix` is diagonal, carries the `r` largest eigenvalues scaled by `(N T)⁻¹`, and
  is not the identity, so the scaling is not dropped.
* A path of sizes is one whose minimum grows: `n ↦ (n, n)` is one, and `n ↦ (n, 3)` is not, so
  the condition is not vacuous.
-/

namespace Domains.Economics.FactorModel

open Matrix Filter

set_option autoImplicit false

/-! ### The model -/

/-- The common component of a one-factor model is the product of the loading and the factor. -/
example (a b : ℝ) :
    commonComponent (r := 1) (N := 1) (T := 1) (fun _ => WithLp.toLp 2 fun _ => a)
      (fun _ => WithLp.toLp 2 fun _ => b) 0 0 = a * b := by
  simp [commonComponent, PiLp.inner_apply, RCLike.inner_apply, mul_comm]

/-- The data of a one-factor model is the common component plus the error. -/
example (a b c : ℝ) :
    observed (r := 1) (N := 1) (T := 1) (fun _ => WithLp.toLp 2 fun _ => a)
      (fun _ => WithLp.toLp 2 fun _ => b) (fun _ _ => c) 0 0 = a * b + c := by
  simp [observed, commonComponent, PiLp.inner_apply, RCLike.inner_apply, mul_comm]

/-- The matrix form `X = F⁰ Λ⁰ᵀ + e` holds, for every model. -/
example {r N T : ℕ} (lam : Fin N → EuclideanSpace ℝ (Fin r))
    (F : Fin T → EuclideanSpace ℝ (Fin r)) (e : Fin N → Fin T → ℝ) :
    dataMatrix lam F e = factorMatrix F * (loadingMatrix lam)ᵀ + Matrix.of fun t i => e i t :=
  dataMatrix_eq lam F e

/-- With no errors the data is exactly the common component. -/
example {r N T : ℕ} (lam : Fin N → EuclideanSpace ℝ (Fin r))
    (F : Fin T → EuclideanSpace ℝ (Fin r)) (i : Fin N) (t : Fin T) :
    observed lam F (fun _ _ => 0) i t = commonComponent lam F i t := by
  simp [observed]

/-! ### The estimator -/

/-- The estimated loadings are `Λ̃ᵀ = F̃ᵀ X / T`: at `T = 1` and `r = N = 1`, the single entry
is `F̃₀₀ X₀₀`. -/
example (f x : ℝ) :
    pcLoadings (T := 1) (N := 1) (r := 1) (Matrix.of fun _ _ => x) (Matrix.of fun _ _ => f) 0 0
      = f * x := by
  simp [pcLoadings, Matrix.mul_apply]

/-- The estimated common components are `C̃ = F̃ Λ̃ᵀ`. -/
example {T N r : ℕ} (Ftilde : Matrix (Fin T) (Fin r) ℝ) (Lamtilde : Matrix (Fin N) (Fin r) ℝ)
    (t : Fin T) (i : Fin N) :
    pcCommon Ftilde Lamtilde t i = ∑ k, Ftilde t k * Lamtilde i k := by
  simp [pcCommon, Matrix.mul_apply]

/-- The estimated factors are `√T` times the eigenvectors. -/
example {T r : ℕ} (hrT : r ≤ T) (v : Fin T → EuclideanSpace ℝ (Fin T)) (t : Fin T) (j : Fin r) :
    pcFactors hrT v t j = Real.sqrt (T : ℝ) * v (Fin.castLE hrT j) t := rfl

/-- `V_NT` is diagonal: its off-diagonal entries vanish. -/
example {T r N : ℕ} (hrT : r ≤ T) (lam : Fin T → ℝ) (j k : Fin r) (hjk : j ≠ k) :
    eigenvalueMatrix N hrT lam j k = 0 := by
  simp [eigenvalueMatrix, Matrix.diagonal_apply_ne _ hjk]

/-- Its diagonal carries the eigenvalues of `X Xᵀ` scaled by `(N T)⁻¹`. -/
example {T r N : ℕ} (hrT : r ≤ T) (lam : Fin T → ℝ) (j : Fin r) :
    eigenvalueMatrix N hrT lam j j = ((N : ℝ) * (T : ℝ))⁻¹ * lam (Fin.castLE hrT j) := by
  simp [eigenvalueMatrix]

/-- The scaling is not dropped: at `N = T = r = 1` and eigenvalue `4`, the matrix is `4`, not
the identity. -/
example : eigenvalueMatrix (r := 1) (T := 1) 1 le_rfl (fun _ => 4) 0 0 = 4 := by
  norm_num [eigenvalueMatrix]

/-- At `N = 2`, `T = 1` the same eigenvalue gives `2`, so the scaling by `(N T)⁻¹` is real. -/
example : eigenvalueMatrix (r := 1) (T := 1) 2 le_rfl (fun _ => 4) 0 0 = 2 := by
  norm_num [eigenvalueMatrix]

/-! ### Paths of sample sizes -/

/-- The diagonal path `n ↦ (n, n)` is a path of sample sizes. -/
example : IsSizePath (fun n => n) (fun n => n) where
  tendsto_min := by
    simp only [min_self]
    exact Filter.tendsto_id

/-- A path whose second size is bounded is not one, so the condition has content. -/
example : ¬ IsSizePath (fun n => n) (fun _ => 3) := by
  intro h
  have := h.tendsto_min.eventually_ge_atTop 4
  obtain ⟨n, hn⟩ := this.exists
  omega

/-! ### Axiom audit -/

#print axioms commonComponent
#print axioms observed
#print axioms dataMatrix
#print axioms dataMatrix_eq
#print axioms pcFactors
#print axioms pcLoadings
#print axioms pcCommon
#print axioms eigenvalueMatrix
#print axioms IsSizePath
#print axioms BaiAssumptions

end Domains.Economics.FactorModel
