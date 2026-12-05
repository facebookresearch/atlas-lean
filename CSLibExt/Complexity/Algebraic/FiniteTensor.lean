/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.Algebraic.MatrixMultiplicationExponent

/-!
# Finite trilinear tensors and their operations

Finite-dimensional trilinear tensors over a field, with explicit coordinate dimensions: the
diagonal tensors, restriction and factorwise isomorphism, and the block direct sum, the grouped
tensor product and the tensor powers on which Strassen's asymptotic spectrum is built. The
coefficient lemmas give each operation on coordinates: the direct sum copies the two summands
into its two diagonal blocks and is zero on a mixed block (first coordinate from the first
summand, the other two from the second), the product multiplies the coefficients of its two
factors, and the zeroth power is the one-dimensional unit tensor.

Sources: V. Strassen, "The asymptotic spectrum of tensors", Journal für die reine und angewandte
Mathematik 384 (1988), 102–152; M. Christandl, P. Vrana and J. Zuiddam, "Universal points in
the asymptotic spectrum of tensors", Journal of the American Mathematical Society 36 (2023),
arXiv:1709.07851, §§1.1–1.2.
-/

set_option autoImplicit false

@[expose] public section

open scoped BigOperators TensorProduct
open Cslib.Complexity.Algebraic.MatrixMultiplicationExponent

namespace Cslib.Complexity.Algebraic.AsymptoticSpectrum

universe u

/-- **Finite trilinear tensor.** A trilinear tensor over a field `K` together with its three
coordinate dimensions: an element of `(K^a ⊗ K^b) ⊗ K^c` for `a = leftDim`, `b = middleDim` and
`c = rightDim`. -/
structure FiniteTensor (K : Type u) [Field K] where
  leftDim : ℕ
  middleDim : ℕ
  rightDim : ℕ
  value : TrilinearTensor K (Fin leftDim) (Fin middleDim) (Fin rightDim)

/-- **Diagonal tensor.** The diagonal tensor `⟨r⟩ = ∑_{i < r} e_i ⊗ e_i ⊗ e_i` with `r`
summands, in `(K^r ⊗ K^r) ⊗ K^r`. -/
noncomputable def diagonalTensor (K : Type u) [Field K] (r : ℕ) : FiniteTensor K :=
  ⟨r, r, r, ∑ i : Fin r,
    (Pi.single i (1 : K) ⊗ₜ[K] Pi.single i (1 : K)) ⊗ₜ[K] Pi.single i (1 : K)⟩

/-- **Restriction of tensors.** `S` is a restriction of `T` when `S = (a ⊗ b ⊗ c) T` for linear
maps `a`, `b`, `c` from the three coordinate spaces of `T` to those of `S`. -/
def IsRestriction {K : Type u} [Field K] (S T : FiniteTensor K) : Prop :=
  ∃ a : (Fin T.leftDim → K) →ₗ[K] (Fin S.leftDim → K),
    ∃ b : (Fin T.middleDim → K) →ₗ[K] (Fin S.middleDim → K),
      ∃ c : (Fin T.rightDim → K) →ₗ[K] (Fin S.rightDim → K),
        TensorProduct.map (TensorProduct.map a b) c T.value = S.value

/-- **Isomorphic tensors.** `S` and `T` are isomorphic when `T = (a ⊗ b ⊗ c) S` for linear
isomorphisms `a`, `b`, `c` between their coordinate spaces. -/
def IsIsomorphic {K : Type u} [Field K] (S T : FiniteTensor K) : Prop :=
  ∃ a : (Fin S.leftDim → K) ≃ₗ[K] (Fin T.leftDim → K),
    ∃ b : (Fin S.middleDim → K) ≃ₗ[K] (Fin T.middleDim → K),
      ∃ c : (Fin S.rightDim → K) ≃ₗ[K] (Fin T.rightDim → K),
        TensorProduct.map (TensorProduct.map a.toLinearMap b.toLinearMap)
          c.toLinearMap S.value = T.value

/-- **Direct sum of tensors.** The block direct sum `S ⊕ T`, with dimensions added factorwise:
its coefficient array copies `S` into the block of the first coordinates in all three factors
and `T` into the block of the last coordinates, and is zero on every mixed block. -/
noncomputable def tensorDirectSum {K : Type u} [Field K]
    (S T : FiniteTensor K) : FiniteTensor K :=
  ⟨S.leftDim + T.leftDim, S.middleDim + T.middleDim, S.rightDim + T.rightDim,
    (trilinearTensorCoefficients K _ _ _).symm fun a b c ↦
      match finSumFinEquiv.symm a, finSumFinEquiv.symm b, finSumFinEquiv.symm c with
      | Sum.inl i, Sum.inl j, Sum.inl k =>
        trilinearTensorCoefficients K _ _ _ S.value i j k
      | Sum.inr i, Sum.inr j, Sum.inr k =>
        trilinearTensorCoefficients K _ _ _ T.value i j k
      | _, _, _ => 0⟩

/-- **Tensor product of tensors.** The product `S ⊗ T` with the two left, the two middle and
the two right factors grouped together, so dimensions multiply factorwise: its coefficient at
`((i, i'), (j, j'), (k, k'))` is `S_{i j k} T_{i' j' k'}`. -/
noncomputable def tensorProduct {K : Type u} [Field K]
    (S T : FiniteTensor K) : FiniteTensor K :=
  ⟨S.leftDim * T.leftDim, S.middleDim * T.middleDim, S.rightDim * T.rightDim,
    (trilinearTensorCoefficients K _ _ _).symm fun a b c ↦
      let i := finProdFinEquiv.symm a
      let j := finProdFinEquiv.symm b
      let k := finProdFinEquiv.symm c
      trilinearTensorCoefficients K _ _ _ S.value i.1 j.1 k.1 *
        trilinearTensorCoefficients K _ _ _ T.value i.2 j.2 k.2⟩

/-- **Tensor power.** The power `T^{⊗ n}`, with the one-dimensional unit tensor `⟨1⟩` as the
zeroth power and `T^{⊗ (n + 1)} = T^{⊗ n} ⊗ T`. -/
noncomputable def tensorPower {K : Type u} [Field K]
    (T : FiniteTensor K) : ℕ → FiniteTensor K
  | 0 => diagonalTensor K 1
  | n + 1 => tensorProduct (tensorPower T n) T

/-! ### Coefficients

The coefficient of `⟨r⟩` at `(i, j, k)` is `1` when `i = j = k` and `0` otherwise. The direct
sum `S ⊕ T` has the coefficients of `S` on its first diagonal block, those of `T` on its second
one, and `0` on a mixed block. The coefficient of `S ⊗ T` at grouped coordinates is the product
of the coefficients of the factors. The zeroth tensor power is `⟨1⟩`. -/

theorem diagonalTensor_coeff (K : Type u) [Field K] (r : ℕ) (i j k : Fin r) :
    trilinearTensorCoefficients K _ _ _ (diagonalTensor K r).value i j k =
      if i = j ∧ j = k then 1 else 0 := by
  classical
  change trilinearTensorCoefficients K (Fin r) (Fin r) (Fin r)
      (∑ l : Fin r, (Pi.single l (1 : K) ⊗ₜ[K] Pi.single l (1 : K)) ⊗ₜ[K] Pi.single l (1 : K))
      i j k = _
  rw [map_sum]
  simp only [Finset.sum_apply, trilinearTensorCoefficients_tmul, Pi.single_apply]
  by_cases hij : i = j <;> by_cases hjk : j = k <;> subst_vars <;> simp [*]

@[simp] theorem tensorDirectSum_coeff_castAdd {K : Type u} [Field K] (S T : FiniteTensor K)
    (i : Fin S.leftDim) (j : Fin S.middleDim) (k : Fin S.rightDim) :
    trilinearTensorCoefficients K _ _ _ (tensorDirectSum S T).value
        (Fin.castAdd T.leftDim i) (Fin.castAdd T.middleDim j) (Fin.castAdd T.rightDim k) =
      trilinearTensorCoefficients K _ _ _ S.value i j k := by
  simp only [tensorDirectSum]
  erw [LinearEquiv.apply_symm_apply]
  simp

@[simp] theorem tensorDirectSum_coeff_natAdd {K : Type u} [Field K] (S T : FiniteTensor K)
    (i : Fin T.leftDim) (j : Fin T.middleDim) (k : Fin T.rightDim) :
    trilinearTensorCoefficients K _ _ _ (tensorDirectSum S T).value
        (Fin.natAdd S.leftDim i) (Fin.natAdd S.middleDim j) (Fin.natAdd S.rightDim k) =
      trilinearTensorCoefficients K _ _ _ T.value i j k := by
  simp only [tensorDirectSum]
  erw [LinearEquiv.apply_symm_apply]
  simp

@[simp] theorem tensorDirectSum_coeff_castAdd_natAdd_natAdd {K : Type u} [Field K]
    (S T : FiniteTensor K) (i : Fin S.leftDim) (j : Fin T.middleDim) (k : Fin T.rightDim) :
    trilinearTensorCoefficients K _ _ _ (tensorDirectSum S T).value
        (Fin.castAdd T.leftDim i) (Fin.natAdd S.middleDim j) (Fin.natAdd S.rightDim k) = 0 := by
  simp only [tensorDirectSum]
  erw [LinearEquiv.apply_symm_apply]
  simp

@[simp] theorem tensorProduct_coeff {K : Type u} [Field K] (S T : FiniteTensor K)
    (i : Fin S.leftDim) (i' : Fin T.leftDim) (j : Fin S.middleDim) (j' : Fin T.middleDim)
    (k : Fin S.rightDim) (k' : Fin T.rightDim) :
    trilinearTensorCoefficients K _ _ _ (tensorProduct S T).value
        (finProdFinEquiv (i, i')) (finProdFinEquiv (j, j')) (finProdFinEquiv (k, k')) =
      trilinearTensorCoefficients K _ _ _ S.value i j k *
        trilinearTensorCoefficients K _ _ _ T.value i' j' k' := by
  simp only [tensorProduct]
  erw [LinearEquiv.apply_symm_apply]
  simp

@[simp] theorem tensorPower_zero {K : Type u} [Field K] (T : FiniteTensor K) :
    tensorPower T 0 = diagonalTensor K 1 :=
  rfl

theorem tensorPower_succ {K : Type u} [Field K] (T : FiniteTensor K) (n : ℕ) :
    tensorPower T (n + 1) = tensorProduct (tensorPower T n) T :=
  rfl

end Cslib.Complexity.Algebraic.AsymptoticSpectrum
