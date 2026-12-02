/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Complexity.Algebraic.MatrixMultiplicationExponent

set_option autoImplicit false

@[expose] public section

open scoped BigOperators TensorProduct NNReal
open Cslib.Complexity.Algebraic.MatrixMultiplicationExponent

namespace Cslib.Complexity.Algebraic.AsymptoticSpectrum

universe u

/-- A finite-dimensional trilinear tensor with specified coordinate dimensions. -/
structure FiniteTensor (K : Type u) [Field K] where
  leftDim : ℕ
  middleDim : ℕ
  rightDim : ℕ
  value : TrilinearTensor K (Fin leftDim) (Fin middleDim) (Fin rightDim)

/-- The diagonal tensor with `r` summands. -/
noncomputable def diagonalTensor (K : Type u) [Field K] (r : ℕ) : FiniteTensor K :=
  ⟨r, r, r, ∑ i : Fin r,
    (Pi.single i (1 : K) ⊗ₜ[K] Pi.single i (1 : K)) ⊗ₜ[K] Pi.single i (1 : K)⟩

/-- `S` is a restriction of `T` by linear maps on the three factors. -/
def IsRestriction {K : Type u} [Field K] (S T : FiniteTensor K) : Prop :=
  ∃ a : (Fin T.leftDim → K) →ₗ[K] (Fin S.leftDim → K),
    ∃ b : (Fin T.middleDim → K) →ₗ[K] (Fin S.middleDim → K),
      ∃ c : (Fin T.rightDim → K) →ₗ[K] (Fin S.rightDim → K),
        TensorProduct.map (TensorProduct.map a b) c T.value = S.value

/-- Factorwise linear isomorphism of tensors, including their ambient spaces. -/
def IsIsomorphic {K : Type u} [Field K] (S T : FiniteTensor K) : Prop :=
  ∃ a : (Fin S.leftDim → K) ≃ₗ[K] (Fin T.leftDim → K),
    ∃ b : (Fin S.middleDim → K) ≃ₗ[K] (Fin T.middleDim → K),
      ∃ c : (Fin S.rightDim → K) ≃ₗ[K] (Fin T.rightDim → K),
        TensorProduct.map (TensorProduct.map a.toLinearMap b.toLinearMap)
          c.toLinearMap S.value = T.value

/-- The direct sum, with coefficients supported on the two diagonal blocks. -/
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

/-- The tensor product with the two left, middle and right factors grouped together. -/
noncomputable def tensorProduct {K : Type u} [Field K]
    (S T : FiniteTensor K) : FiniteTensor K :=
  ⟨S.leftDim * T.leftDim, S.middleDim * T.middleDim, S.rightDim * T.rightDim,
    (trilinearTensorCoefficients K _ _ _).symm fun a b c ↦
      let i := finProdFinEquiv.symm a
      let j := finProdFinEquiv.symm b
      let k := finProdFinEquiv.symm c
      trilinearTensorCoefficients K _ _ _ S.value i.1 j.1 k.1 *
        trilinearTensorCoefficients K _ _ _ T.value i.2 j.2 k.2⟩

/-- Tensor powers, with the one-dimensional unit as the zeroth power. -/
noncomputable def tensorPower {K : Type u} [Field K]
    (T : FiniteTensor K) : ℕ → FiniteTensor K
  | 0 => diagonalTensor K 1
  | n + 1 => tensorProduct (tensorPower T n) T

/-- The spectrum and asymptotic rank data specified by the tensor definitions. Maps on
isomorphism classes are represented by maps constant on factorwise linear isomorphisms. -/
structure AsymptoticSpectrumData (K : Type u) [Field K] where
  spectrum : Set (FiniteTensor K → ℝ≥0)
  spectrum_spec : ∀ f : FiniteTensor K → ℝ≥0, f ∈ spectrum ↔
    (∀ S T, IsIsomorphic S T → f S = f T) ∧
    (∀ S T, IsRestriction S T → f S ≤ f T) ∧
    (∀ S T, f (tensorProduct S T) = f S * f T) ∧
    (∀ S T, f (tensorDirectSum S T) = f S + f T) ∧
    (∀ r : ℕ, f (diagonalTensor K r) = r)
  subrank : FiniteTensor K → ℕ
  subrank_spec : ∀ T,
    IsRestriction (diagonalTensor K (subrank T)) T ∧
      ∀ r : ℕ, IsRestriction (diagonalTensor K r) T → r ≤ subrank T
  asymptoticRank : FiniteTensor K → ℝ≥0
  asymptoticRank_spec : ∀ T,
    Filter.Tendsto
      (fun n : ℕ ↦ Real.rpow (tensorRank (tensorPower T (n + 1)).value : ℝ)
        (1 / ((n + 1 : ℕ) : ℝ)))
      Filter.atTop (nhds (asymptoticRank T : ℝ))
  asymptoticSubrank : FiniteTensor K → ℝ≥0
  asymptoticSubrank_spec : ∀ T,
    Filter.Tendsto
      (fun n : ℕ ↦ Real.rpow (subrank (tensorPower T (n + 1)) : ℝ)
        (1 / ((n + 1 : ℕ) : ℝ)))
      Filter.atTop (nhds (asymptoticSubrank T : ℝ))

/-- Strassen's asymptotic spectrum consists of the nonnegative real-valued maps on
isomorphism classes of finite-dimensional tensors over a field that are monotone under
restriction, multiplicative under tensor product, additive under direct sum, and send the
diagonal tensor with `r` summands to `r`. Subrank is the largest diagonal tensor restricting
to a tensor. Asymptotic rank and asymptotic subrank are the limits of the positive tensor
powers' ranks and subranks, respectively, raised to the reciprocal of the power.

Sources: V. Strassen, "The asymptotic spectrum of tensors", Journal für die reine und
angewandte Mathematik 384 (1988), 102–152; M. Christandl, P. Vrana and J. Zuiddam,
"Universal points in the asymptotic spectrum of tensors", Journal of the American
Mathematical Society 36 (2023), arXiv:1709.07851. -/
def_wanted strassenAsymptoticSpectrum (K : Type u) [Field K] : AsymptoticSpectrumData K

end Cslib.Complexity.Algebraic.AsymptoticSpectrum
