/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.Hochschild.EulerianConnesWeights
public import MathlibExt.CategoryTheory.Linear.GeneralizedEigenKernel

/-!
# Scaled convolution and lambda transport through Connes boundary

The existing normalized convolution equation gives an actual scaled intertwiner with
scalar `algebraMap ℚ k a`. Positive-integer lambda operations give scalar `m`. Their
native generalized eigen-kernel restrictions retain the factor in every shifted power.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

universe u v

namespace ModuleCat.Algebra.Hochschild.Symmetric

variable (k : Type u) [CommRing k] [Algebra ℚ k]
  (A : Type v) [CommRing A] [Algebra k A]

local notation "Q" => ModuleCat.Algebra.Hochschild.quotientCarrier k A
local notation "N" n => ModuleCat.of k (A ⊗[k] TensorPower k n Q)

/-- The existing normalized convolution on the actual degree-`n` chain object. -/
def normalizedConvolutionEnd (n : ℕ) (a : ℚ) : End (N n) :=
  End.of (ModuleCat.ofHom (normalizedConvolutionOperator k A A n a))

/-- The actual convolution and Connes maps satisfy their old scaled equation. -/
theorem normalizedConvolution_connes_intertwining (n : ℕ) (a : ℚ) :
    NonUnital.normalizedBoundary k A n ≫ (normalizedConvolutionEnd k A (n + 1) a).asHom =
      algebraMap ℚ k a •
        ((normalizedConvolutionEnd k A n a).asHom ≫ NonUnital.normalizedBoundary k A n) := by
  apply ModuleCat.hom_ext
  exact normalizedConvolution_connesBoundary k A n a

/-- Shifted powers of convolution retain the full power of the scaling parameter. -/
theorem normalizedConvolution_connes_shift_pow (n : ℕ) (a : ℚ) (r : k) (q : ℕ) :
    NonUnital.normalizedBoundary k A n ≫
        ((normalizedConvolutionEnd k A (n + 1) a - (algebraMap ℚ k a * r) • 1) ^ q).asHom =
      (algebraMap ℚ k a) ^ q •
        (((normalizedConvolutionEnd k A n a - r • 1) ^ q).asHom ≫
          NonUnital.normalizedBoundary k A n) :=
  CategoryTheory.Linear.shifted_pow_of_scaled_intertwining _ _ _ _
    (normalizedConvolution_connes_intertwining k A n a) r q

/-- Native kernel restriction for the actual convolution-scaled Connes operator. -/
def normalizedConvolutionConnesEigenKernel (n : ℕ) (a : ℚ) (r : k) (q : ℕ) :
    CategoryTheory.Linear.generalizedEigenKernel (normalizedConvolutionEnd k A n a) r q ⟶
      CategoryTheory.Linear.generalizedEigenKernel (normalizedConvolutionEnd k A (n + 1) a)
        (algebraMap ℚ k a * r) q :=
  CategoryTheory.Linear.scaledEigenKernelMap _ _ _ _
    (normalizedConvolution_connes_intertwining k A n a) r q

/-- The kernel restriction retains the actual Connes boundary on chains. -/
@[reassoc (attr := simp)]
theorem normalizedConvolutionConnesEigenKernel_ι (n : ℕ) (a : ℚ) (r : k) (q : ℕ) :
    normalizedConvolutionConnesEigenKernel k A n a r q ≫
        kernel.ι ((normalizedConvolutionEnd k A (n + 1) a - (algebraMap ℚ k a * r) • 1) ^ q).asHom =
      kernel.ι ((normalizedConvolutionEnd k A n a - r • 1) ^ q).asHom ≫
        NonUnital.normalizedBoundary k A n :=
  CategoryTheory.Linear.scaledEigenKernelMap_ι _ _ _ _ _ _ _

/-- The positive-integer lambda operation as an endomorphism of the original chain object. -/
def normalizedIntegerLambdaEnd (n m : ℕ) (hm : 0 < m) : End (N n) :=
  End.of (ModuleCat.ofHom (TensorPower.coefficientTrueIntegerLambdaOperator
    (k := k) (M := A) (V := Q) n m hm))

/-- The lambda scaling is earned from the old Connes formula, with its integer parameter. -/
theorem normalizedIntegerLambda_connes_intertwining (n m : ℕ) (hm : 0 < m) :
    NonUnital.normalizedBoundary k A n ≫ (normalizedIntegerLambdaEnd k A (n + 1) m hm).asHom =
      (m : k) • ((normalizedIntegerLambdaEnd k A n m hm).asHom ≫
        NonUnital.normalizedBoundary k A n) := by
  apply ModuleCat.hom_ext
  exact normalizedTrueIntegerLambda_connesBoundary k A n m hm

/-- Lambda transports the eigenvalue by multiplication by `m`, for every kernel exponent. -/
def normalizedIntegerLambdaConnesEigenKernel (n m : ℕ) (hm : 0 < m) (r : k) (q : ℕ) :
    CategoryTheory.Linear.generalizedEigenKernel (normalizedIntegerLambdaEnd k A n m hm) r q ⟶
      CategoryTheory.Linear.generalizedEigenKernel (normalizedIntegerLambdaEnd k A (n + 1) m hm)
        ((m : k) * r) q :=
  CategoryTheory.Linear.scaledEigenKernelMap _ _ _ _
    (normalizedIntegerLambda_connes_intertwining k A n m hm) r q

end ModuleCat.Algebra.Hochschild.Symmetric
