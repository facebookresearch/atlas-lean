/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Category.ModuleCat.TorKernelComparison
public import MathlibExtTest.Algebra.Homology.PolynomialSquareZeroKernelCoefficientTests
public import Mathlib.Algebra.Polynomial.Basis

/-!
# The original nonflat polynomial coefficient map and its first derived obstruction

The published coefficient evaluation sends `X` to the nonzero square-zero
element of `ℤ ⊕ ZMod 4`. It is surjective, and the original polynomial
module is projective. The canonical first Tor and scalar-extension derived
objects therefore identify with their actual kernel-comparison kernels.

The polynomial augmentation has projective target and zero first Tor even
for these nonflat coefficients. Its comparison kernel is consequently zero.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.LeftDerivedDelta
open MathlibExtTest.PolynomialSquareZeroKernelCoefficients

attribute [local instance] CochainComplex.HomComplex.Cochain.extendScalars_additive

namespace MathlibExtTest.PolynomialSquareZeroTorKernel

def coefficientMap : P ⟶ T := ModuleCat.ofHom coefficient.toLinearMap
def augmentationMap : P ⟶ Z := ModuleCat.ofHom polynomialAugmentation.toLinearMap

theorem coefficientMap_surjective : Function.Surjective coefficientMap := by
  intro s
  obtain ⟨n, hn⟩ := ZMod.intCast_surjective s.snd
  refine ⟨Polynomial.C s.fst + Polynomial.C n * Polynomial.X, ?_⟩
  change coefficient (Polynomial.C s.fst + Polynomial.C n * Polynomial.X) = s
  apply TrivSqZeroExt.ext
  · simp [coefficient, nilpotent]
  · simp [coefficient, nilpotent, zsmul_eq_mul, hn]

instance coefficientMap_epi : Epi coefficientMap :=
  (ModuleCat.epi_iff_surjective coefficientMap).2 coefficientMap_surjective

instance polynomialProjective : Projective P :=
  ModuleCat.projective_of_free (Polynomial.basisMonomials ℤ)

instance augmentationMap_epi : Epi augmentationMap := by
  apply (ModuleCat.epi_iff_surjective augmentationMap).2
  intro z
  exact ⟨Polynomial.C z, by simp [augmentationMap, polynomialAugmentation]⟩

def originalTorKernelIso :
    ((Tor M 1).obj T).obj T ≅
      kernel (kernelComparison coefficientMap ((tensoringLeft M).obj T)) :=
  torFirstKernelComparisonIso T coefficientMap

@[reassoc]
theorem originalTorKernelIso_hom_ι :
    originalTorKernelIso.hom ≫
        kernel.ι (kernelComparison coefficientMap ((tensoringLeft M).obj T)) =
      kernelComparisonDelta ((tensoringLeft M).obj T) coefficientMap :=
  torFirstKernelComparisonIso_hom_ι T coefficientMap

abbrev σ : ℤ →+* S := algebraMap ℤ S

def originalScalarDerivedKernelIso :
    ((ModuleCat.extendScalars σ).leftDerived 1).obj T ≅
      kernel (kernelComparison coefficientMap (ModuleCat.extendScalars σ)) :=
  ModuleCat.extendScalarsFirstDerivedKernelIso σ coefficientMap

theorem augmentationComparisonKernel_isZero :
    IsZero (kernel (kernelComparison augmentationMap ((tensoringLeft M).obj T))) := by
  haveI integerProjective : Projective Z := by infer_instance
  exact IsZero.of_iso (isZero_Tor_succ_of_projective M T Z 0)
    (torFirstKernelComparisonIso T augmentationMap).symm

example : PreservesLimit (parallelPair augmentationMap 0) ((tensoringLeft M).obj T) :=
  (preservesKernel_iff_isZero_kernelComparison_kernel ((tensoringLeft M).obj T)
    augmentationMap).2 augmentationComparisonKernel_isZero

example : PreservesLimit (parallelPair coefficientMap 0) ((tensoringLeft M).obj T) ↔
    IsZero (((Tor M 1).obj T).obj T) :=
  preservesKernel_iff_isZero_firstDerived ((tensoringLeft M).obj T) coefficientMap

end MathlibExtTest.PolynomialSquareZeroTorKernel
