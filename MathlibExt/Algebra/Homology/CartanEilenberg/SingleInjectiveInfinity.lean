/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.CartanEilenberg.SingleInjectiveInt
public import MathlibExt.Algebra.Homology.SingleColumnProductTotalInfinity

/-!
# Actual native infinity readers of the constructed single CE model

The canonical native-self CE constructor earns its actual one-column
support and total. Applying the single-column infinity theorem retains the
same constructed Q, cellwise image, actual original total and its actual
homology-image filtration. No unrestricted CE convergence criterion is used.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits HomologicalComplex HomologicalComplex₂

universe uC vC uD vD

namespace CochainComplex.InjectiveCartanEilenbergResolutionInt

variable {C : Type uC} [Category.{vC} C] [Abelian C] [∀ X : C, Injective X]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  [LocallySmall.{vD} D] [WellPowered.{vD} D]
  [HasWidePullbacks.{vD} D] [HasCoproducts.{vD} D]
  (A : CochainComplex C ℤ) (F : C ⥤ D) [F.Additive]

local notation "Q" => ofSelf A
local notation "M" => F.op.mapBicomplexInt Q.bicomplex
local notation "hColumn" => ofSelf_mapped_singleSupport A F
local notation "hneg" => fun i r hr => hColumn i r (ne_of_lt hr)
local notation "S" => productTotalKernelSpectralSequence M hneg

/-- The actual native infinite object of the constructed Q reads
cohomology of its same original mapped product total. -/
def ofSelf_nativeInfinityTotalIso (q : ℤ) :
    SpectralSequence.initialPageInfinity S (0, q) ≅
      (F.rightMappedTotalInt A Q).homology q :=
  singleColumnNativeInfinityTotalIso M hColumn q

/-- The native infinity reader retains the constructed-Q right hyper-derived object. -/
def ofSelf_nativeInfinityHyperDerivedIso (q : ℤ) :
    SpectralSequence.initialPageInfinity S (0, q) ≅ F.rightHyperDerivedOfInt A Q q :=
  ofSelf_nativeInfinityTotalIso A F q ≪≫ F.rightMappedTotalHomologyIsoInt A Q q

/-- Every native infinite page term is the actual original-total homology-image graded cokernel. -/
def ofSelf_nativeInfinityGradedIso (p q : ℤ) :
    SpectralSequence.initialPageInfinity S (p, q) ≅
      cokernel (productTotalHomologyStep M hneg p (p + q)) :=
  singleColumnNativeInfinityGradedIso M hColumn p q

/-- Native weak convergence is proved for the constructed single-resolution Q
to the same actual mapped-total homology and its actual original-tail filtration. -/
theorem ofSelf_nativeWeakConvergence :
    ∃ G : ∀ n : ℤ, Filtration ((F.rightMappedTotalInt A Q).homology n) (OrderDual ℤ),
      ∀ p q : ℤ, Nonempty
        (SpectralSequence.initialPageInfinity S (p, q) ≅
          cokernel ((G (p + q)).diagram.map (productTotalHomologyStepIndex p))) :=
  singleColumnProductTotal_weaklyConverges M hColumn

end CochainComplex.InjectiveCartanEilenbergResolutionInt
