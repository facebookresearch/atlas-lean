/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import MathlibExt.Algebra.Homology.BranchCartanEilenbergInfinity
public import MathlibExt.Algebra.Homology.CartanEilenberg.IntSecondFamilyDerivedComparison

/-!
# The original derived display and product-total object of the branch CE model

The same actual CE record computes the ordinary right-derived second
page of the original cycles coefficient functor. Its original hyper-derived
object is the native opposite-complex homology of the same chosen total.
Zeroth cohomology vanishes through that actual comparison, so every
monic filtration grade in that degree is zero. It cannot be isomorphic
to the actual nonzero native infinity object constructed above.

These are statements about the specified actual sequence and specified
actual total. No conclusion about all sequences having an isomorphic
second page is asserted.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe u

namespace LinearMap.FiniteBranchBackwardLifts

variable (k : Type u) [Field k]

/-- The actual second page of this same unflipped CE bicomplex is
the original ordinary right-derived coefficient functor on original
cohomology, in every nonnegative resolution degree. -/
def branchCEPageTwoDerivedIso (p : ℕ) (q : ℤ) :
    letI : EnoughInjectives (CochainComplex (ModuleCat.{u} k) ℕ) :=
      CochainComplex.pairModuleCochain_enoughInjectives
    (((branchCEBicomplex k).dualResolutionTailSpectralSequence).page 2).X ((p : ℤ), q) ≅
      ((CochainComplex.zeroCyclesAbFunctor (k := k)).rightDerived p).obj
        ((branchDiskSource k).homology q) := by
  letI : EnoughInjectives (CochainComplex (ModuleCat.{u} k) ℕ) :=
    CochainComplex.pairModuleCochain_enoughInjectives
  exact (branchCartanEilenberg k).secondFamilyPageTwoDerivedIso
    (CochainComplex.zeroCyclesAbFunctor (k := k)) p q

/-- The native original hyper-derived object of the same specified CE record. -/
def branchCERightHyperDerived (n : ℤ) : Ab.{u} :=
  (CochainComplex.zeroCyclesAbFunctor (k := k)).rightHyperDerivedOfInt
    (branchDiskSource k) (branchCartanEilenberg k) n

/-- The actual chosen product-total cohomology has the original
native opposite-homology hyper-derived target, with no replacement model. -/
def branchCERightHyperDerivedIso (n : ℤ) :
    (branchCEBicomplex k).dualResolutionTotal.homology n ≅ branchCERightHyperDerived k n :=
  (CochainComplex.zeroCyclesAbFunctor (k := k)).rightMappedTotalHomologyIsoInt
    (branchDiskSource k) (branchCartanEilenberg k) n

/-- The original specified CE hyper-derived target is zero in degree zero. -/
theorem branchCERightHyperDerived_zero_isZero : IsZero (branchCERightHyperDerived k 0) :=
  (branchCEProductTotal_homology_zero_isZero k).of_iso (branchCERightHyperDerivedIso k 0).symm

/-- Every genuine monic filtration grade of the original zeroth
hyper-derived target is zero, so it cannot be the actual native infinity
object. The statement concerns any such two filtration pieces, without
requiring exhaustiveness, Hausdorffness or completeness. -/
theorem branchCEInitialPageInfinity_not_iso_homology_grade
    (F₀ F₁ : Ab.{u}) (i : F₁ ⟶ F₀) (m : F₀ ⟶ branchCERightHyperDerived k 0) [Mono m] :
    ¬ Nonempty (SpectralSequence.initialPageInfinity
      (branchCEBicomplex k).dualResolutionTailSpectralSequence (0, 0) ≅ cokernel i) := by
  rintro ⟨e⟩
  have hF : IsZero F₀ := IsZero.of_mono m (branchCERightHyperDerived_zero_isZero k)
  have hC : IsZero (cokernel i) := IsZero.of_epi (cokernel.π i) hF
  exact branchCEInitialPageInfinity_not_isZero k (hC.of_iso e)

end LinearMap.FiniteBranchBackwardLifts
