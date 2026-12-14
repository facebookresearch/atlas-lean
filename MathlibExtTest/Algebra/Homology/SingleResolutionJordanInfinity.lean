/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExtTest.Algebra.Homology.SingleResolutionJordanThree
public import MathlibExt.Algebra.Homology.CartanEilenberg.SingleInjectiveInfinity
public import Mathlib.Algebra.Category.ModuleCat.Limits
public import Mathlib.Algebra.Category.ModuleCat.Subobject

/-!
# Actual native infinity of the unbounded 𝔽₃ Jordan complex

The constructed native-self CE model has its original product total and
actual native infinite cycle/boundary quotient. That quotient reads the
same total homology, and is nonzero in column zero in every original
integer degree. The actual original-tail filtration proves native weak
convergence without an input convergence certificate.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits HomologicalComplex HomologicalComplex₂

namespace MathlibExtTest.SingleResolutionJordanThree

local notation "F" => 𝟭 (ModuleCat K)
local notation "hColumn" =>
  CochainComplex.InjectiveCartanEilenbergResolutionInt.ofSelf_mapped_singleSupport complex F
local notation "hneg" => fun i r hr => hColumn i r (ne_of_lt hr)
local notation "M" => F.op.mapBicomplexInt Q.bicomplex

/-- The actual infinite subquotient reads homology of the same original mapped total. -/
def nativeInfinityTotalIso (q : ℤ) :
    SpectralSequence.initialPageInfinity sequence (0, q) ≅
      (F.rightMappedTotalInt complex Q).homology q :=
  CochainComplex.InjectiveCartanEilenbergResolutionInt.ofSelf_nativeInfinityTotalIso complex F q

/-- Its native stationary second-page reader retains the original nonzero Jordan homology. -/
def nativeInfinityJordanIso (q : ℤ) :
    SpectralSequence.initialPageInfinity sequence (0, q) ≅ complex.homology q :=
  sequence.firstIntervalInfinityIsoAt 0 0 (singleColumnKernelFirstInterval M hColumn)
      (0, q) 2 (by omega) (by omega) ≪≫ pageTwoZeroIso q

theorem nativeInfinity_not_isZero (q : ℤ) :
    ¬ IsZero (SpectralSequence.initialPageInfinity sequence (0, q)) := by
  intro h
  exact complex_homology_not_isZero q (h.of_iso (nativeInfinityJordanIso q).symm)

theorem nativeOriginalTotalHomology_not_isZero (q : ℤ) :
    ¬ IsZero ((F.rightMappedTotalInt complex Q).homology q) := by
  intro h
  exact nativeInfinity_not_isZero q (h.of_iso (nativeInfinityTotalIso q))

/-- Native weak convergence uses the actual original-tail image filtration on this total. -/
example :
    ∃ G : ∀ n : ℤ, Filtration ((F.rightMappedTotalInt complex Q).homology n) (OrderDual ℤ),
      ∀ p q : ℤ, Nonempty
        (SpectralSequence.initialPageInfinity sequence (p, q) ≅
          cokernel ((G (p + q)).diagram.map (productTotalHomologyStepIndex p))) :=
  CochainComplex.InjectiveCartanEilenbergResolutionInt.ofSelf_nativeWeakConvergence complex F

end MathlibExtTest.SingleResolutionJordanThree
