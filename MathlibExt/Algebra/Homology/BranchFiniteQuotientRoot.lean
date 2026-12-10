/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import MathlibExt.Algebra.Homology.BranchFirstQuotientRootEvaluation

/-!
# The shared root in the actual native product-tail infinity object

Every original finite-quotient cycle projects to the same original first
quotient class. Equality of those first quotient elements is earned from
the actual later-tail degree image and the actual cokernel equation. The
independent root evaluator proves that the common class is nonzero.
The original physical stage/image comparison then places that root in
every native finite cycle stage. All actual incoming maps vanish, so the
root survives in the genuine native infinity quotient.

This module concerns the actual raw coefficient bicomplex. A comparison
with the constructed Cartan–Eilenberg bicomplex is a further structural
obligation. No Cartan–Eilenberg or weak-convergence conclusion is claimed.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe u

namespace LinearMap.FiniteBranchBackwardLifts

variable (k : Type u) [Field k]

/-- The difference of any two original partial total solutions belongs
to the original next tail in degree zero: every original coordinate
below its cutoff is zero. -/
theorem branchPartialTotalElement_difference_next_tail (t : ℕ) :
    ∃ z : ((branchProductBicomplex k).dualResolutionTail (0 + 1)).X 0,
      ((branchProductBicomplex k).dualResolutionTailMap 0 (0 + 1) (by omega)).f 0 z =
        branchPartialTotalElement k t - branchPartialTotalElement k 0 := by
  apply (branchProductBicomplex k).dualResolutionTailDegree_exists_lift_of_below_zero
    0 (0 + 1) 0 (by omega)
  intro q r h hr
  by_cases hrneg : r < 0
  · rw [(branchProductBicomplex k).dualResolutionTailDegreeProjection_eq_zero
      0 q r 0 h hrneg]
    rfl
  · obtain rfl : r = 0 := by omega
    obtain rfl : q = 0 := by omega
    rw [map_sub, branchPartialTotalElement_root, branchPartialTotalElement_root, sub_self]

/-- Every original partial total solution has exactly the same
element in the original first quotient. This is the actual cokernel
relation, not an identification with a separate coordinate model. -/
theorem branchPartialTotalElement_first_quotient_eq (t : ℕ) :
    (cokernel.π ((branchProductBicomplex k).dualResolutionTailMap 0 (0 + 1) (by omega))).f 0
        (branchPartialTotalElement k t) =
      (cokernel.π ((branchProductBicomplex k).dualResolutionTailMap 0 (0 + 1) (by omega))).f 0
        (branchPartialTotalElement k 0) := by
  obtain ⟨z, hz⟩ := branchPartialTotalElement_difference_next_tail k t
  have hc := HomologicalComplex.congr_hom
    (cokernel.condition ((branchProductBicomplex k).dualResolutionTailMap 0 (0 + 1) (by omega))) 0
  have hc' : ((branchProductBicomplex k).dualResolutionTailMap 0 (0 + 1) (by omega)).f 0 ≫
      (cokernel.π ((branchProductBicomplex k).dualResolutionTailMap 0 (0 + 1) (by omega))).f 0 = 0 := by
    simpa only [HomologicalComplex.comp_f, HomologicalComplex.zero_f_apply] using hc
  have hzero :
      (cokernel.π ((branchProductBicomplex k).dualResolutionTailMap 0 (0 + 1) (by omega))).f 0
        (branchPartialTotalElement k t - branchPartialTotalElement k 0) = 0 := by
    rw [← hz]
    exact ConcreteCategory.congr_hom hc' z
  exact sub_eq_zero.mp (by simpa only [map_sub] using hzero)

/-- The actual finite-to-first quotient map retains the actual
original quotient projection from the same upper tail. -/
@[reassoc]
theorem branchFiniteQuotientToFirstLayer_π (t : ℕ) :
    cokernel.π ((branchProductBicomplex k).dualResolutionTailMap
        0 (0 + (1 + (t : ℤ))) (by omega)) ≫
      (branchProductBicomplex k).dualResolutionFiniteQuotientToFirstLayer
        0 (1 + (t : ℤ)) (by omega) =
    cokernel.π ((branchProductBicomplex k).dualResolutionTailMap 0 (0 + 1) (by omega)) := by
  simp only [HomologicalComplex₂.dualResolutionFiniteQuotientToFirstLayer,
    cokernel.map, cokernel.π_desc, Category.id_comp]

/-- Every actual finite quotient element projects to the original
first quotient element of the common leading root. -/
theorem branchFiniteQuotientElement_to_first (t : ℕ) :
    ((branchProductBicomplex k).dualResolutionFiniteQuotientToFirstLayer
        0 (1 + (t : ℤ)) (by omega)).f 0 (branchFiniteQuotientElement k t) =
      branchFiniteQuotientElement k 0 := by
  have hπ := HomologicalComplex.congr_hom (branchFiniteQuotientToFirstLayer_π k t) 0
  have h := ConcreteCategory.congr_hom hπ (branchPartialTotalElement k t)
  change ((branchProductBicomplex k).dualResolutionFiniteQuotientToFirstLayer
        0 (1 + (t : ℤ)) (by omega)).f 0 (branchFiniteQuotientElement k t) =
    (cokernel.π ((branchProductBicomplex k).dualResolutionTailMap 0 (0 + 1) (by omega))).f 0
      (branchPartialTotalElement k t) at h
  exact h.trans (branchPartialTotalElement_first_quotient_eq k t)

/-- The same actual quotient map takes the native cycle to the
original first-quotient native cycle, by the original monic cycle inclusion. -/
theorem branchFiniteQuotientCycle_to_first (t : ℕ) :
    HomologicalComplex.cyclesMap
      ((branchProductBicomplex k).dualResolutionFiniteQuotientToFirstLayer
        0 (1 + (t : ℤ)) (by omega)) 0 (branchFiniteQuotientCycle k t) =
      branchFiniteQuotientCycle k 0 := by
  let Q := (branchProductBicomplex k).dualResolutionFiniteTailQuotient 0 1 (by omega)
  apply (AddCommGrpCat.mono_iff_injective (Q.iCycles 0)).mp inferInstance
  have h := ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i
    ((branchProductBicomplex k).dualResolutionFiniteQuotientToFirstLayer
      0 (1 + (t : ℤ)) (by omega)) 0) (branchFiniteQuotientCycle k t)
  change Q.iCycles 0 (HomologicalComplex.cyclesMap
      ((branchProductBicomplex k).dualResolutionFiniteQuotientToFirstLayer
        0 (1 + (t : ℤ)) (by omega)) 0 (branchFiniteQuotientCycle k t)) =
    ((branchProductBicomplex k).dualResolutionFiniteQuotientToFirstLayer
      0 (1 + (t : ℤ)) (by omega)).f 0
      (((branchProductBicomplex k).dualResolutionFiniteTailQuotient
        0 (1 + (t : ℤ)) (by omega)).iCycles 0 (branchFiniteQuotientCycle k t)) at h
  rw [h, branchFiniteQuotientCycle_i, branchFiniteQuotientElement_to_first,
    branchFiniteQuotientCycle_i]

/-- Every actual finite quotient cohomology class maps to the same
nonzero original first-quotient class. The native homology projection
naturality and the actual cycle equality earn this transition-image fact. -/
theorem branchFiniteQuotientClass_to_first (t : ℕ) :
    HomologicalComplex.homologyMap
      ((branchProductBicomplex k).dualResolutionFiniteQuotientToFirstLayer
        0 (1 + (t : ℤ)) (by omega)) 0 (branchFiniteQuotientClass k t) =
      branchFiniteQuotientClass k 0 := by
  have h := ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality
    ((branchProductBicomplex k).dualResolutionFiniteQuotientToFirstLayer
      0 (1 + (t : ℤ)) (by omega)) 0) (branchFiniteQuotientCycle k t)
  simpa only [ConcreteCategory.comp_apply, branchFiniteQuotientClass,
    branchFiniteQuotientCycle_to_first] using h

/-- The genuine native infinity object of the original raw product
bicomplex at (0,0) is nonzero. Its root has actual finite quotient
cohomology lifts, and all original incoming maps vanish. -/
theorem branchProductInitialPageInfinity_not_isZero :
    ¬ IsZero (SpectralSequence.initialPageInfinity
      (branchProductBicomplex k).dualResolutionTailSpectralSequence (0, 0)) := by
  apply (branchProductBicomplex k).
    dualResolutionInitialPageInfinity_not_isZero_of_finite_quotient_root
      0 0 (branchFiniteQuotientClass k 0) (branchFiniteQuotientClass_zero_ne_zero k)
  · intro t
    exact ⟨branchFiniteQuotientClass k t, branchFiniteQuotientClass_to_first k t⟩
  · intro t
    exact branchProductPage_incoming_zero k (1 + (t : ℤ)) (by omega)

end LinearMap.FiniteBranchBackwardLifts
