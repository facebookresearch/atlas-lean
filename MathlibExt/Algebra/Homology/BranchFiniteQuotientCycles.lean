/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import MathlibExt.Algebra.Homology.BranchProductInfinity
public import MathlibExt.Algebra.Homology.ResolutionProductTailInfinityRoot
public import Mathlib.Algebra.Homology.Single

/-!
# Actual finite quotient cycles of the shared-root disk complex

The existing native finite branch solutions give elements of the actual
chosen product total. Their differentials have zero original coordinates
below each finite quotient cutoff. The native degreewise tail-image
criterion supplies the exact cokernel relation, so the actual quotient
elements are cycles. Their cohomology classes are constructed from the
native cycles object and original homology projection.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite HomologicalComplex

universe u

namespace LinearMap.FiniteBranchBackwardLifts

variable (k : Type u) [Field k]

/-- A chosen actual finite product solution, earned from the original
native finite-branch map rather than supplied as a cycle premise. -/
def branchPartialProductSolution (t : ℕ) : sequentialProduct (branchTower k) :=
  Classical.choose (branchTower_difference_finite_root_solutions k t 1)

theorem branchPartialProductSolution_root (t : ℕ) :
    branchTowerProjection k 0 (branchPartialProductSolution k t) = root k 1 :=
  (Classical.choose_spec (branchTower_difference_finite_root_solutions k t 1)).1

theorem branchPartialProductSolution_difference (t n : ℕ) (hn : n < t) :
    branchTowerProjection k n
      (sequentialDifference (branchTower k) (branchPartialProductSolution k t)) = 0 :=
  (Classical.choose_spec (branchTower_difference_finite_root_solutions k t 1)).2 n hn

/-- The actual low product-total element of that partial solution. -/
def branchPartialTotalElement (t : ℕ) : ((branchProductBicomplex k).dualResolutionTail 0).X 0 :=
  (branchLowTotalIso k).inv (branchPartialProductSolution k t)

/-- All partial solutions retain the same actual original low root. -/
theorem branchPartialTotalElement_root (t : ℕ) :
    (branchProductBicomplex k).dualResolutionTailDegreeProjection 0 0 0 0 (by omega)
        (branchPartialTotalElement k t) =
      (branchProductLowCellIso k 0).inv (root k 1) := by
  have h := ConcreteCategory.congr_hom (branchLowTotalIso_inv_projection k 0)
    (branchPartialProductSolution k t)
  simpa only [branchPartialTotalElement, Nat.cast_zero, neg_zero,
    ConcreteCategory.comp_apply, branchPartialProductSolution_root] using h

/-- The actual total differential of the partial solution has its
original negative native sequential-difference coordinates. -/
theorem branchPartialTotalElement_d_coordinates (t : ℕ) :
    (branchHighTotalIso k).hom
        (((branchProductBicomplex k).dualResolutionTail 0).d 0 1 (branchPartialTotalElement k t)) =
      -sequentialDifference (branchTower k) (branchPartialProductSolution k t) := by
  have h := ConcreteCategory.congr_hom (branchProductDifferential_eq_neg_sequentialDifference k)
    (branchPartialProductSolution k t)
  exact h

/-- The actual partial differential has zero original coordinates
below the finite quotient cutoff. The first high cell is its proved zero
object; all other equations are the original finite branch equations. -/
theorem branchPartialTotalElement_d_below (t : ℕ) (q r : ℤ) (h : q + r = 1)
    (hr : r < 1 + (t : ℤ)) :
    (branchProductBicomplex k).dualResolutionTailDegreeProjection 0 q r 1 h
      (((branchProductBicomplex k).dualResolutionTail 0).d 0 1 (branchPartialTotalElement k t)) = 0 := by
  by_cases hrneg : r < 0
  · rw [(branchProductBicomplex k).dualResolutionTailDegreeProjection_eq_zero 0 q r 1 h hrneg]
    rfl
  · by_cases hrzero : r = 0
    · subst r
      obtain rfl : q = 1 := by omega
      have hz : (branchProductBicomplex k).dualResolutionTailDegreeProjection 0 1 0 1 h = 0 :=
        (branchProductFirstHighCell_isZero k).eq_of_tgt _ _
      rw [hz]
      rfl
    · obtain ⟨n, hn⟩ := Int.le.dest (show 1 ≤ r by omega)
      obtain rfl : r = ((n + 1 : ℕ) : ℤ) := by omega
      obtain rfl : q = -(n : ℤ) := by omega
      have hnt : n < t := by omega
      have hp := ConcreteCategory.congr_hom (branchHighTotalIso_hom_projection k n)
        (((branchProductBicomplex k).dualResolutionTail 0).d 0 1 (branchPartialTotalElement k t))
      change branchTowerProjection k n ((branchHighTotalIso k).hom
          (((branchProductBicomplex k).dualResolutionTail 0).d 0 1 (branchPartialTotalElement k t))) =
        (branchProductHighCellIso k n).hom
          ((branchProductBicomplex k).dualResolutionTailDegreeProjection
            0 (-(n : ℤ)) ((n + 1 : ℕ) : ℤ) 1 h
            (((branchProductBicomplex k).dualResolutionTail 0).d 0 1 (branchPartialTotalElement k t))) at hp
      rw [branchPartialTotalElement_d_coordinates, map_neg,
        branchPartialProductSolution_difference k t n hnt, neg_zero] at hp
      apply (AddCommGrpCat.mono_iff_injective (branchProductHighCellIso k n).hom).mp inferInstance
      simpa only [map_zero] using hp.symm

private abbrev quotientArrow (t : ℕ) :=
  (branchProductBicomplex k).dualResolutionTailMap 0 (0 + (1 + (t : ℤ))) (by omega)

/-- The actual original finite-quotient element of the partial total. -/
def branchFiniteQuotientElement (t : ℕ) :
    ((branchProductBicomplex k).dualResolutionFiniteTailQuotient 0 (1 + (t : ℤ)) (by omega)).X 0 :=
  (cokernel.π (quotientArrow k t)).f 0 (branchPartialTotalElement k t)

/-- The actual finite-quotient element is a genuine cycle. Its total
differential belongs to the actual later-tail degree image, so the
original cokernel relation kills it. -/
theorem branchFiniteQuotientElement_cycle (t : ℕ) :
    ((branchProductBicomplex k).dualResolutionFiniteTailQuotient 0 (1 + (t : ℤ)) (by omega)).d 0 1
      (branchFiniteQuotientElement k t) = 0 := by
  let f := quotientArrow k t
  let π := cokernel.π f
  obtain ⟨z, hz⟩ := (branchProductBicomplex k).dualResolutionTailDegree_exists_lift_of_below_zero
    0 (0 + (1 + (t : ℤ))) 1 (by omega)
      (((branchProductBicomplex k).dualResolutionTail 0).d 0 1 (branchPartialTotalElement k t))
      (fun q r h hr => branchPartialTotalElement_d_below k t q r h (by omega))
  have hcondition : f.f 1 ≫ π.f 1 = 0 := by
    have h := HomologicalComplex.congr_hom (cokernel.condition f) 1
    simpa only [HomologicalComplex.comp_f, HomologicalComplex.zero_f_apply] using h
  have h := ConcreteCategory.congr_hom (π.comm 0 1) (branchPartialTotalElement k t)
  change (cokernel f).d 0 1 (π.f 0 (branchPartialTotalElement k t)) =
    π.f 1 (((branchProductBicomplex k).dualResolutionTail 0).d 0 1 (branchPartialTotalElement k t)) at h
  rw [← hz] at h
  exact h.trans (ConcreteCategory.congr_hom hcondition z)

private def abCycleAtZero (C : CochainComplex Ab.{u} ℤ) (x : C.X 0)
    (hx : C.d 0 1 x = 0) : C.cycles 0 :=
  (C.sc 0).abCyclesIso.inv ⟨x, by
    change C.d 0 ((ComplexShape.up ℤ).next 0) x = 0
    simpa only [CochainComplex.next] using hx⟩

private theorem abCycleAtZero_i (C : CochainComplex Ab.{u} ℤ) (x : C.X 0)
    (hx : C.d 0 1 x = 0) : C.iCycles 0 (abCycleAtZero C x hx) = x :=
  (C.sc 0).abCyclesIso_inv_apply_iCycles _

/-- The actual native cycle of the original finite-quotient element. -/
def branchFiniteQuotientCycle (t : ℕ) :
    ((branchProductBicomplex k).dualResolutionFiniteTailQuotient 0 (1 + (t : ℤ)) (by omega)).cycles 0 :=
  abCycleAtZero _ (branchFiniteQuotientElement k t) (branchFiniteQuotientElement_cycle k t)

/-- Its native inclusion is exactly the original actual quotient element. -/
theorem branchFiniteQuotientCycle_i (t : ℕ) :
    ((branchProductBicomplex k).dualResolutionFiniteTailQuotient 0 (1 + (t : ℤ)) (by omega)).iCycles 0
      (branchFiniteQuotientCycle k t) = branchFiniteQuotientElement k t :=
  abCycleAtZero_i _ _ _

/-- The cohomology class uses the actual original homology projection,
with no supplied homology or infinity result. -/
def branchFiniteQuotientClass (t : ℕ) :
    ((branchProductBicomplex k).dualResolutionFiniteTailQuotient 0 (1 + (t : ℤ)) (by omega)).homology 0 :=
  ((branchProductBicomplex k).dualResolutionFiniteTailQuotient 0 (1 + (t : ℤ)) (by omega)).homologyπ 0
    (branchFiniteQuotientCycle k t)

end LinearMap.FiniteBranchBackwardLifts
