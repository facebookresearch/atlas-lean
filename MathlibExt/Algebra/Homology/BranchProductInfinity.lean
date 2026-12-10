/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import MathlibExt.Algebra.Homology.BranchProductTotal
public import MathlibExt.Algebra.Homology.ResolutionProductTailFirstDifferential
public import MathlibExt.Algebra.Homology.ResolutionProductTailDegreeImage
public import MathlibExt.Algebra.Homology.SpectralSequence.InitialPageRootNonvanishing
public import MathlibExt.Algebra.Homology.SpectralSequence.FiniteFirstInterval

/-!
# Actual first-edge boundaries of the branch product bicomplex

The original native first page vanishes in negative resolution degree.
Consequently every actual incoming map at (0,0) is zero. The original
recursive boundary kernels and their genuine infinite union are zero.
The permanent-root proof still requires actual finite quotient cycle
classes; no infinity-page or CE nonvanishing is assumed here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe u

namespace LinearMap.FiniteBranchBackwardLifts

variable (k : Type u) [Field k]

/-- The original actual E1 term in negative resolution degree is zero
through its native physical vertical-row homology chart. -/
theorem branchProductE1_isZero_negative (p q : ℤ) (hp : p < 0) :
    IsZero (((branchProductBicomplex k).dualResolutionTailSpectralSequence.page 1).X (p, q)) := by
  let R := ((branchProductBicomplex k).flip.X p).unop
  have hz : IsZero (R.X q) :=
    CochainComplex.alternatingProductCell_isZero_negative (branchDiskSource k) q p hp
  have hH : IsZero (R.homology q) := ShortComplex.isZero_homology_of_isZero_X₂ (R.sc q) hz
  exact hH.of_iso ((branchProductBicomplex k).dualResolutionTailE1LiteralSourceRowIso p q)

/-- Every actual later native page retains the original negative
resolution support, with no regularity or upper-coordinate bound. -/
theorem branchProductPage_isZero_negative (r : ℤ) (hr : 1 ≤ r)
    (p q : ℤ) (hp : p < 0) :
    IsZero (((branchProductBicomplex k).dualResolutionTailSpectralSequence.page r hr).X (p, q)) :=
  (branchProductBicomplex k).dualResolutionTailSpectralSequence.
    isZero_page_of_isZero_start (p, q) (branchProductE1_isZero_negative k p q hp) r hr

/-- Each actual incoming differential at the original (0,0) edge is
zero because its original source lies in negative resolution degree. -/
theorem branchProductPage_incoming_zero (r : ℤ) (hr : 1 ≤ r) :
    (((branchProductBicomplex k).dualResolutionTailSpectralSequence.page r hr).sc (0, 0)).f = 0 := by
  let j : ℤ × ℤ := (-r, r - 1)
  have hji : (ComplexShape.up' ((r, 1 - r) : ℤ × ℤ)).Rel j (0, 0) := by
    change j + (r, 1 - r) = (0, 0)
    ext <;> dsimp only [j] <;> omega
  have hz := branchProductPage_isZero_negative k r hr (-r) (r - 1) (by omega)
  change ((branchProductBicomplex k).dualResolutionTailSpectralSequence.page r hr).dTo (0, 0) = 0
  rw [HomologicalComplex.dTo_eq _ hji, hz.eq_of_src _ 0, zero_comp]

/-- The genuine original infinite boundary object at (0,0) is zero,
by its actual native incoming maps and recursive kernel comparisons. -/
theorem branchProductBoundariesInfinity_isZero :
    IsZero ((SpectralSequence.initialPageBoundariesInfinity
      (branchProductBicomplex k).dualResolutionTailSpectralSequence (0, 0) :
        Subobject (((branchProductBicomplex k).dualResolutionTailSpectralSequence.page 1).X (0, 0))) :
          Ab.{u}) :=
  SpectralSequence.initialPageBoundariesInfinity_isZero_of_incoming_zero
    (branchProductBicomplex k).dualResolutionTailSpectralSequence (0, 0)
    (fun n => branchProductPage_incoming_zero k (1 + (n : ℤ)) (by omega))

end LinearMap.FiniteBranchBackwardLifts
