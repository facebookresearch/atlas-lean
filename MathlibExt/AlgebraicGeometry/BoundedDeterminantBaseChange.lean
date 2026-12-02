/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.BoundedScalarDeterminants
public import Mathlib.LinearAlgebra.TensorProduct.Projective
public import Mathlib.RingTheory.TensorProduct.Finite

/-!
# Scalar extension of a bounded finite-projective presentation

Termwise extension of scalars preserves finite projective modules and zero terms. It need not
reflect zero terms, so the target degree list is obtained by filtering the source list.
-/

public noncomputable section

namespace WantedExt.AlgebraicGeometry.GlobalBoundedDeterminants

open CategoryTheory CategoryTheory.Limits
open MathlibExt.AlgebraicGeometry
open BoundedProjectiveDeterminants BoundedScalarDeterminants DeterminantZeroUnits
open AffineDerivedCoefficientModules
open scoped TensorProduct

variable {R S : CommRingCat.{0}} (g : R ⟶ S) (C : BoundedProjectiveDeterminants.Complex R)

private def extended : BoundedProjectiveDeterminants.Complex S where
  cochain := scalarComplex g C.cochain
  bounded := by
    obtain ⟨a, b, h⟩ := C.bounded
    exact ⟨a, b, fun i hi ↦ (ModuleCat.extendScalars g.hom).map_isZero (h i hi)⟩
  finite i := by
    let := g.hom.toAlgebra
    exact inferInstanceAs (Module.Finite S (S ⊗[R] C.cochain.X i))
  projective i := by
    let := g.hom.toAlgebra
    exact inferInstanceAs (Module.Projective S (S ⊗[R] C.cochain.X i))

/-- The actual bounded source target includes the full scalar complex
and exact zero-support trim. -/
def scalarPresentation : ScalarPresentation g C where
  target := extended g C
  cochain := Iso.refl _
  support := by
    classical
    apply List.SortedLT.eq_of_mem_iff
    · exact ((support_finite R C).toFinset.sortedLT_sort.pairwise.filter _).sortedLT
    · exact (support_finite S (extended g C)).toFinset.sortedLT_sort
    · intro i
      simp only [nonzeroDegrees, List.mem_filter, degrees, Finset.mem_sort,
        Set.Finite.mem_toFinset, support, Set.mem_ofPred_eq, decide_eq_true_eq]
      exact ⟨And.right, fun h ↦
        ⟨fun hzero ↦ h ((ModuleCat.extendScalars g.hom).map_isZero hzero), h⟩⟩

end WantedExt.AlgebraicGeometry.GlobalBoundedDeterminants
