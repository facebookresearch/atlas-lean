/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicTopology.CosimplicialObject.PairwiseNeighbourFirstOrderDegeneracyKernel

/-!
The degeneracy `σ 1 : [3] → [2]` identifies vertices 1 and 2, away from vertex zero.
Its kernel is the line of their signed difference; the third displacement survives.
For `σ 0`, a difference with vertex zero is instead a single displacement.
-/

noncomputable section

open CategoryTheory PairwiseNeighbour
open scoped Simplicial

namespace PairwiseNeighbourFirstOrderDegeneracyKernelTest

private abbrev source := ⦋3⦌
private abbrev target := ⦋2⦌
private abbrev collapse : source ⟶ target := SimplexCategory.σ 1
private abbrev firstVector := displacementVector ℤ Unit source 1 ()
private abbrev secondVector := displacementVector ℤ Unit source 2 ()
private abbrev thirdVector := displacementVector ℤ Unit source 3 ()
private abbrev difference : (Fin 3 × Unit) →₀ ℤ := secondVector - firstVector
private abbrev kernelLine := Submodule.span ℤ ({difference} : Set ((Fin 3 × Unit) →₀ ℤ))

private theorem collapse_surjective : Function.Surjective collapse.toOrderHom :=
  SimplexCategory.epi_iff_surjective.mp inferInstance

private theorem fiber_cases : ∀ v w : Fin 4,
    collapse.toOrderHom v = collapse.toOrderHom w →
      v = w ∨ (v = 2 ∧ w = 1) ∨ (v = 1 ∧ w = 2) := by decide

example : LinearMap.ker (rebaseLinear ℤ Unit collapse) = kernelLine := by
  rw [ker_rebaseLinear_eq_span_fiberDifferences ℤ Unit collapse collapse_surjective]
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨v, w, i, h, rfl⟩
    cases i
    rcases fiber_cases v w h with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [sub_self]
      exact kernelLine.zero_mem
    · exact Submodule.subset_span (Set.mem_singleton difference)
    · have hd : difference ∈ kernelLine := Submodule.subset_span (Set.mem_singleton difference)
      rw [← neg_sub secondVector firstVector]
      exact kernelLine.neg_mem hd
  · apply Submodule.span_le.mpr
    rintro _ rfl
    exact Submodule.subset_span ⟨2, 1, (), rfl, rfl⟩

example : difference (0, ()) = -1 := by
  rw [Finsupp.sub_apply]
  change Finsupp.single ((1 : Fin 3), ()) (1 : ℤ) (0, ()) -
    Finsupp.single ((0 : Fin 3), ()) (1 : ℤ) (0, ()) = -1
  simp

example : difference (1, ()) = 1 := by
  rw [Finsupp.sub_apply]
  change Finsupp.single ((1 : Fin 3), ()) (1 : ℤ) (1, ()) -
    Finsupp.single ((0 : Fin 3), ()) (1 : ℤ) (1, ()) = 1
  simp

example : rebaseLinear ℤ Unit collapse (secondVector + firstVector) =
    (2 : ℤ) • displacementVector ℤ Unit target 1 () := by
  rw [map_add, rebaseLinear_displacementVector, rebaseLinear_displacementVector]
  change (displacementVector ℤ Unit target 1 () - displacementVector ℤ Unit target 0 ()) +
      (displacementVector ℤ Unit target 1 () - displacementVector ℤ Unit target 0 ()) = _
  rw [displacementVector_zero, sub_zero, two_smul]

example : rebaseLinear ℤ Unit collapse thirdVector = displacementVector ℤ Unit target 2 () := by
  have h := rebaseLinear_displacementVector ℤ Unit collapse (3 : Fin 4) ()
  change rebaseLinear ℤ Unit collapse thirdVector =
    displacementVector ℤ Unit target 2 () - displacementVector ℤ Unit target 0 () at h
  rwa [displacementVector_zero, sub_zero] at h

example : thirdVector ∉ Submodule.span ℤ (fiberDisplacementDifferences ℤ Unit collapse) := by
  rw [← ker_rebaseLinear_eq_span_fiberDifferences ℤ Unit collapse collapse_surjective]
  intro hx
  have h := rebaseLinear_displacementVector ℤ Unit collapse (3 : Fin 4) ()
  change rebaseLinear ℤ Unit collapse thirdVector =
    displacementVector ℤ Unit target 2 () - displacementVector ℤ Unit target 0 () at h
  rw [LinearMap.mem_ker.mp hx, displacementVector_zero, sub_zero] at h
  have hc := congrArg (fun v : (Fin 2 × Unit) →₀ ℤ ↦ v (1, ())) h
  change (0 : (Fin 2 × Unit) →₀ ℤ) (1, ()) = Finsupp.single (1, ()) (1 : ℤ) (1, ()) at hc
  simp at hc

example : rebaseLinear ℤ Unit (SimplexCategory.σ 0 : source ⟶ target) firstVector = 0 := by
  have h := rebaseLinear_displacement_sub_eq_zero ℤ Unit
    (SimplexCategory.σ 0 : source ⟶ target) (v := 1) (w := 0) rfl ()
  simpa only [displacementVector_zero, sub_zero] using h

end PairwiseNeighbourFirstOrderDegeneracyKernelTest
