/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.Exact
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels

/-!
# Selected preservation from native short-complex splittings

Native `Splitting.map` gives the actual mapped kernel and cokernel cones.
Their universal properties prove preservation of the selected kernel and
cokernel diagrams by an additive functor. The given data are the native
source splitting; preservation and comparison isomorphisms are conclusions.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits

universe uC vC uD vD

namespace CategoryTheory.ShortComplex.Splitting

variable {C : Type uC} [Category.{vC} C] [Preadditive C] [HasZeroObject C]
  {D : Type uD} [Category.{vD} D] [Preadditive D] [HasZeroObject D]
  {S : ShortComplex C} (s : S.Splitting) (F : C ⥤ D) [F.Additive]

/-- The mapped native splitting earns preservation of the original second-map kernel. -/
theorem preservesSelectedKernel : PreservesLimit (parallelPair S.g 0) F := by
  apply preservesLimit_of_preserves_limit_cone s.fIsKernel
  exact (isLimitMapConeForkEquiv' F S.zero).symm (s.map F).fIsKernel

/-- The mapped native splitting earns preservation of the original first-map cokernel. -/
theorem preservesSelectedCokernel : PreservesColimit (parallelPair S.f 0) F := by
  apply preservesColimit_of_preserves_colimit_cocone s.gIsCokernel
  exact (isColimitMapCoconeCoforkEquiv' F S.zero).symm (s.map F).gIsCokernel

end CategoryTheory.ShortComplex.Splitting
