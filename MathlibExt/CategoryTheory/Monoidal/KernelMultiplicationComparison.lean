/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Monoidal.KernelMultiplication

/-!
# Multiplicativity of the always-defined monoidal kernel comparison

For an additive lax monoidal functor, the native kernel comparison preserves
the original nonunital kernel multiplication through the lax tensorator.
Only the two specified kernels are required. Preservation of their diagrams
and invertibility of the comparison are unnecessary.

The existing kernel product and mapped multiplication condition are reused.
The kernel-preserving isomorphism law is the same equation after rewriting
the native comparison as `PreservesKernel.iso.hom`.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open scoped CategoryTheory.Obj

universe uC vC uD vD

namespace CategoryTheory.MonoidalCategory

variable {C : Type uC} [Category.{vC} C] [Preadditive C]
  [MonoidalCategory C] [MonoidalPreadditive C]
  {D : Type uD} [Category.{vD} D] [Preadditive D]
  [MonoidalCategory D] [MonoidalPreadditive D]
  {A B : C} [MonObj A] [MonObj B]
  (F : C ⥤ D) [F.LaxMonoidal] [F.Additive]

/-- The always-defined native kernel comparison is multiplicative through
the original lax tensorator, with only the actual specified kernels. -/
@[reassoc]
theorem kernelMul_kernelComparison (ε : A ⟶ B) [HasKernel ε] [HasKernel (F.map ε)]
    (hε : MonObj.mul (X := A) ≫ ε = (ε ⊗ₘ ε) ≫ MonObj.mul (X := B)) :
    Functor.LaxMonoidal.μ F (kernel ε) (kernel ε) ≫ F.map (kernelMul ε hε) ≫
        kernelComparison ε F =
      ((kernelComparison ε F) ⊗ₘ (kernelComparison ε F)) ≫
        kernelMul (F.map ε) (map_kernelMul_condition F ε hε) := by
  simpa only [kernelMul, Functor.obj.μ_def] using
    kernelMulOf_kernelComparison F (MonObj.mul (X := A)) (MonObj.mul (X := B)) ε hε

-- This is the old isomorphism specialization as a one-line proof reuse,
-- kept private so no second public wrapper or product factory is exported.
private theorem kernelMul_mapFunctor_via_comparison
    (ε : A ⟶ B) [HasKernel ε] [HasKernel (F.map ε)]
    [PreservesLimit (parallelPair ε 0) F]
    (hε : MonObj.mul (X := A) ≫ ε = (ε ⊗ₘ ε) ≫ MonObj.mul (X := B)) :
    Functor.LaxMonoidal.μ F (kernel ε) (kernel ε) ≫ F.map (kernelMul ε hε) ≫
        (PreservesKernel.iso F ε).hom =
      (((PreservesKernel.iso F ε).hom) ⊗ₘ ((PreservesKernel.iso F ε).hom)) ≫
        kernelMul (F.map ε) (map_kernelMul_condition F ε hε) := by
  simpa only [PreservesKernel.iso_hom] using kernelMul_kernelComparison F ε hε

end CategoryTheory.MonoidalCategory
