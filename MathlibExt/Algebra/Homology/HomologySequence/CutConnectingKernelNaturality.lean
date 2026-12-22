/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import MathlibExt.Algebra.Homology.HomologySequence.CutObstruction

/-!
# Naturality of the connecting cokernel and first-term kernel

The isomorphism from the preceding homology cokernel to the following
first-term homology kernel preserves the maps induced by a
morphism of short exact sequences. Its forward and inverse squares
retain the connecting representative and kernel inclusion.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v w

namespace HomologicalComplex.HomologySequence.ComparisonKernel.CutObstruction

variable {C : Type u} [Category.{v} C] [Abelian C]
  {ι : Type w} {c : ComplexShape ι}
  {S T : ShortComplex (HomologicalComplex C c)}

/-- The map on kernels of the first-complex homology inclusions. -/
def firstInclusionKernelMap (φ : S ⟶ T) (j : ι) :
    kernel (HomologicalComplex.homologyMap S.f j) ⟶
      kernel (HomologicalComplex.homologyMap T.f j) :=
  kernel.map _ _ (HomologicalComplex.homologyMap φ.τ₁ j)
    (HomologicalComplex.homologyMap φ.τ₂ j) (by
      simpa only [HomologicalComplex.homologyMap_comp] using
        congrArg (fun f => HomologicalComplex.homologyMap f j) φ.comm₁₂.symm)

@[reassoc]
theorem firstInclusionKernelMap_ι (φ : S ⟶ T) (j : ι) :
    firstInclusionKernelMap φ j ≫ kernel.ι (HomologicalComplex.homologyMap T.f j) =
      kernel.ι (HomologicalComplex.homologyMap S.f j) ≫
        HomologicalComplex.homologyMap φ.τ₁ j :=
  kernel.lift_ι _ _ _

/-- The forward isomorphism retains the descended connecting map. -/
@[reassoc]
theorem connectingDescKernelIso_hom_ι (S : ShortComplex (HomologicalComplex C c))
    (hS : S.ShortExact) (i j : ι) (hij : c.Rel i j) :
    (connectingDescKernelIso S hS i j hij).hom ≫
        kernel.ι (HomologicalComplex.homologyMap S.f j) = connectingDesc S hS i j hij := by
  change connectingDescToFirstKernel S hS i j hij ≫
    kernel.ι (HomologicalComplex.homologyMap S.f j) = _
  exact connectingDescToFirstKernel_ι S hS i j hij

/-- short-complex maps commute with the forward connecting-kernel chart. -/
@[reassoc]
theorem connectingDescKernelIso_naturality (φ : S ⟶ T)
    (hS : S.ShortExact) (hT : T.ShortExact) (i j : ι) (hij : c.Rel i j) :
    cokernelMap φ i ≫ (connectingDescKernelIso T hT i j hij).hom =
      (connectingDescKernelIso S hS i j hij).hom ≫ firstInclusionKernelMap φ j := by
  apply (cancel_mono (kernel.ι (HomologicalComplex.homologyMap T.f j))).1
  simp only [Category.assoc, connectingDescKernelIso_hom_ι,
    connectingDescKernelIso_hom_ι_assoc, firstInclusionKernelMap_ι,
    cokernelMap_connectingDesc]

/-- The inverse chart has the corresponding cokernel-map direction. -/
@[reassoc]
theorem connectingDescKernelIso_inv_naturality (φ : S ⟶ T)
    (hS : S.ShortExact) (hT : T.ShortExact) (i j : ι) (hij : c.Rel i j) :
    firstInclusionKernelMap φ j ≫ (connectingDescKernelIso T hT i j hij).inv =
      (connectingDescKernelIso S hS i j hij).inv ≫ cokernelMap φ i := by
  apply (cancel_mono ((connectingDescKernelIso T hT i j hij).hom)).1
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [connectingDescKernelIso_naturality φ hS hT i j hij]
  simp only [Iso.inv_hom_id_assoc]

end HomologicalComplex.HomologySequence.ComparisonKernel.CutObstruction
