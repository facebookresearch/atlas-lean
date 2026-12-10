/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/

module

public import MathlibExt.Algebra.Homology.SpectralObject.FilteredComplex

/-!
# The actual zero-endpoint quotient sequence

The quotient triangle with zero first arrow is the actual cokernel sequence
of its second arrow. Both zero-cokernel universal properties and the
original quotient maps are retained explicitly.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe u v

namespace CategoryTheory.Abelian

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- The actual zero-triangle quotient sequence identifies with the
original cokernel sequence, through the two native zero-cokernel isomorphisms. -/
def zeroTriangleCokernelSequenceIso {A B D : C} (g : B ⟶ D) :
    cokernelTriangleSequence (0 : A ⟶ B) g (0 : A ⟶ D) (zero_comp g) ≅
      ShortComplex.mk g (cokernel.π g) (cokernel.condition g) :=
  ShortComplex.isoMk (cokernelZeroIsoTarget (X := A) (Y := B))
    (cokernelZeroIsoTarget (X := A) (Y := D)) (Iso.refl _) (by
      apply (cancel_epi (cokernel.π (0 : A ⟶ B))).1
      simp only [cokernelTriangleSequence, Category.assoc, cokernel.map,
        cokernel.π_desc_assoc, cokernel.π_desc, Category.id_comp,
        cokernelZeroIsoTarget_hom, Category.comp_id]) (by
      apply (cancel_epi (cokernel.π (0 : A ⟶ D))).1
      simp only [cokernelTriangleSequence, Category.assoc, cokernel.map,
        cokernel.π_desc_assoc, cokernel.π_desc, Category.id_comp,
        cokernelZeroIsoTarget_hom, Category.comp_id, Iso.refl_hom])

end CategoryTheory.Abelian

namespace CategoryTheory.ShortComplex

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- An actual short exact sequence identifies with the native cokernel
sequence of its first map. The third comparison is derived from the actual
cokernel universal property, preserving the original second map. -/
def ShortExact.isoCokernelSequence {S : ShortComplex C} (hS : S.ShortExact) :
    S ≅ ShortComplex.mk S.f (cokernel.π S.f) (cokernel.condition S.f) := by
  let e := hS.gIsCokernel.coconePointUniqueUpToIso (cokernelIsCokernel S.f)
  have he : S.g ≫ e.hom = cokernel.π S.f := by
    exact hS.gIsCokernel.comp_coconePointUniqueUpToIso_hom
      (cokernelIsCokernel S.f) WalkingParallelPair.one
  exact ShortComplex.isoMk (Iso.refl _) (Iso.refl _) e
    (by simp only [Iso.refl_hom, Category.id_comp, Category.comp_id])
    (by simpa only [Iso.refl_hom, Category.id_comp] using he)

end CategoryTheory.ShortComplex
