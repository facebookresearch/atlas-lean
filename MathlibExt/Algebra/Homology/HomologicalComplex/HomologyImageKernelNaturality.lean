/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Homology.HomologySequence
public import Mathlib.CategoryTheory.Abelian.Exact

/-!
# Natural tail-image and prefix-kernel comparisons on homology

For any diagram of short exact sequences of complexes, the image of the
first homology map is naturally isomorphic to the kernel of the second.
The comparison retains the original maps into middle homology. It applies
to the short exact rows formed by a tail, the original total complex and
its finite-prefix quotient, without an assumption that inverse limits
preserve homology.

All complex shapes and degrees are allowed. The diagram, category and
complex-index universes remain independent. No spectral-sequence limit
or convergence predicate is assumed or concluded.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe uC vC uJ vJ uI

namespace HomologicalComplex

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {J : Type uJ} [Category.{vJ} J] {I : Type uI} {c : ComplexShape I}
  (S : J ⥤ ShortComplex (HomologicalComplex C c)) (i : I)

/-- The actual images of the first homology maps in a complex-row diagram. -/
def homologyImageDiagram : J ⥤ C :=
  S ⋙ (homologyFunctor C c i).mapShortComplex ⋙ ShortComplex.fFunctor C ⋙ Limits.im C

/-- The actual kernels of the second homology maps in the same diagram. -/
def homologyPrefixKernelDiagram : J ⥤ C where
  obj j := kernel (homologyMap (S.obj j).g i)
  map {j k} f := kernel.map (homologyMap (S.obj j).g i) (homologyMap (S.obj k).g i)
    (homologyMap (S.map f).τ₂ i) (homologyMap (S.map f).τ₃ i)
    (((homologyFunctor C c i).mapShortComplex.map (S.map f)).comm₂₃.symm)
  map_id j := by
    apply equalizer.hom_ext
    simp only [kernel.map, kernel.lift_ι, S.map_id, ShortComplex.id_τ₂,
      homologyMap_id, Category.comp_id, Category.id_comp]
  map_comp f g := by
    apply equalizer.hom_ext
    simp only [Category.assoc, kernel.map, kernel.lift_ι, kernel.lift_ι_assoc,
      S.map_comp, ShortComplex.comp_τ₂, homologyMap_comp]

/-- Native exactness of the homology sequence earns a natural image-to-kernel
isomorphism in every degree, with the original middle-homology reader. -/
def homologyImageKernelNatIso (hS : ∀ j, (S.obj j).ShortExact) :
    homologyImageDiagram S i ≅ homologyPrefixKernelDiagram S i :=
  NatIso.ofComponents
    (fun j => by
      let R := (S.obj j).map (homologyFunctor C c i)
      have hR : R.Exact := (hS j).homology_exact₂ i
      letI : IsIso (imageToKernel' R.f R.g R.zero) := hR.isIso_imageToKernel'
      exact asIso (imageToKernel' R.f R.g R.zero))
    (by
      intro j k f
      apply (cancel_mono (kernel.ι (homologyMap (S.obj k).g i))).1
      dsimp only [homologyImageDiagram, homologyPrefixKernelDiagram, Functor.comp_map,
        Limits.im, ShortComplex.fFunctor, Functor.mapShortComplex, homologyFunctor,
        ShortComplex.map, Arrow.homMk, asIso]
      simpa only [Category.assoc, imageToKernel', kernel.map, kernel.lift_ι,
        kernel.lift_ι_assoc, image.map_ι])

/-- The forward comparison preserves the original inclusion into middle homology. -/
@[reassoc]
theorem homologyImageKernelNatIso_hom_ι (hS : ∀ j, (S.obj j).ShortExact) (j : J) :
    (homologyImageKernelNatIso S i hS).hom.app j ≫
        kernel.ι (homologyMap (S.obj j).g i) = image.ι (homologyMap (S.obj j).f i) :=
  kernel.lift_ι _ _ _

/-- The inverse comparison reads the same original kernel inclusion. -/
@[reassoc]
theorem homologyImageKernelNatIso_inv_ι (hS : ∀ j, (S.obj j).ShortExact) (j : J) :
    (homologyImageKernelNatIso S i hS).inv.app j ≫
        image.ι (homologyMap (S.obj j).f i) = kernel.ι (homologyMap (S.obj j).g i) := by
  rw [← homologyImageKernelNatIso_hom_ι S i hS j, ← Category.assoc,
    Iso.inv_hom_id_app, Category.id_comp]

end HomologicalComplex
