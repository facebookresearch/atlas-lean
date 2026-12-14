/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomologicalComplex.KernelSectionHomotopyHomology
public import MathlibExt.Algebra.Homology.HomologicalComplex.ExactFunctorKernelHomologyNaturality

/-!
# Exact-functor homology square of the original section kernel transfer

The original section transfer is an actual map between native coefficient
kernels. Its homology map can be followed through the canonical exact-
functor homology comparison and the section-earned kernel-homology map.
The two routes agree through the same original native comparisons.

The coefficient homotopy is needed only for the separate homology
isomorphism theorem; this comparison square retains the actual transfer
for any first coefficient map and any actual section of the second.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace HomologicalComplex

universe uC vC uD vD uI

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  (Φ : C ⥤ D) [Φ.Additive] [PreservesFiniteLimits Φ] [PreservesFiniteColimits Φ]
  {I : Type uI} {c : ComplexShape I} {K L : HomologicalComplex C c}
  (g : K ⟶ L) (t : L ⟶ K) (ht : t ≫ g = 𝟙 L) (i : I)

local notation "T" => Φ.mapHomologicalComplex c
local notation "η" => mapHomologyFunctorIso (c := c) i Φ

local instance exactCoefficientHomology : Φ.PreservesHomology :=
  (Functor.exact_tfae Φ).out 4 3 |>.mp ⟨inferInstance, inferInstance⟩

include t ht in
local instance sectionCoefficientComplexKernel : PreservesLimit (parallelPair g 0) T :=
  preservesKernel_of_section T g t ht

/-- Exact coefficient transport of the actual section-transfer homology
map agrees with the original mapped-kernel/homology comparison route. -/
theorem kernelSectionTransfer_exactFunctor_homology_square (f : K ⟶ L) :
    η.hom.app (kernel f) ≫ Φ.map (homologyMap (kernelSectionTransfer f g t ht) i) ≫
        Φ.map (homologyKernelIsoOfSection g t ht i).hom ≫
          kernelComparison (homologyMap g i) Φ =
      homologyMap (T.map (kernelSectionTransfer f g t ht)) i ≫
        homologyMap (PreservesKernel.iso T g).hom i ≫
          (homologyKernelIsoOfSection (T.map g) (T.map t)
            (by rw [← T.map_comp, ht, T.map_id]) i).hom ≫
            kernel.map (homologyMap (T.map g) i) (Φ.map (homologyMap g i))
              (η.hom.app K) (η.hom.app L) (η.hom.naturality g) := by
  have hn := η.hom.naturality (kernelSectionTransfer f g t ht)
  have hk := mapHomologyKernelIsoOfSection_naturality Φ i g t ht
  calc
    η.hom.app (kernel f) ≫ Φ.map (homologyMap (kernelSectionTransfer f g t ht) i) ≫
        Φ.map (homologyKernelIsoOfSection g t ht i).hom ≫
          kernelComparison (homologyMap g i) Φ =
        homologyMap (T.map (kernelSectionTransfer f g t ht)) i ≫ η.hom.app (kernel g) ≫
          Φ.map (homologyKernelIsoOfSection g t ht i).hom ≫
            kernelComparison (homologyMap g i) Φ := by
      simpa only [Category.assoc] using congrArg
        (fun a => a ≫ Φ.map (homologyKernelIsoOfSection g t ht i).hom ≫
          kernelComparison (homologyMap g i) Φ) hn.symm
    _ = _ := by
      simpa only [Category.assoc] using congrArg
        (fun a => homologyMap (T.map (kernelSectionTransfer f g t ht)) i ≫ a) hk

end HomologicalComplex
