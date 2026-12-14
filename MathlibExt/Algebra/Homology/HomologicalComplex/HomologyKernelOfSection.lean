/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Limits.Preserves.Shapes.KernelOfSection
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian

/-!
# Homology of the native coefficient kernel under an actual section

For a complex map with an actual section, the additive homology functor
preserves its original native kernel. In every degree the resulting
comparison identifies homology of that kernel with the kernel of the
original homology map, retaining the native cycles and homology readers.

All complex shapes and category, morphism and index universes are allowed.
The comparison is canonical and coefficient-square natural; no relation
between the chosen sections or expected comparison is an input.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace HomologicalComplex

universe uC vC uI

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {I : Type uI} {c : ComplexShape I} {K L : HomologicalComplex C c}

/-- The actual section earns the original homology-kernel comparison
in every degree. This uses the native kernel and homology functor. -/
def homologyKernelIsoOfSection (ε : K ⟶ L) (σ : L ⟶ K)
    (hσ : σ ≫ ε = 𝟙 L) (i : I) :
    (kernel ε).homology i ≅ kernel (homologyMap ε i) :=
  kernelIsoOfSection (homologyFunctor C c i) ε σ hσ

/-- The forward map is the canonical native comparison, independent
of any element model for cycles or homology. -/
theorem homologyKernelIsoOfSection_hom (ε : K ⟶ L) (σ : L ⟶ K)
    (hσ : σ ≫ ε = 𝟙 L) (i : I) :
    (homologyKernelIsoOfSection ε σ hσ i).hom =
      kernelComparison ε (homologyFunctor C c i) :=
  kernelIsoOfSection_hom (homologyFunctor C c i) ε σ hσ

/-- The original map from kernel homology to ambient homology is retained. -/
@[reassoc]
theorem homologyKernelIsoOfSection_hom_ι (ε : K ⟶ L) (σ : L ⟶ K)
    (hσ : σ ≫ ε = 𝟙 L) (i : I) :
    (homologyKernelIsoOfSection ε σ hσ i).hom ≫ kernel.ι (homologyMap ε i) =
      homologyMap (kernel.ι ε) i :=
  kernelIsoOfSection_hom_ι (homologyFunctor C c i) ε σ hσ

/-- The inverse preserves the same original ambient-homology reader. -/
@[reassoc]
theorem homologyKernelIsoOfSection_inv_ι (ε : K ⟶ L) (σ : L ⟶ K)
    (hσ : σ ≫ ε = 𝟙 L) (i : I) :
    (homologyKernelIsoOfSection ε σ hσ i).inv ≫ homologyMap (kernel.ι ε) i =
      kernel.ι (homologyMap ε i) :=
  kernelIsoOfSection_inv_ι (homologyFunctor C c i) ε σ hσ

/-- Original cycles followed by the native homology projection and
comparison retain the actual cycles map into the ambient complex. -/
@[reassoc]
theorem homologyKernelIsoOfSection_cycleReader (ε : K ⟶ L) (σ : L ⟶ K)
    (hσ : σ ≫ ε = 𝟙 L) (i : I) :
    (kernel ε).homologyπ i ≫ (homologyKernelIsoOfSection ε σ hσ i).hom ≫
        kernel.ι (homologyMap ε i) =
      cyclesMap (kernel.ι ε) i ≫ K.homologyπ i := by
  rw [homologyKernelIsoOfSection_hom_ι, homologyπ_naturality]

/-- A section makes the original kernel-homology inclusion monic. -/
theorem mono_homologyMap_kernel_ι_of_section (ε : K ⟶ L) (σ : L ⟶ K)
    (hσ : σ ≫ ε = 𝟙 L) (i : I) : Mono (homologyMap (kernel.ι ε) i) := by
  rw [← homologyKernelIsoOfSection_hom_ι ε σ hσ i]
  infer_instance

/-- The canonical comparison does not depend on which actual section
was used to earn its invertibility. -/
theorem homologyKernelIsoOfSection_eq (ε : K ⟶ L) (σ τ : L ⟶ K)
    (hσ : σ ≫ ε = 𝟙 L) (hτ : τ ≫ ε = 𝟙 L) (i : I) :
    homologyKernelIsoOfSection ε σ hσ i = homologyKernelIsoOfSection ε τ hτ i := by
  apply Iso.ext
  rw [homologyKernelIsoOfSection_hom, homologyKernelIsoOfSection_hom]

/-- Coefficient squares preserve the native comparison in arbitrary
degrees and shapes, without a compatibility condition on the sections. -/
theorem homologyKernelIsoOfSection_naturality
    {K₁ K₂ L₁ L₂ : HomologicalComplex C c}
    (ε₁ : K₁ ⟶ L₁) (ε₂ : K₂ ⟶ L₂) (σ₁ : L₁ ⟶ K₁) (σ₂ : L₂ ⟶ K₂)
    (hσ₁ : σ₁ ≫ ε₁ = 𝟙 L₁) (hσ₂ : σ₂ ≫ ε₂ = 𝟙 L₂)
    (α : K₁ ⟶ K₂) (β : L₁ ⟶ L₂) (h : ε₁ ≫ β = α ≫ ε₂) (i : I) :
    homologyMap (kernel.map ε₁ ε₂ α β h) i ≫
        (homologyKernelIsoOfSection ε₂ σ₂ hσ₂ i).hom =
      (homologyKernelIsoOfSection ε₁ σ₁ hσ₁ i).hom ≫
        kernel.map (homologyMap ε₁ i) (homologyMap ε₂ i)
          (homologyMap α i) (homologyMap β i)
          (by rw [← homologyMap_comp, h, homologyMap_comp]) :=
  kernelIsoOfSection_naturality (homologyFunctor C c i)
    ε₁ ε₂ σ₁ σ₂ hσ₁ hσ₂ α β h

end HomologicalComplex
