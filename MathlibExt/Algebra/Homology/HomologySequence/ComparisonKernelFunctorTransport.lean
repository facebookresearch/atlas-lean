/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomologicalComplex.MapHomologyIso
public import MathlibExt.Algebra.Homology.HomologySequence.ComparisonKernelMaps
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels

/-!
# Exact-functor transport of homology comparison kernels

An additive functor between abelian categories preserving finite limits and
finite colimits transports kernels and cokernels of homology maps to those
of the mapped complex morphisms. These isomorphisms preserve the kernel
inclusions and cokernel projections, and are natural in commuting squares.

For a morphism of short complexes, the kernel of its preceding homology
cokernel map has the resulting natural transport isomorphism. The abelian categories and complex shape are arbitrary.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits

universe uC vC uD vD uI

namespace HomologicalComplex.HomologySequence.ComparisonKernel

namespace FunctorTransport

variable {C : Type uC} [Category.{vC} C] [Abelian C]
variable {D : Type uD} [Category.{vD} D] [Abelian D]
variable (F : C ⥤ D) [F.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]
variable {I : Type uI} {c : ComplexShape I}

private theorem homologyIso_inv_square {K L : HomologicalComplex C c}
    (f : K ⟶ L) (i : I) :
    F.map (HomologicalComplex.homologyMap f i) ≫
        ((F.mapHomologicalComplexHomologyIso c i).app L).inv =
      ((F.mapHomologicalComplexHomologyIso c i).app K).inv ≫
        HomologicalComplex.homologyMap ((F.mapHomologicalComplex c).map f) i :=
  (F.mapHomologicalComplexHomologyIso c i).inv.naturality f

/-- The kernel of a homology comparison is transported using the mapped complex map and the homology comparisons. -/
def homologyKernelIso {K L : HomologicalComplex C c} (f : K ⟶ L) (i : I) :
    F.obj (kernel (HomologicalComplex.homologyMap f i)) ≅
      kernel (HomologicalComplex.homologyMap ((F.mapHomologicalComplex c).map f) i) :=
  PreservesKernel.iso F (HomologicalComplex.homologyMap f i) ≪≫
    kernel.mapIso (f := F.map (HomologicalComplex.homologyMap f i))
      (HomologicalComplex.homologyMap ((F.mapHomologicalComplex c).map f) i)
      ((F.mapHomologicalComplexHomologyIso c i).app K).symm
      ((F.mapHomologicalComplexHomologyIso c i).app L).symm
      (homologyIso_inv_square F f i)

/-- The cokernel of the same homology map has the analogous
comparison, using preservation of finite colimits. -/
def homologyCokernelIso {K L : HomologicalComplex C c} (f : K ⟶ L) (i : I) :
    F.obj (cokernel (HomologicalComplex.homologyMap f i)) ≅
      cokernel (HomologicalComplex.homologyMap ((F.mapHomologicalComplex c).map f) i) :=
  PreservesCokernel.iso F (HomologicalComplex.homologyMap f i) ≪≫
    cokernel.mapIso (f := F.map (HomologicalComplex.homologyMap f i))
      (HomologicalComplex.homologyMap ((F.mapHomologicalComplex c).map f) i)
      ((F.mapHomologicalComplexHomologyIso c i).app K).symm
      ((F.mapHomologicalComplexHomologyIso c i).app L).symm
      (homologyIso_inv_square F f i)

/-- The kernel comparison is characterized by the mapped kernel inclusion. -/
@[reassoc]
theorem homologyKernelIso_hom_ι {K L : HomologicalComplex C c}
    (f : K ⟶ L) (i : I) :
    (homologyKernelIso F f i).hom ≫
        kernel.ι (HomologicalComplex.homologyMap ((F.mapHomologicalComplex c).map f) i) =
      F.map (kernel.ι (HomologicalComplex.homologyMap f i)) ≫
        ((F.mapHomologicalComplexHomologyIso c i).app K).inv := by
  simp only [homologyKernelIso, Iso.trans_hom, kernel.mapIso_hom,
    Category.assoc, kernel.lift_ι, PreservesKernel.iso_hom,
    kernelComparison_comp_ι_assoc]

/-- The cokernel comparison retains the cokernel projection. -/
@[reassoc]
theorem π_homologyCokernelIso_hom {K L : HomologicalComplex C c}
    (f : K ⟶ L) (i : I) :
    F.map (cokernel.π (HomologicalComplex.homologyMap f i)) ≫
        (homologyCokernelIso F f i).hom =
      ((F.mapHomologicalComplexHomologyIso c i).app L).inv ≫
        cokernel.π (HomologicalComplex.homologyMap ((F.mapHomologicalComplex c).map f) i) := by
  simp only [homologyCokernelIso, Iso.trans_hom, cokernel.mapIso_hom,
    ← Category.assoc, PreservesCokernel.π_iso_hom, cokernel.π_desc]

private theorem homology_square {K L K' L' : HomologicalComplex C c}
    (f : K ⟶ L) (g : K' ⟶ L') (u : K ⟶ K') (v : L ⟶ L')
    (w : f ≫ v = u ≫ g) (i : I) :
    HomologicalComplex.homologyMap f i ≫ HomologicalComplex.homologyMap v i =
      HomologicalComplex.homologyMap u i ≫ HomologicalComplex.homologyMap g i := by
  simpa only [HomologicalComplex.homologyMap_comp] using
    congrArg (fun h => HomologicalComplex.homologyMap h i) w

private theorem mapped_square {K L K' L' : HomologicalComplex C c}
    (f : K ⟶ L) (g : K' ⟶ L') (u : K ⟶ K') (v : L ⟶ L')
    (w : f ≫ v = u ≫ g) :
    (F.mapHomologicalComplex c).map f ≫ (F.mapHomologicalComplex c).map v =
      (F.mapHomologicalComplex c).map u ≫ (F.mapHomologicalComplex c).map g := by
  rw [← Functor.map_comp, w, Functor.map_comp]

/-- A commuting square of complex maps transports naturally on
the kernels of its homology maps. -/
@[reassoc]
theorem homologyKernelIso_naturality {K L K' L' : HomologicalComplex C c}
    (f : K ⟶ L) (g : K' ⟶ L') (u : K ⟶ K') (v : L ⟶ L')
    (w : f ≫ v = u ≫ g) (i : I) :
    F.map (kernel.map (HomologicalComplex.homologyMap f i)
        (HomologicalComplex.homologyMap g i)
        (HomologicalComplex.homologyMap u i) (HomologicalComplex.homologyMap v i)
        (homology_square f g u v w i)) ≫ (homologyKernelIso F g i).hom =
      (homologyKernelIso F f i).hom ≫
        kernel.map (HomologicalComplex.homologyMap ((F.mapHomologicalComplex c).map f) i)
          (HomologicalComplex.homologyMap ((F.mapHomologicalComplex c).map g) i)
          (HomologicalComplex.homologyMap ((F.mapHomologicalComplex c).map u) i)
          (HomologicalComplex.homologyMap ((F.mapHomologicalComplex c).map v) i)
          (homology_square _ _ _ _ (mapped_square F f g u v w) i) := by
  apply (cancel_mono
    (kernel.ι (HomologicalComplex.homologyMap ((F.mapHomologicalComplex c).map g) i))).1
  simp only [Category.assoc, homologyKernelIso_hom_ι, kernel.lift_ι,
    homologyKernelIso_hom_ι_assoc]
  rw [← Category.assoc, ← F.map_comp, kernel.lift_ι, F.map_comp, Category.assoc,
    homologyIso_inv_square]

/-- The same square transports naturally on cokernels; the functor's
finite-colimit preservation supplies epimorphism preservation. -/
@[reassoc]
theorem homologyCokernelIso_naturality {K L K' L' : HomologicalComplex C c}
    (f : K ⟶ L) (g : K' ⟶ L') (u : K ⟶ K') (v : L ⟶ L')
    (w : f ≫ v = u ≫ g) (i : I) :
    F.map (cokernel.map (HomologicalComplex.homologyMap f i)
        (HomologicalComplex.homologyMap g i)
        (HomologicalComplex.homologyMap u i) (HomologicalComplex.homologyMap v i)
        (homology_square f g u v w i)) ≫ (homologyCokernelIso F g i).hom =
      (homologyCokernelIso F f i).hom ≫
        cokernel.map (HomologicalComplex.homologyMap ((F.mapHomologicalComplex c).map f) i)
          (HomologicalComplex.homologyMap ((F.mapHomologicalComplex c).map g) i)
          (HomologicalComplex.homologyMap ((F.mapHomologicalComplex c).map u) i)
          (HomologicalComplex.homologyMap ((F.mapHomologicalComplex c).map v) i)
          (homology_square _ _ _ _ (mapped_square F f g u v w) i) := by
  letI : Epi (F.map (cokernel.π (HomologicalComplex.homologyMap f i))) :=
    (epi_comp_iff_of_isIso _
      (PreservesCokernel.iso F (HomologicalComplex.homologyMap f i)).hom).1
      (by rw [PreservesCokernel.π_iso_hom]; infer_instance)
  apply (cancel_epi (F.map (cokernel.π (HomologicalComplex.homologyMap f i)))).1
  simp only [Category.assoc, π_homologyCokernelIso_hom, cokernel.π_desc,
    π_homologyCokernelIso_hom_assoc]
  rw [← Category.assoc, ← F.map_comp, cokernel.π_desc, F.map_comp, Category.assoc,
    π_homologyCokernelIso_hom, ← Category.assoc,
    homologyIso_inv_square, Category.assoc]

variable {S T S' T' : ShortComplex (HomologicalComplex C c)}

/-- The preceding homology cokernel map commutes with transport. -/
@[reassoc]
theorem cokernelMap_homologyCokernelIso (φ : S ⟶ T) (i : I) :
    F.map (cokernelMap φ i) ≫ (homologyCokernelIso F T.g i).hom =
      (homologyCokernelIso F S.g i).hom ≫
        cokernelMap ((F.mapHomologicalComplex c).mapShortComplex.map φ) i := by
  simpa only [cokernelMap] using
    homologyCokernelIso_naturality F S.g T.g φ.τ₂ φ.τ₃ φ.comm₂₃.symm i

/-- Transport of the kernel of the preceding homology cokernel map. -/
def extraKernelIso (φ : S ⟶ T) (i : I) :
    F.obj (extraKernel φ i) ≅
      extraKernel ((F.mapHomologicalComplex c).mapShortComplex.map φ) i :=
  PreservesKernel.iso F (cokernelMap φ i) ≪≫
    kernel.mapIso (f := F.map (cokernelMap φ i))
      (cokernelMap ((F.mapHomologicalComplex c).mapShortComplex.map φ) i)
      (homologyCokernelIso F S.g i) (homologyCokernelIso F T.g i)
      (cokernelMap_homologyCokernelIso F φ i)

/-- The comparison-kernel transport preserves its inclusion into the preceding
homology cokernel. -/
@[reassoc]
theorem extraKernelIso_hom_ι (φ : S ⟶ T) (i : I) :
    (extraKernelIso F φ i).hom ≫
        kernel.ι (cokernelMap ((F.mapHomologicalComplex c).mapShortComplex.map φ) i) =
      F.map (kernel.ι (cokernelMap φ i)) ≫ (homologyCokernelIso F S.g i).hom := by
  simp only [extraKernelIso, Iso.trans_hom, kernel.mapIso_hom,
    Category.assoc, kernel.lift_ι, PreservesKernel.iso_hom,
    kernelComparison_comp_ι_assoc]

/-- A commuting square between morphisms of short complexes remains a square
after applying the functor to each complex. -/
private theorem mappedComparisonSquare (φ : S ⟶ T) (φ' : S' ⟶ T')
    (α : S ⟶ S') (β : T ⟶ T') (h : φ ≫ β = α ≫ φ') :
    (F.mapHomologicalComplex c).mapShortComplex.map φ ≫
        (F.mapHomologicalComplex c).mapShortComplex.map β =
      (F.mapHomologicalComplex c).mapShortComplex.map α ≫
        (F.mapHomologicalComplex c).mapShortComplex.map φ' := by
  rw [← Functor.map_comp, h, Functor.map_comp]

/-- The maps on comparison kernels are natural under exact-functor transport. -/
@[reassoc]
theorem extraKernelIso_naturality (φ : S ⟶ T) (φ' : S' ⟶ T')
    (α : S ⟶ S') (β : T ⟶ T') (h : φ ≫ β = α ≫ φ') (i : I) :
    F.map (extraKernelMap φ φ' α β h i) ≫ (extraKernelIso F φ' i).hom =
      (extraKernelIso F φ i).hom ≫
        extraKernelMap ((F.mapHomologicalComplex c).mapShortComplex.map φ)
          ((F.mapHomologicalComplex c).mapShortComplex.map φ')
          ((F.mapHomologicalComplex c).mapShortComplex.map α)
          ((F.mapHomologicalComplex c).mapShortComplex.map β)
          (mappedComparisonSquare F φ φ' α β h) i := by
  apply (cancel_mono
    (kernel.ι (cokernelMap ((F.mapHomologicalComplex c).mapShortComplex.map φ') i))).1
  simp only [Category.assoc, extraKernelIso_hom_ι, extraKernelMap_ι,
    extraKernelIso_hom_ι_assoc]
  rw [← Category.assoc, ← F.map_comp, extraKernelMap_ι, F.map_comp,
    Category.assoc, cokernelMap_homologyCokernelIso]

end FunctorTransport

end HomologicalComplex.HomologySequence.ComparisonKernel
