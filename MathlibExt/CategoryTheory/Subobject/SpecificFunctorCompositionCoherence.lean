/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
public import Mathlib.CategoryTheory.Limits.Preserves.Limits
public import MathlibExt.CategoryTheory.Subobject.PreservedIntersection

/-!
# Kernel and cokernel comparison coherence for two specific preserving functors

The hypotheses concern the kernel or cokernel of one arrow and of its actual
mapped arrow. Preservation for the composite is earned by transporting the
mapped parallel-pair diagram and the native composition instance. The direct
comparison equals the two constructed comparison maps. No reflection or
faithfulness is required.
-/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits
universe u v u' v' u'' v'' w

namespace CategoryTheory.Functor

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]
variable {D : Type u'} [Category.{v'} D] [HasZeroMorphisms D]
variable {E : Type u''} [Category.{v''} E] [HasZeroMorphisms E]
variable (F : C ⥤ D) (G : D ⥤ E)
  [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms]
variable {X Y : C} (f : X ⟶ Y)

section Kernel
variable [HasKernel f] [PreservesLimit (parallelPair f 0) F]
  [PreservesLimit (parallelPair (F.map f) 0) G]

private instance preservesCompositeKernel : PreservesLimit (parallelPair f 0) (F ⋙ G) := by
  let e : parallelPair f 0 ⋙ F ≅ parallelPair (F.map f) 0 :=
    parallelPairIsoMk (Iso.refl _) (Iso.refl _)
      (by simp only [Functor.comp_map, parallelPair_map_left, Iso.refl_hom,
        Category.comp_id, Category.id_comp])
      (by simp only [Functor.comp_map, parallelPair_map_right, F.map_zero,
        Iso.refl_hom, Category.comp_id, Category.id_comp])
  letI : PreservesLimit (parallelPair f 0 ⋙ F) G :=
    preservesLimit_of_iso_diagram G e.symm
  exact comp_preservesLimit F G

/-- The direct kernel chart retains the two actual functor maps of its inclusion. -/
@[reassoc]
theorem preservedKernelIso_comp_hom :
    (PreservesKernel.iso (F ⋙ G) f).hom =
      G.map (PreservesKernel.iso F f).hom ≫ (PreservesKernel.iso G (F.map f)).hom := by
  apply (cancel_mono (kernel.ι (G.map (F.map f)))).1
  simp only [Category.assoc, PreservesKernel.iso_hom, kernelComparison_comp_ι,
    ← G.map_comp, Functor.comp_map]

/-- Direct and iterated kernel comparisons have the same actual inclusion equation. -/
@[reassoc]
theorem preservedKernelIso_comp_ι :
    (G.map (PreservesKernel.iso F f).hom ≫ (PreservesKernel.iso G (F.map f)).hom) ≫
        kernel.ι (G.map (F.map f)) = G.map (F.map (kernel.ι f)) := by
  rw [← preservedKernelIso_comp_hom F G f, PreservesKernel.iso_hom,
    kernelComparison_comp_ι]

end Kernel

section Cokernel
variable [HasCokernel f] [PreservesColimit (parallelPair f 0) F]
  [PreservesColimit (parallelPair (F.map f) 0) G]

private instance preservesCompositeCokernel : PreservesColimit (parallelPair f 0) (F ⋙ G) := by
  let e : parallelPair f 0 ⋙ F ≅ parallelPair (F.map f) 0 :=
    parallelPairIsoMk (Iso.refl _) (Iso.refl _)
      (by simp only [Functor.comp_map, parallelPair_map_left, Iso.refl_hom,
        Category.comp_id, Category.id_comp])
      (by simp only [Functor.comp_map, parallelPair_map_right, F.map_zero,
        Iso.refl_hom, Category.comp_id, Category.id_comp])
  letI : PreservesColimit (parallelPair f 0 ⋙ F) G :=
    preservesColimit_of_iso_diagram G e.symm
  exact comp_preservesColimit F G

/-- Direct versus iterated cokernel charts are determined by their actual projection. -/
@[reassoc]
theorem preservedCokernelIso_comp_hom :
    (PreservesCokernel.iso (F ⋙ G) f).hom =
      G.map (PreservesCokernel.iso F f).hom ≫ (PreservesCokernel.iso G (F.map f)).hom := by
  have hp : Epi (((F ⋙ G).map (cokernel.π f)) ≫
      (PreservesCokernel.iso (F ⋙ G) f).hom) := by
    rw [PreservesCokernel.π_iso_hom]
    infer_instance
  letI : Epi ((F ⋙ G).map (cokernel.π f)) :=
    (epi_comp_iff_of_isIso _ _).1 hp
  apply (cancel_epi ((F ⋙ G).map (cokernel.π f))).1
  rw [PreservesCokernel.π_iso_hom, ← Category.assoc, ← G.map_comp,
    PreservesCokernel.π_iso_hom, PreservesCokernel.π_iso_hom]

/-- The iterated chart has the native mapped projection, with no supplied chart equation. -/
@[reassoc]
theorem preservedCokernelIso_comp_π :
    G.map (F.map (cokernel.π f)) ≫
        (G.map (PreservesCokernel.iso F f).hom ≫ (PreservesCokernel.iso G (F.map f)).hom) =
      cokernel.π (G.map (F.map f)) := by
  rw [← preservedCokernelIso_comp_hom F G f, PreservesCokernel.π_iso_hom]

variable {X' Y' : C} (g : X' ⟶ Y') [HasCokernel g]
  [PreservesColimit (parallelPair g 0) F]
  [PreservesColimit (parallelPair (F.map g) 0) G]
variable (a : X ⟶ X') (b : Y ⟶ Y') (h : f ≫ b = a ≫ g)

/-- An actual commuting inclusion square remains natural through both functors.
For family quotients, f and g are the boundary-sum inclusions into the cycle intersections. -/
theorem preservedCokernelIso_comp_square :
    (G.map (PreservesCokernel.iso F f).hom ≫ (PreservesCokernel.iso G (F.map f)).hom) ≫
        cokernel.map (G.map (F.map f)) (G.map (F.map g))
          (G.map (F.map a)) (G.map (F.map b)) (by
            rw [← G.map_comp, ← F.map_comp, h, F.map_comp, G.map_comp]) =
      G.map (F.map (cokernel.map f g a b h)) ≫
        (G.map (PreservesCokernel.iso F g).hom ≫ (PreservesCokernel.iso G (F.map g)).hom) := by
  rw [← preservedCokernelIso_comp_hom F G f, ← preservedCokernelIso_comp_hom F G g]
  exact preserves_cokernel_iso_comp_cokernel_map (F ⋙ G) f g a b h

end Cokernel
end CategoryTheory.Functor

namespace CategoryTheory.Functor

variable {C : Type u} [Category.{v} C] [Abelian C]
  [∀ A : C, CompleteSemilatticeInf (Subobject A)]
variable {D : Type u'} [Category.{v'} D] [Abelian D]
  [∀ A : D, CompleteSemilatticeInf (Subobject A)]
variable {E : Type u''} [Category.{v''} E] [Abelian E]
  [∀ A : E, CompleteSemilatticeInf (Subobject A)]
variable (F : C ⥤ D) (G : D ⥤ E) [F.Additive] [G.Additive]
variable {X : C}
variable {ι : Type w} (U : ι → C) (a : ∀ i, U i ⟶ X) [∀ i, Mono (a i)]
  [∀ i, PreservesLimit (parallelPair (a i) 0) F]
  [∀ i, PreservesLimit (parallelPair (F.map (a i)) 0) G]
  [PreservesLimit (WidePullbackShape.wideCospan X U a) F]
  [PreservesLimit (WidePullbackShape.wideCospan (F.obj X)
    (fun i => F.obj (U i)) (fun i => F.map (a i))) G]

private instance preservesCompositeIntersection :
    PreservesLimit (WidePullbackShape.wideCospan X U a) (F ⋙ G) := by
  letI : PreservesLimit (WidePullbackShape.wideCospan X U a ⋙ F) G :=
    preservesLimit_of_iso_diagram G (intersectionDiagramIso F U a).symm
  exact comp_preservesLimit F G

/-- The direct and iterated family limit charts agree at their actual target inclusion. -/
@[reassoc]
theorem preservedIntersectionIso_comp_hom :
    (preservedIntersectionIso (F ⋙ G) U a).hom =
      G.map (preservedIntersectionIso F U a).hom ≫
        (preservedIntersectionIso G (fun i => F.obj (U i)) (fun i => F.map (a i))).hom := by
  apply (cancel_mono
    (Subobject.arrowIntersection (fun i => G.obj (F.obj (U i)))
      (fun i => G.map (F.map (a i)))).arrow).1
  rw [preservedIntersectionIso_base, Category.assoc, preservedIntersectionIso_base,
    ← G.map_comp, preservedIntersectionIso_base]

/-- The iterated chart carries the original inclusion through the two actual functor maps. -/
@[reassoc]
theorem preservedIntersectionIso_comp_base :
    (G.map (preservedIntersectionIso F U a).hom ≫
      (preservedIntersectionIso G (fun i => F.obj (U i)) (fun i => F.map (a i))).hom) ≫
        (Subobject.arrowIntersection (fun i => G.obj (F.obj (U i)))
          (fun i => G.map (F.map (a i)))).arrow =
      G.map (F.map (Subobject.arrowIntersection U a).arrow) := by
  rw [← preservedIntersectionIso_comp_hom F G U a, preservedIntersectionIso_base]

/-- The same coherence is visible on every family projection, rather than only on objects. -/
@[reassoc]
theorem preservedIntersectionIso_comp_π (i : ι) :
    (G.map (preservedIntersectionIso F U a).hom ≫
      (preservedIntersectionIso G (fun i => F.obj (U i)) (fun i => F.map (a i))).hom) ≫
        Subobject.arrowIntersectionProjection (fun i => G.obj (F.obj (U i)))
          (fun i => G.map (F.map (a i))) i =
      G.map (F.map (Subobject.arrowIntersectionProjection U a i)) := by
  rw [← preservedIntersectionIso_comp_hom F G U a, preservedIntersectionIso_π]

end CategoryTheory.Functor
