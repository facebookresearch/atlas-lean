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
# Additive-functor kernel comparisons from an actual section

An actual section of a morphism in an abelian category splits its native
kernel sequence. The existing native splitting remains a splitting after
an additive functor. Its first map is therefore the original mapped kernel.

This earns the canonical kernel comparison isomorphism. The section is
input data; preservation or invertibility of the comparison is concluded.
The comparison is natural in coefficient squares and in the functor itself.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Limits

universe uC vC uD vD

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]

/-- Every additive functor preserves the native kernel of a morphism
with an actual section, using the existing native short-complex splitting. -/
theorem preservesKernel_of_section (F : C ⥤ D) [F.Additive]
    {X Y : C} (f : X ⟶ Y) (s : Y ⟶ X) (hs : s ≫ f = 𝟙 Y) :
    PreservesLimit (parallelPair f 0) F := by
  let S := ShortComplex.kernelSequence f
  let t := ShortComplex.Splitting.ofExactOfSection S
    (ShortComplex.kernelSequence_exact f) s hs (by dsimp [S]; infer_instance)
  apply preservesLimit_of_preserves_limit_cone (kernelIsKernel f)
  exact (isLimitMapConeForkEquiv' F (kernel.condition f)).symm (t.map F).fIsKernel

/-- This is the canonical native kernel comparison, whose invertibility
is earned from the actual section and additivity. -/
def kernelIsoOfSection (F : C ⥤ D) [F.Additive]
    {X Y : C} (f : X ⟶ Y) (s : Y ⟶ X) (hs : s ≫ f = 𝟙 Y) :
    F.obj (kernel f) ≅ kernel (F.map f) := by
  letI : PreservesLimit (parallelPair f 0) F := preservesKernel_of_section F f s hs
  exact PreservesKernel.iso F f

/-- The forward map is the original native comparison. -/
theorem kernelIsoOfSection_hom (F : C ⥤ D) [F.Additive]
    {X Y : C} (f : X ⟶ Y) (s : Y ⟶ X) (hs : s ≫ f = 𝟙 Y) :
    (kernelIsoOfSection F f s hs).hom = kernelComparison f F := by
  letI : PreservesLimit (parallelPair f 0) F := preservesKernel_of_section F f s hs
  exact PreservesKernel.iso_hom F f

/-- The comparison retains the original mapped kernel inclusion. -/
@[reassoc]
theorem kernelIsoOfSection_hom_ι (F : C ⥤ D) [F.Additive]
    {X Y : C} (f : X ⟶ Y) (s : Y ⟶ X) (hs : s ≫ f = 𝟙 Y) :
    (kernelIsoOfSection F f s hs).hom ≫ kernel.ι (F.map f) = F.map (kernel.ι f) := by
  rw [kernelIsoOfSection_hom, kernelComparison_comp_ι]

/-- The inverse reads the same original kernel inclusion. -/
@[reassoc]
theorem kernelIsoOfSection_inv_ι (F : C ⥤ D) [F.Additive]
    {X Y : C} (f : X ⟶ Y) (s : Y ⟶ X) (hs : s ≫ f = 𝟙 Y) :
    (kernelIsoOfSection F f s hs).inv ≫ F.map (kernel.ι f) = kernel.ι (F.map f) := by
  letI : PreservesLimit (parallelPair f 0) F := preservesKernel_of_section F f s hs
  exact PreservesKernel.iso_inv_ι F f

/-- Coefficient-square naturality needs no compatibility between the
chosen sections, since both comparisons are the canonical native maps. -/
theorem kernelIsoOfSection_naturality (F : C ⥤ D) [F.Additive]
    {X Y X' Y' : C} (f : X ⟶ Y) (g : X' ⟶ Y')
    (s : Y ⟶ X) (t : Y' ⟶ X') (hs : s ≫ f = 𝟙 Y) (ht : t ≫ g = 𝟙 Y')
    (p : X ⟶ X') (q : Y ⟶ Y') (h : f ≫ q = p ≫ g) :
    F.map (kernel.map f g p q h) ≫ (kernelIsoOfSection F g t ht).hom =
      (kernelIsoOfSection F f s hs).hom ≫
        kernel.map (F.map f) (F.map g) (F.map p) (F.map q)
          (by rw [← F.map_comp, h, F.map_comp]) := by
  rw [kernelIsoOfSection_hom, kernelIsoOfSection_hom]
  exact (kernelComparison_comp_kernel_map (f := f) (G := F) g p q h).symm

/-- A natural transformation of additive functors preserves the same
comparison square, using its original components on the source kernel. -/
theorem kernelIsoOfSection_natTrans {F G : C ⥤ D} [F.Additive] [G.Additive]
    (α : F ⟶ G) {X Y : C} (f : X ⟶ Y) (s : Y ⟶ X) (hs : s ≫ f = 𝟙 Y) :
    α.app (kernel f) ≫ (kernelIsoOfSection G f s hs).hom =
      (kernelIsoOfSection F f s hs).hom ≫
        kernel.map (F.map f) (G.map f) (α.app X) (α.app Y) (α.naturality f) := by
  apply (cancel_mono (kernel.ι (G.map f))).1
  simp only [Category.assoc, kernelIsoOfSection_hom, kernelComparison_comp_ι,
    kernelComparison_comp_ι_assoc, kernel.map, kernel.lift_ι]
  exact (α.naturality (kernel.ι f)).symm

end CategoryTheory.Limits
