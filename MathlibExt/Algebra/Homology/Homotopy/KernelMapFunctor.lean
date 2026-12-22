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

public import MathlibExt.Algebra.Homology.Homotopy.KernelMap

/-!
# Functor transport of restricted kernel homotopies

An additive functor transports the constructed kernel homotopy through the native
comparison isomorphisms when its functor on complexes preserves the two specified
kernel diagrams. The transport equation retains the original inclusions and the
original homotopy components. No preservation of all limits or homology is required.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v u' v' w

namespace Homotopy

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasFiniteLimits C]
variable {D : Type u'} [Category.{v'} D] [Preadditive D] [HasFiniteLimits D]
variable {I : Type w} {c : ComplexShape I}
variable {K₀ K₁ L₀ L₁ : HomologicalComplex C c}
variable (F : C ⥤ D) [F.Additive]
variable (a : K₁ ⟶ K₀) (b : L₁ ⟶ L₀)
variable [PreservesLimit (parallelPair a 0) (F.mapHomologicalComplex c)]
variable [PreservesLimit (parallelPair b 0) (F.mapHomologicalComplex c)]

omit [PreservesLimit (parallelPair b 0) (F.mapHomologicalComplex c)] in
/-- Preservation of the source kernel transports the component annihilation condition
through its original inclusion. -/
theorem kernelMapComponent_map_condition (h : ∀ i j, K₁.X i ⟶ L₁.X j)
    (hzero : ∀ i j, (kernel.ι a).f i ≫ h i j ≫ b.f j = 0) :
    ∀ i j, (kernel.ι ((F.mapHomologicalComplex c).map a)).f i ≫ F.map (h i j) ≫
      ((F.mapHomologicalComplex c).map b).f j = 0 := by
  intro i j
  have ha : (PreservesKernel.iso (F.mapHomologicalComplex c) a).inv.f i ≫
      F.map ((kernel.ι a).f i) =
      (kernel.ι ((F.mapHomologicalComplex c).map a)).f i := by
    simpa only [HomologicalComplex.comp_f] using congrArg (fun t => t.f i)
      (PreservesKernel.iso_inv_ι (F.mapHomologicalComplex c) a)
  calc
    _ = (PreservesKernel.iso (F.mapHomologicalComplex c) a).inv.f i ≫
        F.map ((kernel.ι a).f i ≫ h i j ≫ b.f j) := by
      rw [← ha, Category.assoc, ← F.map_comp, ← F.map_comp]
    _ = 0 := by rw [hzero i j, F.map_zero, comp_zero]

/-- The component constructed after coefficient change agrees with the image of the
original component, through the native comparisons for the two specified kernels. -/
@[reassoc]
theorem kernelMapComponent_map (h : ∀ i j, K₁.X i ⟶ L₁.X j)
    (hzero : ∀ i j, (kernel.ι a).f i ≫ h i j ≫ b.f j = 0) (i j : I) :
    (PreservesKernel.iso (F.mapHomologicalComplex c) a).hom.f i ≫
        kernelMapComponent ((F.mapHomologicalComplex c).map a)
          ((F.mapHomologicalComplex c).map b) (fun i j => F.map (h i j))
          (by exact kernelMapComponent_map_condition F a b h hzero) i j =
      F.map (kernelMapComponent a b h hzero i j) ≫
        (PreservesKernel.iso (F.mapHomologicalComplex c) b).hom.f j := by
  let a' := (F.mapHomologicalComplex c).map a
  let b' := (F.mapHomologicalComplex c).map b
  let eₐ := (HomologicalComplex.eval D c i).mapIso
    (PreservesKernel.iso (F.mapHomologicalComplex c) a)
  let eᵦ := (HomologicalComplex.eval D c j).mapIso
    (PreservesKernel.iso (F.mapHomologicalComplex c) b)
  have ha : eₐ.inv ≫ F.map ((kernel.ι a).f i) = (kernel.ι a').f i := by
    simpa only [HomologicalComplex.comp_f] using congrArg (fun t => t.f i)
      (PreservesKernel.iso_inv_ι (F.mapHomologicalComplex c) a)
  have haHom : eₐ.hom ≫ (kernel.ι a').f i = F.map ((kernel.ι a).f i) := by
    rw [← ha, ← Category.assoc, Iso.hom_inv_id, Category.id_comp]
  have hb : eᵦ.inv ≫ F.map ((kernel.ι b).f j) = (kernel.ι b').f j := by
    simpa only [HomologicalComplex.comp_f] using congrArg (fun t => t.f j)
      (PreservesKernel.iso_inv_ι (F.mapHomologicalComplex c) b)
  have hbHom : eᵦ.hom ≫ (kernel.ι b').f j = F.map ((kernel.ι b).f j) := by
    rw [← hb, ← Category.assoc, Iso.hom_inv_id, Category.id_comp]
  apply (cancel_mono ((kernel.ι b').f j)).mp
  change (eₐ.hom ≫ kernelMapComponent a' b' (fun i j => F.map (h i j))
      (by exact kernelMapComponent_map_condition F a b h hzero) i j) ≫
      (kernel.ι b').f j =
    (F.map (kernelMapComponent a b h hzero i j) ≫ eᵦ.hom) ≫ (kernel.ι b').f j
  calc
    _ = eₐ.hom ≫ (kernel.ι a').f i ≫ F.map (h i j) := by
      rw [Category.assoc, kernelMapComponent_ι]
    _ = F.map ((kernel.ι a).f i) ≫ F.map (h i j) := by
      rw [← Category.assoc, haHom]
    _ = F.map ((kernel.ι a).f i ≫ h i j) := (F.map_comp _ _).symm
    _ = F.map (kernelMapComponent a b h hzero i j ≫ (kernel.ι b).f j) := by
      rw [kernelMapComponent_ι]
    _ = _ := by rw [F.map_comp, Category.assoc, hbHom]

/-- The actual homotopy on the mapped kernels transports the original restricted
homotopy component by component. Its endpoint maps are the native kernel maps of
the mapped original squares. -/
@[reassoc]
theorem kernelMapHomotopy_map {f₀ g₀ : K₀ ⟶ L₀} {f g : K₁ ⟶ L₁}
    (hf : a ≫ f₀ = f ≫ b) (hg : a ≫ g₀ = g ≫ b) (H : Homotopy f g)
    (hzero : ∀ i j, (kernel.ι a).f i ≫ H.hom i j ≫ b.f j = 0) (i j : I) :
    (PreservesKernel.iso (F.mapHomologicalComplex c) a).hom.f i ≫
        (kernelMapHomotopy ((F.mapHomologicalComplex c).map a)
          ((F.mapHomologicalComplex c).map b)
          (by simpa only [Functor.map_comp] using
            congrArg (F.mapHomologicalComplex c).map hf)
          (by simpa only [Functor.map_comp] using
            congrArg (F.mapHomologicalComplex c).map hg)
          (F.mapHomotopy H)
          (by exact kernelMapComponent_map_condition F a b H.hom hzero)).hom i j =
      F.map ((kernelMapHomotopy a b hf hg H hzero).hom i j) ≫
        (PreservesKernel.iso (F.mapHomologicalComplex c) b).hom.f j :=
  kernelMapComponent_map F a b H.hom hzero i j

end Homotopy
