/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Category.ModuleCat.Sheaf.InternalModuleEquivalence
public import MathlibExt.CategoryTheory.Monoidal.Cartesian.ModulePreadditive
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Limits
public import Mathlib.Algebra.Category.ModuleCat.Kernels
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels

/-!
# Sections of internal module kernels

Under the equivalence between modules internal to sheaves and sheaves of modules over a
fixed ring sheaf, the native kernel has at each stage the linear kernel over the ring of
sections. The inclusion and universal lift are the inclusion and corestriction on sections.
-/

@[expose] public noncomputable section

open CategoryTheory Limits Opposite
open scoped AddMonObj MonObj CategoryTheory.InternalSheafAlgebra

namespace CategoryTheory.ModuleObj

universe u v w

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) (R : Sheaf J CommRingCat.{w})

attribute [local instance] CommRingObj.ofSheaf ModuleCat.hasKernels_moduleCat


private local instance : (moduleSheafEquivalence J R).inverse.PreservesZeroMorphisms where
  map_zero _ _ := by
    apply ModuleObjCat.hom_ext
    apply ObjectProperty.hom_ext
    ext U x
    rfl

private local instance (U : Cᵒᵖ) :
    (SheafOfModules.evaluation (underlyingRingSheaf J R) U).PreservesZeroMorphisms where
  map_zero _ _ := rfl

variable {M N P : SheafOfModules.{w} (underlyingRingSheaf J R)} (f : M ⟶ N)

/-- The image of the native sheaf-module kernel under the fixed-ring equivalence. -/
abbrev internalKernel (f : M ⟶ N) := (moduleSheafEquivalence J R).inverse.obj (kernel f)

/-- The native kernel inclusion, regarded as an internal module morphism. -/
abbrev internalKernelι : internalKernel J R f ⟶ (moduleSheafEquivalence J R).inverse.obj M :=
  (moduleSheafEquivalence J R).inverse.map (kernel.ι f)

/-- The transported inclusion gives a limiting kernel fork for the actual internal map. -/
@[no_expose]
def internalKernelIsLimit : IsLimit
    (KernelFork.ofι (f := (moduleSheafEquivalence J R).inverse.map f) (internalKernelι J R f)
      (by rw [← (moduleSheafEquivalence J R).inverse.map_comp, kernel.condition,
        Functor.map_zero])) :=
  isLimitOfHasKernelOfPreservesLimit (moduleSheafEquivalence J R).inverse f

/-- The canonical section comparison is linear over the ring of sections. Its source is
also the carrier of the corresponding internal kernel at `U`. -/
@[no_expose]
def kernelSectionEquiv (U : Cᵒᵖ) :
    (kernel f).val.obj U ≃ₗ[(underlyingRingSheaf J R).obj.obj U] (f.val.app U).hom.ker :=
  ((PreservesKernel.iso (SheafOfModules.evaluation (underlyingRingSheaf J R) U) f) ≪≫
    ModuleCat.kernelIsoKer (f.val.app U)).toLinearEquiv

/-- The inclusion of the sectionwise kernel is the section of the transported inclusion. -/
theorem kernelSectionEquiv_val (U : Cᵒᵖ) (s : (kernel f).val.obj U) :
    (kernelSectionEquiv J R f U s).val = (internalKernelι J R f).hom.hom.app U s := by
  let E := SheafOfModules.evaluation (underlyingRingSheaf J R) U
  let e := (PreservesKernel.iso E f) ≪≫ ModuleCat.kernelIsoKer (E.map f)
  have h : e.hom ≫ ModuleCat.ofHom (E.map f).hom.ker.subtype = E.map (kernel.ι f) := by
    dsimp only [e]
    rw [Iso.trans_hom, Category.assoc, ModuleCat.kernelIsoKer_hom_ker_subtype,
      PreservesKernel.iso_hom, kernelComparison_comp_ι]
  exact congrArg (fun k : E.obj (kernel f) ⟶ E.obj M ↦ k s) h

/-- The actual internal action on a kernel section becomes multiplication by the same
section of the scalar ring under the section comparison. -/
theorem kernelSectionEquiv_smul (U : Cᵒᵖ) (r : (underlyingRingSheaf J R).obj.obj U)
    (s : (kernel f).val.obj U) :
    kernelSectionEquiv J R f U
      ((internalKernel J R f).moduleObj.toModObj.smul.hom.app U (r, s)) =
      r • kernelSectionEquiv J R f U s :=
  (kernelSectionEquiv J R f U).map_smul r s

/-- Restricting a kernel section restricts its underlying section of the source module. -/
theorem kernelSectionEquiv_restrict {U V : Cᵒᵖ} (i : U ⟶ V) (s : (kernel f).val.obj U) :
    (kernelSectionEquiv J R f V ((internalKernel J R f).X.obj.map i s)).val =
      ((moduleSheafEquivalence J R).inverse.obj M).X.obj.map i
        (kernelSectionEquiv J R f U s).val := by
  let t : (kernel f).val.obj V := (internalKernel J R f).X.obj.map i s
  let restrict : M.val.obj U → M.val.obj V :=
    (moduleSheafEquivalence J R).inverse.obj M |>.X.obj.map i
  change (kernelSectionEquiv J R f V t).val = restrict (kernelSectionEquiv J R f U s).val
  refine (kernelSectionEquiv_val J R f V t).trans ?_
  refine Eq.trans ?_ (congrArg restrict (kernelSectionEquiv_val J R f U s).symm)
  let A := (internalKernel J R f).X.obj.obj U
  let B := ((moduleSheafEquivalence J R).inverse.obj M).X.obj.obj V
  exact congrArg (fun k : A ⟶ B ↦ k s) ((internalKernelι J R f).hom.hom.naturality i)

/-- The lift of a map killed by `f`, transported from the native sheaf-module kernel. -/
abbrev internalKernelLift (g : P ⟶ M) (hg : g ≫ f = 0) :
    (moduleSheafEquivalence J R).inverse.obj P ⟶ internalKernel J R f :=
  (moduleSheafEquivalence J R).inverse.map (kernel.lift f g hg)

/-- The internal kernel lift composes with the inclusion to give the given map. -/
@[reassoc (attr := simp)]
theorem internalKernelLift_ι (g : P ⟶ M) (hg : g ≫ f = 0) :
    internalKernelLift J R f g hg ≫ internalKernelι J R f =
      (moduleSheafEquivalence J R).inverse.map g := by
  rw [internalKernelLift, internalKernelι, ← Functor.map_comp, kernel.lift_ι]

/-- The transported lift is the unique internal module morphism with the prescribed composite
with the kernel inclusion. -/
theorem internalKernelLift_unique (g : P ⟶ M) (hg : g ≫ f = 0)
    (k : (moduleSheafEquivalence J R).inverse.obj P ⟶ internalKernel J R f)
    (hk : k ≫ internalKernelι J R f = (moduleSheafEquivalence J R).inverse.map g) :
    k = internalKernelLift J R f g hg :=
  Fork.IsLimit.hom_ext (internalKernelIsLimit J R f)
    (hk.trans (internalKernelLift_ι J R f g hg).symm)

/-- The internal kernel lift on sections is the literal corestriction into the linear kernel. -/
theorem internalKernelLift_apply (g : P ⟶ M) (hg : g ≫ f = 0) (U : Cᵒᵖ) (s : P.val.obj U) :
    kernelSectionEquiv J R f U ((internalKernelLift J R f g hg).hom.hom.app U s) =
      ⟨g.val.app U s, LinearMap.mem_ker.mpr (by
        have h := congrArg (fun k : P ⟶ N ↦ k.val.app U s) hg
        exact h)⟩ := by
  apply Subtype.ext
  let t : (kernel f).val.obj U := (internalKernelLift J R f g hg).hom.hom.app U s
  change (kernelSectionEquiv J R f U t).val = g.val.app U s
  refine (kernelSectionEquiv_val J R f U t).trans ?_
  let F := (moduleSheafEquivalence J R).inverse
  exact congrArg (fun k : F.obj P ⟶ F.obj M ↦ k.hom.hom.app U s)
    (internalKernelLift_ι J R f g hg)

end CategoryTheory.ModuleObj
