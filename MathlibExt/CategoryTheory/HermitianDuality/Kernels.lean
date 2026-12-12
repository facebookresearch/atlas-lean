/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.HermitianDuality.ZeroMorphisms
public import Mathlib.CategoryTheory.Limits.Shapes.Kernels

/-!
# Universal kernels and cokernels of adjointable pairs

In a category `C` with zero morphisms, fix a zero-preserving functor `D : Cᵒᵖ ⥤ C`
and natural map `δ : 𝟭 C ⟶ D.rightOp ⋙ D`. An adjointable inclusion `k : K ⟶ X`
annihilated by `f : X ⟶ Y` is a kernel if `k.hom` is an ambient kernel of `f.hom`
and `k.adjoint` is an ambient cokernel of `f.adjoint`. These two universal properties
supply the forward and adjoint maps of the unique pair lift.

Swapping the pairs gives the dual construction for cokernels. These are local
universal-property statements about the given maps. They require neither
global existence of ambient kernels and cokernels nor additivity, bidual
invertibility, or nondegeneracy of the Hermitian forms.
-/

@[expose] public section

noncomputable section

open CategoryTheory.Limits

universe v u

namespace CategoryTheory.HermitianDuality.HermitianObject.Hom

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]
  {D : Cᵒᵖ ⥤ C} {δ : 𝟭 C ⟶ D.rightOp ⋙ D} [D.PreservesZeroMorphisms]
  {K X Y Z : HermitianObject D δ}

variable (k : K ⟶ X) (f : X ⟶ Y) (w : k ≫ f = 0)
  (hi : IsLimit (KernelFork.ofι k.hom ((comp_eq_zero_iff k f).mp w).1))
  (hr : IsColimit (CokernelCofork.ofπ k.adjoint ((comp_eq_zero_iff k f).mp w).2))

/-- In a category `C` with zero morphisms, let `D : Cᵒᵖ ⥤ C` preserve them and let
`δ : 𝟭 C ⟶ D.rightOp ⋙ D` be natural. For Hermitian objects `K`, `X`, `Y`, `Z`,
given `k : K ⟶ X`, `f : X ⟶ Y`, `w : k ≫ f = 0`, a limiting ambient kernel fork
`hi` of `f.hom` with leg `k.hom` and a colimiting ambient cokernel cofork `hr` of
`f.adjoint` with leg `k.adjoint`, each `g : Z ⟶ X` with `wg : g ≫ f = 0` determines a pair
`Z ⟶ K`.
Its forward map is `hi.lift (KernelFork.ofι g.hom _)`; its adjoint is
`hr.desc (CokernelCofork.ofπ g.adjoint _)`, and the pair satisfies the Hermitian relation. -/
def kernelLift (g : Z ⟶ X) (wg : g ≫ f = 0) : Z ⟶ K := by
  let a := KernelFork.IsLimit.lift' hi g.hom ((comp_eq_zero_iff g f).mp wg).1
  let b := CokernelCofork.IsColimit.desc' hr g.adjoint ((comp_eq_zero_iff g f).mp wg).2
  have ha : a.1 ≫ k.hom = g.hom := a.2
  have hb : k.adjoint ≫ b.1 = g.adjoint := b.2
  letI : Epi k.adjoint := epi_of_isColimit_cofork hr
  refine { hom := a.1, adjoint := b.1, relation := ?_ }
  apply (cancel_epi k.adjoint).mp
  calc
    k.adjoint ≫ (b.1 ≫ Z.form) = g.adjoint ≫ Z.form := by
      rw [← Category.assoc, hb]
    _ = X.form ≫ D.map g.hom.op := g.relation
    _ = X.form ≫ D.map (a.1 ≫ k.hom).op := by rw [ha]
    _ = (X.form ≫ D.map k.hom.op) ≫ D.map a.1.op := by
      simp only [op_comp, D.map_comp, Category.assoc]
    _ = (k.adjoint ≫ K.form) ≫ D.map a.1.op := by rw [k.relation]
    _ = k.adjoint ≫ (K.form ≫ D.map a.1.op) := Category.assoc _ _ _

/-- In `C` with zero morphisms, for zero-preserving `D : Cᵒᵖ ⥤ C` and natural `δ`, let
`k : K ⟶ X`, `f : X ⟶ Y` satisfy `w : k ≫ f = 0`. If `hi` is a limiting kernel fork
of `f.hom` with leg `k.hom`, and `hr` a colimiting cokernel cofork of `f.adjoint` with
leg `k.adjoint`, then for `g : Z ⟶ X` with `wg : g ≫ f = 0`,
`(kernelLift k f w hi hr g wg).hom = hi.lift (KernelFork.ofι g.hom _)`. -/
theorem kernelLift_hom (g : Z ⟶ X) (wg : g ≫ f = 0) :
    (kernelLift k f w hi hr g wg).hom =
      hi.lift (KernelFork.ofι g.hom ((comp_eq_zero_iff g f).mp wg).1) := rfl

/-- In `C` with zero morphisms, for zero-preserving `D : Cᵒᵖ ⥤ C` and natural `δ`, let
`k : K ⟶ X`, `f : X ⟶ Y` satisfy `w : k ≫ f = 0`. If `hi` is a limiting kernel fork
of `f.hom` with leg `k.hom`, and `hr` a colimiting cokernel cofork of `f.adjoint` with
leg `k.adjoint`, then for `g : Z ⟶ X` with `wg : g ≫ f = 0`,
`(kernelLift k f w hi hr g wg).adjoint = hr.desc (CokernelCofork.ofπ g.adjoint _)`. -/
theorem kernelLift_adjoint (g : Z ⟶ X) (wg : g ≫ f = 0) :
    (kernelLift k f w hi hr g wg).adjoint =
      hr.desc (CokernelCofork.ofπ g.adjoint ((comp_eq_zero_iff g f).mp wg).2) := rfl

/-- In `C` with zero morphisms, for zero-preserving `D : Cᵒᵖ ⥤ C` and natural `δ`, let
`k : K ⟶ X`, `f : X ⟶ Y` satisfy `w : k ≫ f = 0`. If `hi` is a limiting kernel fork
of `f.hom` with leg `k.hom`, and `hr` a colimiting cokernel cofork of `f.adjoint` with
leg `k.adjoint`, then every `g : Z ⟶ X` with `wg : g ≫ f = 0` satisfies
`kernelLift k f w hi hr g wg ≫ k = g`. -/
@[reassoc]
theorem kernelLift_comp (g : Z ⟶ X) (wg : g ≫ f = 0) :
    kernelLift k f w hi hr g wg ≫ k = g :=
  ext (KernelFork.IsLimit.lift' hi g.hom ((comp_eq_zero_iff g f).mp wg).1).2
    (CokernelCofork.IsColimit.desc' hr g.adjoint ((comp_eq_zero_iff g f).mp wg).2).2

/-- In `C` with zero morphisms, for zero-preserving `D : Cᵒᵖ ⥤ C` and natural `δ`, let
`k : K ⟶ X`, `f : X ⟶ Y` satisfy `w : k ≫ f = 0`. If `hi` is a limiting kernel fork
of `f.hom` with leg `k.hom`, and `hr` a colimiting cokernel cofork of `f.adjoint` with
leg `k.adjoint`, then for `g : Z ⟶ X` with `wg : g ≫ f = 0`, every `m : Z ⟶ K`
satisfying `m ≫ k = g` equals `kernelLift k f w hi hr g wg`. -/
theorem eq_kernelLift (g : Z ⟶ X) (wg : g ≫ f = 0) (m : Z ⟶ K)
    (hm : m ≫ k = g) : m = kernelLift k f w hi hr g wg := by
  let : Mono k.hom := mono_of_isLimit_fork hi
  let : Epi k.adjoint := epi_of_isColimit_cofork hr
  have hfac := kernelLift_comp k f w hi hr g wg
  apply ext
  · apply (cancel_mono k.hom).mp
    exact (congrArg Hom.hom hm).trans (congrArg Hom.hom hfac).symm
  · apply (cancel_epi k.adjoint).mp
    exact (congrArg Hom.adjoint hm).trans (congrArg Hom.adjoint hfac).symm

/-- For `C` with zero morphisms, zero-preserving `D` and natural `δ`, let `k : K ⟶ X`
and `f : X ⟶ Y` be adjointable pairs with `w : k ≫ f = 0`.
If `k.hom` is a limiting kernel of `f.hom` and `k.adjoint` a colimiting cokernel
of `f.adjoint`, then `KernelFork.ofι k w` is a limiting kernel fork in the Hermitian category. -/
def kernelForkIsLimit : IsLimit (KernelFork.ofι k w) :=
  KernelFork.IsLimit.ofι k w
    (fun g wg => kernelLift k f w hi hr g wg)
    (fun g wg => kernelLift_comp k f w hi hr g wg)
    (fun g wg m hm => eq_kernelLift k f w hi hr g wg m hm)

section Cokernels

variable {Q : HermitianObject D δ} (p : Y ⟶ Q) (wp : f ≫ p = 0)
  (hp : IsColimit (CokernelCofork.ofπ p.hom ((comp_eq_zero_iff f p).mp wp).1))
  (hj : IsLimit (KernelFork.ofι p.adjoint ((comp_eq_zero_iff f p).mp wp).2))

/-- In a category `C` with zero morphisms, let `D : Cᵒᵖ ⥤ C` preserve them and let
`δ : 𝟭 C ⟶ D.rightOp ⋙ D` be natural. For Hermitian objects `X`, `Y`, `Q`, `Z`,
given `f : X ⟶ Y`, `p : Y ⟶ Q`, `wp : f ≫ p = 0`, a colimiting ambient cokernel
cofork `hp` of `f.hom` with leg `p.hom` and a limiting ambient kernel fork `hj` of
`f.adjoint` with leg `p.adjoint`, each `g : Y ⟶ Z` with `wg : f ≫ g = 0` determines a pair
`Q ⟶ Z`.
Its forward map is `hp.desc (CokernelCofork.ofπ g.hom _)`; its adjoint is
`hj.lift (KernelFork.ofι g.adjoint _)`, and the pair satisfies the Hermitian relation. -/
def cokernelDesc (g : Y ⟶ Z) (wg : f ≫ g = 0) : Q ⟶ Z :=
  (kernelLift p.dagger f.dagger (by
    simpa only [dagger_comp, dagger_zero] using congrArg Hom.dagger wp)
    hj hp g.dagger (by
      simpa only [dagger_comp, dagger_zero] using congrArg Hom.dagger wg)).dagger

/-- In `C` with zero morphisms, for zero-preserving `D : Cᵒᵖ ⥤ C` and natural `δ`, let
`f : X ⟶ Y`, `p : Y ⟶ Q` satisfy `wp : f ≫ p = 0`. If `hp` is a colimiting cokernel
cofork of `f.hom` with leg `p.hom`, and `hj` a limiting kernel fork of `f.adjoint` with
leg `p.adjoint`, then for `g : Y ⟶ Z` with `wg : f ≫ g = 0`,
`(cokernelDesc f p wp hp hj g wg).hom = hp.desc (CokernelCofork.ofπ g.hom _)`. -/
theorem cokernelDesc_hom (g : Y ⟶ Z) (wg : f ≫ g = 0) :
    (cokernelDesc f p wp hp hj g wg).hom =
      hp.desc (CokernelCofork.ofπ g.hom ((comp_eq_zero_iff f g).mp wg).1) := rfl

/-- In `C` with zero morphisms, for zero-preserving `D : Cᵒᵖ ⥤ C` and natural `δ`, let
`f : X ⟶ Y`, `p : Y ⟶ Q` satisfy `wp : f ≫ p = 0`. If `hp` is a colimiting cokernel
cofork of `f.hom` with leg `p.hom`, and `hj` a limiting kernel fork of `f.adjoint` with
leg `p.adjoint`, then for `g : Y ⟶ Z` with `wg : f ≫ g = 0`,
`(cokernelDesc f p wp hp hj g wg).adjoint = hj.lift (KernelFork.ofι g.adjoint _)`. -/
theorem cokernelDesc_adjoint (g : Y ⟶ Z) (wg : f ≫ g = 0) :
    (cokernelDesc f p wp hp hj g wg).adjoint =
      hj.lift (KernelFork.ofι g.adjoint ((comp_eq_zero_iff f g).mp wg).2) := rfl

/-- In `C` with zero morphisms, for zero-preserving `D : Cᵒᵖ ⥤ C` and natural `δ`, let
`f : X ⟶ Y`, `p : Y ⟶ Q` satisfy `wp : f ≫ p = 0`. If `hp` is a colimiting cokernel
cofork of `f.hom` with leg `p.hom`, and `hj` a limiting kernel fork of `f.adjoint` with
leg `p.adjoint`, then every `g : Y ⟶ Z` with `wg : f ≫ g = 0` satisfies
`p ≫ cokernelDesc f p wp hp hj g wg = g`. -/
@[reassoc]
theorem comp_cokernelDesc (g : Y ⟶ Z) (wg : f ≫ g = 0) :
    p ≫ cokernelDesc f p wp hp hj g wg = g :=
  ext (CokernelCofork.IsColimit.desc' hp g.hom ((comp_eq_zero_iff f g).mp wg).1).2
    (KernelFork.IsLimit.lift' hj g.adjoint ((comp_eq_zero_iff f g).mp wg).2).2

/-- In `C` with zero morphisms, for zero-preserving `D : Cᵒᵖ ⥤ C` and natural `δ`, let
`f : X ⟶ Y`, `p : Y ⟶ Q` satisfy `wp : f ≫ p = 0`. If `hp` is a colimiting cokernel
cofork of `f.hom` with leg `p.hom`, and `hj` a limiting kernel fork of `f.adjoint` with
leg `p.adjoint`, then for `g : Y ⟶ Z` with `wg : f ≫ g = 0`, every `m : Q ⟶ Z`
satisfying `p ≫ m = g` equals `cokernelDesc f p wp hp hj g wg`. -/
theorem eq_cokernelDesc (g : Y ⟶ Z) (wg : f ≫ g = 0) (m : Q ⟶ Z)
    (hm : p ≫ m = g) : m = cokernelDesc f p wp hp hj g wg := by
  let : Epi p.hom := epi_of_isColimit_cofork hp
  let : Mono p.adjoint := mono_of_isLimit_fork hj
  have hfac := comp_cokernelDesc f p wp hp hj g wg
  apply ext
  · apply (cancel_epi p.hom).mp
    exact (congrArg Hom.hom hm).trans (congrArg Hom.hom hfac).symm
  · apply (cancel_mono p.adjoint).mp
    exact (congrArg Hom.adjoint hm).trans (congrArg Hom.adjoint hfac).symm

/-- For `C` with zero morphisms, zero-preserving `D` and natural `δ`, let `f : X ⟶ Y`
and `p : Y ⟶ Q` be adjointable pairs with `wp : f ≫ p = 0`.
If `p.hom` is a colimiting cokernel of `f.hom` and `p.adjoint` a limiting kernel
of `f.adjoint`, then `CokernelCofork.ofπ p wp` is a colimiting cofork in the Hermitian category. -/
def cokernelCoforkIsColimit : IsColimit (CokernelCofork.ofπ p wp) :=
  CokernelCofork.IsColimit.ofπ p wp
    (fun g wg => cokernelDesc f p wp hp hj g wg)
    (fun g wg => comp_cokernelDesc f p wp hp hj g wg)
    (fun g wg m hm => eq_cokernelDesc f p wp hp hj g wg m hm)

end Cokernels

end CategoryTheory.HermitianDuality.HermitianObject.Hom
