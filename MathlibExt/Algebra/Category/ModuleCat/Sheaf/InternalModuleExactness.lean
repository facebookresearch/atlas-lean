/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Category.ModuleCat.Sheaf.InternalCokernelLocalZero
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.Algebra.Homology.ShortComplex.Abelian
public import Mathlib.Algebra.Homology.ShortComplex.Exact

/-!
# Local lifting and exactness of internal sheaf modules

Exactness of a short complex of modules internal to sheaves of types means that every
section killed by the second map admits preimages under the first map on a covering sieve.
The section maps are obtained by the fixed-ring module-sheaf equivalence. The criterion
uses the vanishing of the native kernel-to-cokernel composite, not exactness on sections.
-/

public noncomputable section

open CategoryTheory Limits Opposite
open scoped CategoryTheory.InternalSheafAlgebra

namespace CategoryTheory.ModuleObj

universe u v w

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) (R : Sheaf J CommRingCat.{w})

attribute [local instance] CommRingObj.ofSheaf ModuleCat.hasKernels_moduleCat

local notation "E" => moduleSheafEquivalence
local notation "S" => underlyingRingSheaf

private theorem kernelSections_surj {M N : SheafOfModules.{w} (S J R)} (g : M ⟶ N)
    (U : Cᵒᵖ) (s : M.val.obj U) (hs : g.val.app U s = 0) :
    ∃ t : (kernel g).val.obj U, (kernel.ι g).val.app U t = s := by
  let ev := SheafOfModules.evaluation (S J R) U
  let : ev.PreservesZeroMorphisms := ⟨fun _ _ ↦ rfl⟩
  let q := ModuleCat.kernelIsoKer (ev.map g)
  let i := PreservesKernel.iso ev g ≪≫ q
  let t : (ev.map g).hom.ker := ⟨s, LinearMap.mem_ker.mpr hs⟩
  have h : i.inv ≫ ev.map (kernel.ι g) = ModuleCat.ofHom (ev.map g).hom.ker.subtype := by
    simp only [i, Iso.trans_inv, Category.assoc, PreservesKernel.iso_inv_ι,
      q, ModuleCat.kernelIsoKer_inv_kernel_ι]
  exact ⟨i.inv t, congrArg (fun k : _ ⟶ ev.obj M ↦ k t) h⟩

variable [HasSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]

private theorem ordinaryExact_iff_local_lifts (K : ShortComplex (SheafOfModules.{w} (S J R))) :
    K.Exact ↔ ∀ (U : C) (s : K.X₂.val.obj (op U)), K.g.val.app (op U) s = 0 →
      ∃ T : Sieve U, T ∈ J U ∧ ∀ ⦃V : C⦄ (i : V ⟶ U), T i →
        ∃ t : K.X₁.val.obj (op V), K.f.val.app (op V) t = K.X₂.val.map i.op s := by
  let F := (E J R).inverse
  let p := internalSheafifiedCokernelπ J R K.f
  let e := internalSheafifiedCokernelIso J R K.f
  let k := kernel.ι K.g
  have hcomp : F.map k ≫ p = F.map (k ≫ cokernel.π K.f) ≫ e.hom := by
    rw [Functor.map_comp, Category.assoc]
    exact congrArg (fun q ↦ F.map k ≫ q) (internalSheafifiedCokernelIso_π J R K.f).symm
  have hz : F.map k ≫ p = 0 ↔ k ≫ cokernel.π K.f = 0 := by
    constructor
    · intro h
      apply F.map_injective
      rw [F.map_zero, ← cancel_mono e.hom, zero_comp, ← hcomp]
      exact h
    · intro h
      rw [hcomp, h, F.map_zero, zero_comp]
  rw [K.exact_iff_kernel_ι_comp_cokernel_π_zero, ← hz]
  constructor
  · intro h U s hs
    obtain ⟨t, ht⟩ := kernelSections_surj J R K.g (op U) s hs
    have he := congrArg (fun a : F.obj (kernel K.g) ⟶ internalSheafifiedCokernel J R K.f ↦
      a.hom.hom.app (op U) t) h
    let read : K.X₂.val.obj (op U) → _ := p.hom.hom.app (op U)
    apply (internalSheafifiedCokernelπ_eq_zero_iff_exists_cover J R K.f U s).1
    exact (congrArg read ht).symm.trans he
  · intro h
    apply ModuleObjCat.hom_ext
    apply ObjectProperty.hom_ext
    ext U t
    let s : K.X₂.val.obj U := k.val.app U t
    have hgs : K.g.val.app U s = 0 := by
      exact congrArg (fun a : kernel K.g ⟶ K.X₃ ↦ a.val.app U t) (kernel.condition K.g)
    exact (internalSheafifiedCokernelπ_eq_zero_iff_exists_cover J R K.f U.unop s).2
      (h U.unop s hgs)

/-- An internal complex is exact precisely when each section killed by its second map has
preimages under the first map after restriction along some covering sieve. Here `T` is the
complex of sheaves of modules obtained by the actual fixed-ring equivalence. -/
theorem internalShortComplex_exact_iff_local_lifts
    (K : ShortComplex (ModuleObjCat (CommRingObj.sheafCarrier J R))) :
    let T := K.map (E J R).functor
    K.Exact ↔ ∀ (U : C) (s : T.X₂.val.obj (op U)), T.g.val.app (op U) s = 0 →
      ∃ D : Sieve U, D ∈ J U ∧ ∀ ⦃V : C⦄ (i : V ⟶ U), D i →
        ∃ t : T.X₁.val.obj (op V), T.f.val.app (op V) t = T.X₂.val.map i.op s := by
  let F := (E J R).functor
  let : HasFiniteProducts (ModuleObjCat (CommRingObj.sheafCarrier J R)) :=
    ⟨fun _ ↦ Adjunction.hasLimitsOfShape_of_equivalence F⟩
  let : Abelian (ModuleObjCat (CommRingObj.sheafCarrier J R)) := abelianOfEquivalence F
  exact (K.exact_map_iff_of_faithful F).symm.trans (ordinaryExact_iff_local_lifts J R (K.map F))

end CategoryTheory.ModuleObj
