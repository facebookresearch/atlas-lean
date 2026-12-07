/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Authors: Tsutomu Okano (with Codex assistance). -/

module

public import MathlibExt.Algebra.Homology.NativeKernelFiberQuasiIso
public import MathlibExt.Algebra.Homology.SequentialHolimDerivedMilnor
public import MathlibExt.Algebra.Homology.SequentialMilnorSplit
public import MathlibExtTest.Algebra.Homology.SequentialDerivedConnectingFinsupp
public import Mathlib.Algebra.Homology.SingleHomology

/-!
# Nonzero constant-tower kernel fibers and the actual native diagonal

The coefficient world is ModuleCat over 𝔽₂. The constant degree-zero tower
of a module has split transitions, so the original limit/product/difference
row is short exact. The native kernel-to-fiber theorem earns its actual
H⁰ isomorphism. The compatible constant x gives a class whose literal reading
through that comparison, the original limit projection and native single
homology chart is x.

The actual constant diagonal tower map acts through the native holim map and
the new native Milnor row map. Its H⁰ reading is (1,1), and its image is
nonzero. These importing values distinguish the actual kernel map and
diagonal factor from zero. No later strict-derived model API is imported.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite

namespace HolimKernelFiberDiagonal

abbrev k := SequentialDerivedConnectingFinsupp.k

local instance : EnoughInjectives (ℕᵒᵖ ⥤ ModuleCat.{0} k) :=
  CategoryTheory.InverseTower.enoughInjectives_inverseTower

abbrev singleModule (M : ModuleCat.{0} k) := (single (ModuleCat.{0} k) (ComplexShape.up ℤ) 0).obj M
abbrev tower (M : ModuleCat.{0} k) := (Functor.const ℕᵒᵖ).obj (singleModule M)

def constantCone (M : ModuleCat.{0} k) : Cone (tower M) := Cone.mk (singleModule M) (𝟙 (tower M))
def base (M : ModuleCat.{0} k) : singleModule M ⟶ limit (tower M) := limit.lift _ (constantCone M)

@[reassoc]
theorem base_projection (M : ModuleCat.{0} k) (n : ℕᵒᵖ) : base M ≫ limit.π (tower M) n = 𝟙 _ :=
  limit.lift_π _ _ _

theorem difference_epi (M : ModuleCat.{0} k) : Epi (sequentialDifference (tower M)) :=
  epi_sequentialDifference_of_sections (tower M) (fun _ => 𝟙 _) (fun _ => by simp [tower])

/-- The exact original kernel map into the original native product fiber. -/
def kernelMap (M : ModuleCat.{0} k) : limit (tower M) ⟶ CochainComplex.sequentialHomotopyLimit (tower M) :=
  CochainComplex.NativeKernelFiber.inclusion (sequentialDifference (tower M))
    (sequentialLimitToProduct (tower M)) (sequentialLimitToProduct_comp_difference (tower M))

instance kernelMap_quasiIso (M : ModuleCat.{0} k) : QuasiIso (kernelMap M) :=
  CochainComplex.NativeKernelFiber.inclusion_quasiIso (sequentialLimitShortComplex (tower M))
    (sequentialLimitShortComplex_shortExact_of_epi (tower M) (difference_epi M))

def sourceClass (M : ModuleCat.{0} k) (x : M) : (singleModule M).homology 0 :=
  (singleObjHomologySelfIso (ComplexShape.up ℤ) 0 M).inv.hom x
def limitClass (M : ModuleCat.{0} k) (x : M) : (limit (tower M)).homology 0 :=
  (homologyMap (base M) 0).hom (sourceClass M x)
def kernelClass (M : ModuleCat.{0} k) (x : M) : (CochainComplex.sequentialHomotopyLimit (tower M)).homology 0 :=
  (homologyMap (kernelMap M) 0).hom (limitClass M x)

/-- The reading uses the earned native kernel comparison and original projection. -/
def reading (M : ModuleCat.{0} k) : (CochainComplex.sequentialHomotopyLimit (tower M)).homology 0 ⟶ M :=
  inv (homologyMap (kernelMap M) 0) ≫ homologyMap (limit.π (tower M) (op 0)) 0 ≫
    (singleObjHomologySelfIso (ComplexShape.up ℤ) 0 M).hom

theorem kernelClass_read (M : ModuleCat.{0} k) (x : M) : (reading M).hom (kernelClass M x) = x := by
  change (homologyMap (base M) 0 ≫ homologyMap (kernelMap M) 0 ≫ reading M).hom (sourceClass M x) = x
  simp only [reading, Category.assoc, IsIso.hom_inv_id_assoc]
  rw [← Category.assoc, ← homologyMap_comp, base_projection, homologyMap_id, Category.id_comp]
  exact ModuleCat.hom_inv_apply _ _

theorem kernelClass_ne_zero (M : ModuleCat.{0} k) (x : M) (hx : x ≠ 0) : kernelClass M x ≠ 0 := by
  intro h
  exact hx (by rw [← kernelClass_read M x, h, map_zero])

def towerMap {M N : ModuleCat.{0} k} (f : M ⟶ N) : tower M ⟶ tower N :=
  (Functor.const ℕᵒᵖ).map ((single (ModuleCat.{0} k) (ComplexShape.up ℤ) 0).map f)

@[reassoc]
theorem base_naturality {M N : ModuleCat.{0} k} (f : M ⟶ N) :
    base M ≫ limMap (towerMap f) = (single (ModuleCat.{0} k) (ComplexShape.up ℤ) 0).map f ≫ base N := by
  apply limit.hom_ext
  intro n
  simp only [Category.assoc, limMap_π, base_projection_assoc, base_projection,
    Category.id_comp, Category.comp_id] <;> rfl

theorem sourceClass_map {M N : ModuleCat.{0} k} (f : M ⟶ N) (x : M) :
    (homologyMap ((single (ModuleCat.{0} k) (ComplexShape.up ℤ) 0).map f) 0).hom (sourceClass M x) =
      sourceClass N (f.hom x) := by
  change ((singleObjHomologySelfIso (ComplexShape.up ℤ) 0 M).inv ≫
    homologyMap ((single (ModuleCat.{0} k) (ComplexShape.up ℤ) 0).map f) 0).hom x = _
  rw [singleObjHomologySelfIso_inv_naturality] <;> rfl

theorem limitClass_map {M N : ModuleCat.{0} k} (f : M ⟶ N) (x : M) :
    (homologyMap (limMap (towerMap f)) 0).hom (limitClass M x) = limitClass N (f.hom x) := by
  change (homologyMap (base M) 0 ≫ homologyMap (limMap (towerMap f)) 0).hom (sourceClass M x) = _
  rw [← homologyMap_comp, base_naturality, homologyMap_comp, ModuleCat.comp_apply, sourceClass_map] <;> rfl

/-- This concrete coefficient square uses the actual native first/second components. -/
@[reassoc]
theorem kernelMap_naturality {M N : ModuleCat.{0} k} (f : M ⟶ N) :
    kernelMap M ≫ CochainComplex.sequentialHomotopyLimitMap (towerMap f) =
      limMap (towerMap f) ≫ kernelMap N := by
  apply HomologicalComplex.hom_ext
  intro i
  apply CochainComplex.NativeKernelFiber.ext_to (sequentialDifference (tower N)) i
  · change ((kernelMap M).f i ≫ (CochainComplex.sequentialHomotopyLimitMap (towerMap f)).f i) ≫
        CochainComplex.sequentialHomotopyLimitFirst (tower N) i =
      ((limMap (towerMap f)).f i ≫ (kernelMap N).f i) ≫
        CochainComplex.sequentialHomotopyLimitFirst (tower N) i
    have hp := congrArg (fun g => g.f i) (sequentialLimitToProduct_naturality (towerMap f))
    simp only [HomologicalComplex.comp_f] at hp
    simpa only [kernelMap, HomologicalComplex.comp_f, Category.assoc,
      CochainComplex.NativeSequentialHolimCoordinates.map_first,
      CochainComplex.NativeKernelFiber.inclusion_first_assoc,
      CochainComplex.NativeKernelFiber.inclusion_first] using hp
  · change ((kernelMap M).f i ≫ (CochainComplex.sequentialHomotopyLimitMap (towerMap f)).f i) ≫
        CochainComplex.sequentialHomotopyLimitSecond (tower N) i =
      ((limMap (towerMap f)).f i ≫ (kernelMap N).f i) ≫
        CochainComplex.sequentialHomotopyLimitSecond (tower N) i
    simp only [kernelMap, HomologicalComplex.comp_f, Category.assoc,
      CochainComplex.NativeSequentialHolimCoordinates.map_second,
      CochainComplex.NativeKernelFiber.inclusion_second_assoc,
      CochainComplex.NativeKernelFiber.inclusion_second,
      CategoryTheory.Limits.zero_comp, CategoryTheory.Limits.comp_zero]

theorem kernelClass_map {M N : ModuleCat.{0} k} (f : M ⟶ N) (x : M) :
    (homologyMap (CochainComplex.sequentialHomotopyLimitMap (towerMap f)) 0).hom (kernelClass M x) =
      kernelClass N (f.hom x) := by
  change (homologyMap (kernelMap M) 0 ≫
    homologyMap (CochainComplex.sequentialHomotopyLimitMap (towerMap f)) 0).hom (limitClass M x) = _
  rw [← homologyMap_comp, kernelMap_naturality, homologyMap_comp,
    ModuleCat.comp_apply, limitClass_map] <;> rfl

abbrev scalar := ModuleCat.of k k
abbrev pair := ModuleCat.of k (k × k)
def diagonal : scalar ⟶ pair := ModuleCat.ofHom ((LinearMap.id : k →ₗ[k] k).prod LinearMap.id)
abbrev unitClass := kernelClass scalar (1 : k)
def rowMap := CochainComplex.SequentialHolimDerivedMilnor.map (towerMap diagonal) (-1) 0 (by decide)

/-- The actual new native Milnor row's middle map has the exact diagonal value. -/
theorem rowMap_diagonal_read :
    (reading pair).hom ((rowMap.τ₂).hom unitClass) = ((1 : k), (1 : k)) := by
  change (reading pair).hom ((homologyMap (CochainComplex.sequentialHomotopyLimitMap
    (towerMap diagonal)) 0).hom (kernelClass scalar (1 : k))) = _
  rw [kernelClass_map, kernelClass_read]
  rfl

theorem rowMap_diagonal_ne_zero : (rowMap.τ₂).hom unitClass ≠ 0 := by
  intro h
  have hh := rowMap_diagonal_read
  rw [h, map_zero] at hh
  have h₁ := congrArg Prod.fst hh
  exact (one_ne_zero : (1 : k) ≠ 0) h₁.symm

end HolimKernelFiberDiagonal
