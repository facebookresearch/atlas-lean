/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Authors: Tsutomu Okano; assistance: Codex
module

public import MathlibExt.CategoryTheory.Abelian.Ext.NonexactMapAt
public import MathlibExt.RepresentationTheory.Homological.CyclicScalarResolution
public import MathlibExt.RepresentationTheory.Homological.GroupCohomology.CyclicYonedaPeriodicity
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughProjectives
public import Mathlib.Data.ZMod.Basic

meta import Mathlib.Tactic.NormNum

/-!
# Nonexact adjunction computations on a positive cyclic product

The cyclic degree-two period acts on a degree-one class over `Z/6`.
Its integral adjoint is nonzero. The local Ext map from the specified
integral cyclic resolution, followed by the counit, recovers that original
positive product. The coefficient map by two acts nontrivially on the
integral adjoint, while the following coefficient map by three kills it.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits

namespace MathlibExtTest.NonexactProjectiveAdjunctionComputations

private abbrev S := ZMod 6
private abbrev K := Rep.FiniteCyclicGroup.PositiveOrder.Group 6
private abbrev C := Rep.{0} ℤ K
private abbrev D := Rep.{0} S K
private abbrev X : C := Rep.trivial ℤ K ℤ
private abbrev Y : D := Rep.trivial S K S
private def g : K := Rep.FiniteCyclicGroup.PositiveOrder.generator 6
private theorem hg : ∀ x : K, x ∈ Subgroup.zpowers g :=
  Rep.FiniteCyclicGroup.PositiveOrder.generator_generates 6

local instance : HasExt.{0} C := CategoryTheory.hasExt_of_enoughProjectives (C := C)
local instance : HasExt.{0} D := CategoryTheory.hasExt_of_enoughProjectives (C := D)

private def f : ℤ →+* S := Int.castRingHom S
private abbrev F := Rep.scalarExtension (G := K) f
private abbrev G := Rep.scalarRestriction (G := K) f
private def adj := Rep.scalarAdjunction (G := K) f
private abbrev FX : D := F.obj X
private def e : FX ≅ Y := Rep.scalarExtensionTrivialIso (G := K) f
private def P := Rep.FiniteCyclicGroup.resolution ℤ g hg
private theorem hprojective (n : ℕ) : Projective (F.obj (P.complex.X n)) :=
  Rep.FiniteCyclicGroup.resolution_scalar_projective_terms f g hg n
private theorem haugmentation : QuasiIso
    ((F.mapHomologicalComplex (.down ℕ)).map P.π ≫
      (HomologicalComplex.singleMapHomologicalComplex F (.down ℕ) 0).hom.app X) :=
  Rep.FiniteCyclicGroup.resolution_scalar_augmentation_quasiIso f g hg

private def E (n : ℕ) : Ext.{0} FX Y n ≃+ Ext.{0} X (G.obj Y) n :=
  adj.extEquivAtProjectiveResolution P hprojective haugmentation Y n

private theorem killed (a : Y) : (Fintype.card K : ℕ) • a = 0 := by
  rw [Rep.FiniteCyclicGroup.PositiveOrder.group_card 6]
  change (6 : ℕ) • (a : S) = 0
  simp [nsmul_eq_mul]
private def classOf (n : ℕ) (a : S) : Ext.{0} Y Y (n + 1) :=
  Rep.FiniteCyclicGroup.torsionCoefficientExtEquiv g hg Y killed n a
private def read (n : ℕ) : Ext.{0} Y Y (n + 1) ≃ₗ[S] S :=
  (Rep.FiniteCyclicGroup.torsionCoefficientExtEquiv g hg Y killed n).symm
private theorem read_class (n : ℕ) (a : S) : read n (classOf n a) = a :=
  LinearEquiv.symm_apply_apply _ _
private theorem class_ne_zero (n : ℕ) (a : S) (ha : a ≠ 0) : classOf n a ≠ 0 := by
  intro h
  apply ha
  have hv := congrArg (read n) h
  simpa only [read_class, map_zero] using hv

private def transport (n : ℕ) (a : Ext.{0} Y Y n) : Ext.{0} FX Y n :=
  (Ext.mk₀ e.hom).comp a (zero_add n)
private theorem transport_injective (n : ℕ) : Function.Injective (transport n) := by
  intro a b h
  have hv := congrArg (fun z : Ext.{0} FX Y n => (Ext.mk₀ e.inv).comp z (zero_add n)) h
  simpa only [transport, Ext.mk₀_comp_mk₀_assoc, e.inv_hom_id, Ext.mk₀_id_comp] using hv
private def readFX (n : ℕ) (a : Ext.{0} FX Y (n + 1)) : S :=
  read n ((Ext.mk₀ e.inv).comp a (zero_add _))
private theorem readFX_transport (n : ℕ) (a : S) : readFX n (transport (n + 1) (classOf n a)) = a := by
  simp only [readFX, transport, Ext.mk₀_comp_mk₀_assoc, e.inv_hom_id, Ext.mk₀_id_comp, read_class]

private def period : Ext.{0} Y Y 2 := Rep.FiniteCyclicGroup.cyclicPeriodClass g hg
private def product : Ext.{0} FX Y 3 := transport 3 (period.comp (classOf 0 1) rfl)
private theorem product_class : product = transport 3 (classOf 2 1) := by
  rw [product, Rep.FiniteCyclicGroup.cyclicPeriodClass_comp_torsionCoefficient]
private theorem product_ne_zero : product ≠ 0 := by
  rw [product_class]
  intro h
  have hc : classOf 2 1 = 0 := by
    apply transport_injective 3
    simpa only [transport, Ext.comp_zero] using h
  exact class_ne_zero 2 1 (by norm_num) hc

private def integralProduct : Ext.{0} X (G.obj Y) 3 := E 3 product
private def tau (a : S) : Y ⟶ Y := a • 𝟙 Y
private theorem coefficient_class (n : ℕ) (a b : S) :
    (classOf n a).comp (Ext.mk₀ (tau b)) (add_zero _) = classOf n (b * a) := by
  rw [tau, Ext.mk₀_smul, Ext.comp_smul, Ext.comp_mk₀_id]
  exact ((Rep.FiniteCyclicGroup.torsionCoefficientExtEquiv g hg Y killed n).map_smul b a).symm
private theorem product_two : product.comp (Ext.mk₀ (tau 2)) (add_zero _) = transport 3 (classOf 2 2) := by
  rw [product_class, transport,
    Ext.comp_assoc (Ext.mk₀ e.hom) (classOf 2 1) (Ext.mk₀ (tau 2)) (zero_add 3) (add_zero 3) (by omega),
    coefficient_class]
  norm_num

private def mappedIntegralProduct : Ext.{0} FX (F.obj (G.obj Y)) 3 :=
  adj.mapExtAtProjectiveResolution P hprojective haugmentation (G.obj Y) 3 integralProduct
private theorem mapped_counit : mappedIntegralProduct.comp (Ext.mk₀ (adj.counit.app Y)) (add_zero _) = product :=
  adj.mapExtAtProjectiveResolution_counit P hprojective haugmentation Y 3 product

example : readFX 2 product = (1 : S) := by rw [product_class, readFX_transport]
example : integralProduct ≠ 0 := by
  intro h
  apply product_ne_zero
  apply (E 3).injective
  simpa only [integralProduct, map_zero] using h
example : readFX 2 (mappedIntegralProduct.comp (Ext.mk₀ (adj.counit.app Y)) (add_zero _)) = (1 : S) := by
  rw [mapped_counit, product_class, readFX_transport]
example : readFX 2 (product.comp (Ext.mk₀ (tau 2)) (add_zero _)) = (2 : S) := by
  rw [product_two, readFX_transport]
example : integralProduct.comp (Ext.mk₀ (G.map (tau 2))) (add_zero _) ≠ 0 := by
  intro h
  have hn : E 3 (transport 3 (classOf 2 2)) = 0 := by
    rw [← product_two, adj.extEquivAtProjectiveResolution_coefficient]
    exact h
  have ht : transport 3 (classOf 2 2) = 0 := by
    apply (E 3).injective
    simpa only [map_zero] using hn
  have hc : classOf 2 2 = 0 := by
    apply transport_injective 3
    simpa only [transport, Ext.comp_zero] using ht
  exact class_ne_zero 2 2 (by norm_num) hc
example : (integralProduct.comp (Ext.mk₀ (G.map (tau 2))) (add_zero _)).comp
    (Ext.mk₀ (G.map (tau 3))) (add_zero _) = 0 := by
  rw [integralProduct, ← adj.extEquivAtProjectiveResolution_coefficient,
    ← adj.extEquivAtProjectiveResolution_coefficient, product_two]
  change E 3 ((transport 3 (classOf 2 2)).comp (Ext.mk₀ (tau 3)) (add_zero _)) = 0
  rw [transport,
    Ext.comp_assoc (Ext.mk₀ e.hom) (classOf 2 2) (Ext.mk₀ (tau 3)) (zero_add 3) (add_zero 3) (by omega),
    coefficient_class]
  norm_num [transport, classOf]

end MathlibExtTest.NonexactProjectiveAdjunctionComputations
