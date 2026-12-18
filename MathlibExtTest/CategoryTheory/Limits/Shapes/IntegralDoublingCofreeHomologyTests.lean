/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExtTest.CategoryTheory.Limits.Shapes.IntegralDoublingLimOneTests
public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialCofreeCochainLimit
public import Mathlib.CategoryTheory.Limits.Shapes.ZeroMorphisms
public import Mathlib.CategoryTheory.Limits.Shapes.Kernels

/-!
# Nonzero order-three homology in an actual cofree-complex limit

The integral doubling sequence gives its canonical cofree two-term tower
of complexes in nonnegative degrees. Every stage has zero degree-one
homology. The original Roos projection identifies the limit's degree-one
homology with the native lim-one cokernel of the doubling sequence.

The alternating product tuple therefore gives a nonzero class of exact
order three in the ORIGINAL limit homology. The native `limit.post` map
to the limit of the stage homologies kills this class. Its actual kernel
contains the lifted class, so this homology comparison is not monic.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits Opposite

namespace MathlibExtTest.IntegralDoublingCofreeHomology

abbrev IntegralModules := ModuleCat.{0} ℤ

/-- The actual cofree-complex tower of the integral doubling sequence. -/
abbrev cofreeTower : ℕᵒᵖ ⥤ CochainComplex IntegralModules ℕ :=
  SequentialCofree.tower IntegralModules IntegralDoublingLimOne.tower

/-- Its native chosen limit, with no homology-preservation assumption. -/
abbrev cofreeLimit : CochainComplex IntegralModules ℕ := limit cofreeTower

abbrev firstHomologyFunctor : CochainComplex IntegralModules ℕ ⥤ IntegralModules :=
  HomologicalComplex.homologyFunctor IntegralModules (ComplexShape.up ℕ) 1

abbrev firstHomology : IntegralModules := firstHomologyFunctor.obj cofreeLimit

/-- The original Roos complex and its actual limit-to-Roos homology chart. -/
abbrev roosComplex : CochainComplex IntegralModules ℕ :=
  SequentialCofree.roosComplex IntegralModules IntegralDoublingLimOne.tower

abbrev limitRoosHomologyIso : firstHomology ≅ roosComplex.homology 1 :=
  firstHomologyFunctor.mapIso
    (SequentialCofree.limitIsoRoos IntegralModules IntegralDoublingLimOne.tower)

/-- The selected original Roos homology-to-lim-one comparison. -/
abbrev firstHomologyChart : firstHomology ≅ sequentialLimOne IntegralDoublingLimOne.tower :=
  SequentialCofree.limitHomologyOneIso IntegralModules IntegralDoublingLimOne.tower

/-- Original product classes enter homology before the limit-to-Roos chart is inverted. -/
def productToFirstHomology : IntegralDoublingLimOne.product ⟶ firstHomology :=
  (roosComplex.iCyclesIso 1 2
    ((ComplexShape.up ℕ).next_eq' (ComplexShape.up_mk 1 2 rfl))
    (SequentialCofree.roosComplex_d_succ IntegralModules IntegralDoublingLimOne.tower 0)).inv ≫
      roosComplex.homologyπ 1 ≫ limitRoosHomologyIso.inv

/-- This is the ORIGINAL native quotient projection of the alternating-tuple construction. -/
@[reassoc]
theorem productToFirstHomology_readout :
    productToFirstHomology ≫ firstHomologyChart.hom =
      sequentialLimOneπ IntegralDoublingLimOne.tower := by
  simpa only [productToFirstHomology, firstHomologyChart,
    SequentialCofree.limitHomologyOneIso, Iso.trans_hom, Category.assoc,
    Iso.inv_hom_id_assoc] using
      SequentialCofree.roosHomologyOneIso_original_π
        IntegralModules IntegralDoublingLimOne.tower

/-- The requested degree-one class, transported by the actual inverse chart. -/
def originalHomologyClass : firstHomology :=
  firstHomologyChart.inv.hom IntegralDoublingLimOne.alternatingClass

/-- Reading the lifted class recovers the original nonzero lim-one class. -/
theorem originalHomologyClass_readout :
    firstHomologyChart.hom.hom originalHomologyClass =
      IntegralDoublingLimOne.alternatingClass := by
  have h := congrArg
    (fun f : sequentialLimOne IntegralDoublingLimOne.tower ⟶
        sequentialLimOne IntegralDoublingLimOne.tower =>
      f.hom IntegralDoublingLimOne.alternatingClass) firstHomologyChart.inv_hom_id
  simpa only [originalHomologyClass, ModuleCat.hom_comp, LinearMap.comp_apply,
    ModuleCat.hom_id, LinearMap.id_apply] using h

/-- The same class is obtained directly from the original alternating product tuple. -/
def originalClassMap : IntegralDoublingLimOne.Z ⟶ firstHomology :=
  IntegralDoublingLimOne.rMap ≫ productToFirstHomology

@[reassoc]
theorem originalClassMap_readout :
    originalClassMap ≫ firstHomologyChart.hom =
      IntegralDoublingLimOne.rMap ≫ sequentialLimOneπ IntegralDoublingLimOne.tower := by
  rw [originalClassMap, Category.assoc, productToFirstHomology_readout]

/-- Evaluation at one agrees with the inverse-chart definition, with the original tuple retained. -/
theorem originalClassMap_one : originalClassMap.hom (1 : ℤ) = originalHomologyClass := by
  have h := congrArg
    (fun f : IntegralDoublingLimOne.Z ⟶ sequentialLimOne IntegralDoublingLimOne.tower =>
      f ≫ firstHomologyChart.inv) originalClassMap_readout
  have hc : originalClassMap = IntegralDoublingLimOne.rMap ≫
      sequentialLimOneπ IntegralDoublingLimOne.tower ≫ firstHomologyChart.inv := by
    simpa only [Category.assoc, Iso.hom_inv_id, Category.comp_id] using h
  have hv := congrArg
    (fun f : IntegralDoublingLimOne.Z ⟶ firstHomology => f.hom (1 : ℤ)) hc
  change originalClassMap.hom (1 : ℤ) = originalHomologyClass at hv
  exact hv

/-- Nonzeroness is earned from the original integer recurrence, through the actual chart. -/
theorem originalHomologyClass_ne_zero : originalHomologyClass ≠ 0 := by
  intro hz
  apply IntegralDoublingLimOne.alternatingClass_ne_zero
  calc
    IntegralDoublingLimOne.alternatingClass =
        firstHomologyChart.hom.hom originalHomologyClass :=
      originalHomologyClass_readout.symm
    _ = 0 := by rw [hz, map_zero]

/-- The periodic original boundary still annihilates the actual limit homology class. -/
theorem originalHomologyClass_three : (3 : ℕ) • originalHomologyClass = 0 := by
  calc
    (3 : ℕ) • originalHomologyClass = firstHomologyChart.inv.hom
        ((3 : ℕ) • IntegralDoublingLimOne.alternatingClass) :=
      (firstHomologyChart.inv.hom.map_nsmul IntegralDoublingLimOne.alternatingClass 3).symm
    _ = 0 := by rw [IntegralDoublingLimOne.alternatingClass_three, map_zero]

/-- The ORIGINAL degree-one class in the chosen complex limit has exact additive order three. -/
theorem originalHomologyClass_order : addOrderOf originalHomologyClass = 3 := by
  have hd : addOrderOf originalHomologyClass ∣ 3 :=
    addOrderOf_dvd_of_nsmul_eq_zero originalHomologyClass_three
  rcases (show Nat.Prime 3 by decide).eq_one_or_self_of_dvd
      (addOrderOf originalHomologyClass) hd with h | h
  · exact False.elim (originalHomologyClass_ne_zero (AddMonoid.addOrderOf_eq_one_iff.mp h))
  · exact h

theorem originalClassMap_ne_zero : originalClassMap ≠ 0 := by
  intro hz
  have hv := congrArg
    (fun f : IntegralDoublingLimOne.Z ⟶ firstHomology => f.hom (1 : ℤ)) hz
  apply originalHomologyClass_ne_zero
  simpa only [originalClassMap_one, ModuleCat.hom_zero, LinearMap.zero_apply] using hv

/-- Every stage of this very tower has zero degree-one homology. -/
theorem isZero_stage_firstHomology (n : ℕ) :
    IsZero (firstHomologyFunctor.obj (cofreeTower.obj (op n))) :=
  SequentialCofree.isZero_stageHomology_one IntegralModules IntegralDoublingLimOne.tower n

/-- The whole stage-homology diagram is zero, with its original bonding maps. -/
theorem isZero_stageHomologyDiagram : IsZero (cofreeTower ⋙ firstHomologyFunctor) :=
  Functor.isZero _ (fun n => isZero_stage_firstHomology n.unop)

/-- Its native inverse limit is a zero object; no preservation by homology is used. -/
theorem isZero_stageHomologyLimit : IsZero (limit (cofreeTower ⋙ firstHomologyFunctor)) :=
  (limit.isLimit (cofreeTower ⋙ firstHomologyFunctor)).isZero_pt isZero_stageHomologyDiagram

/-- The actual canonical H¹(limit) to limit(H¹(stage)) morphism. -/
def comparison : firstHomology ⟶ limit (cofreeTower ⋙ firstHomologyFunctor) :=
  limit.post cofreeTower firstHomologyFunctor

/-- Its projections are the homology maps of the ORIGINAL cofree limit cone. -/
@[reassoc]
theorem comparison_π (n : ℕ) :
    comparison ≫ limit.π (cofreeTower ⋙ firstHomologyFunctor) (op n) =
      firstHomologyFunctor.map (limit.π cofreeTower (op n)) :=
  limit.post_π cofreeTower firstHomologyFunctor (op n)

/-- The native comparison vanishes because its actual stage-homology limit is zero. -/
theorem comparison_zero : comparison = 0 := isZero_stageHomologyLimit.eq_of_tgt _ _

/-- The original nonzero order-three class is killed by the canonical comparison. -/
theorem comparison_originalHomologyClass : comparison.hom originalHomologyClass = 0 := by
  simp only [comparison_zero, ModuleCat.hom_zero, LinearMap.zero_apply]

/-- The original class morphism factors through the actual native kernel. -/
def originalKernelClassMap : IntegralDoublingLimOne.Z ⟶ kernel comparison :=
  kernel.lift comparison originalClassMap (by rw [comparison_zero, comp_zero])

@[reassoc]
theorem originalKernelClassMap_ι :
    originalKernelClassMap ≫ kernel.ι comparison = originalClassMap :=
  kernel.lift_ι comparison originalClassMap (by rw [comparison_zero, comp_zero])

/-- An actual element of the kernel, before any abstract nonzero-kernel conclusion. -/
def originalKernelClass : kernel comparison := originalKernelClassMap.hom (1 : ℤ)

theorem originalKernelClass_ι :
    (kernel.ι comparison).hom originalKernelClass = originalHomologyClass := by
  have h := congrArg
    (fun f : IntegralDoublingLimOne.Z ⟶ firstHomology => f.hom (1 : ℤ))
      originalKernelClassMap_ι
  simpa only [ModuleCat.hom_comp, LinearMap.comp_apply, originalKernelClass,
    originalClassMap_one] using h

/-- Inclusion into original H¹ detects the nonzero kernel element. -/
theorem originalKernelClass_ne_zero : originalKernelClass ≠ 0 := by
  intro hz
  apply originalHomologyClass_ne_zero
  rw [← originalKernelClass_ι, hz, map_zero]

theorem originalKernelClassMap_ne_zero : originalKernelClassMap ≠ 0 := by
  intro hz
  apply originalClassMap_ne_zero
  calc
    originalClassMap = originalKernelClassMap ≫ kernel.ι comparison :=
      originalKernelClassMap_ι.symm
    _ = 0 := by rw [hz, zero_comp]

/-- The native comparison has a genuinely nonzero categorical kernel. -/
theorem comparison_kernel_not_isZero : ¬ IsZero (kernel comparison) := by
  intro hz
  exact originalKernelClassMap_ne_zero (hz.eq_of_tgt _ _)

/-- Homology fails to commute with this sequential limit: the canonical map is not monic. -/
theorem comparison_not_mono : ¬ Mono comparison := by
  intro hm
  letI : Mono comparison := hm
  apply originalClassMap_ne_zero
  apply (cancel_mono comparison).mp
  simp only [comparison_zero, comp_zero]

end MathlibExtTest.IntegralDoublingCofreeHomology
