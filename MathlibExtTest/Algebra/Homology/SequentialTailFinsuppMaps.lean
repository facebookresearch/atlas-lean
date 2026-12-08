/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Authors: Tsutomu Okano (with Codex assistance). -/

module

public import MathlibExtTest.Algebra.Homology.SequentialTailFinsuppClasses
public import MathlibExt.Algebra.Homology.SequentialTailNativeOne

/-!
# Literal nonconstant class readouts of the actual native tail map

The original prepend-zero tower is canonically the same tower after
deleting its first stage, through identity coefficient components. The
native tail difference-cokernel map and this actual tower isomorphism give
the original tail endomorphism on its standard difference cokernel.

Native product projections identify its quotient value with the original
one-step tuple selection. It sends the nonconstant offset-zero diagonal
class to the offset-one class, which is nonzero and distinct. The original
native H1/cokernel chart gives the same readout of the actual shifted-cone
holim map, and the canonical first-derived-limit chart retains it as R1lim.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite CochainComplex

namespace SequentialTailFinsuppMaps

open SequentialTailFinsuppClasses

local instance : HasDerivedCategory (ModuleCat k) := HasDerivedCategory.standard
local instance : HasDerivedCategory (ℕᵒᵖ ⥤ ModuleCat k) := HasDerivedCategory.standard

abbrev tail := SequentialTailDifference.tail 1 A

theorem tail_transition (n : ℕ) :
    tail.map (homOfLE (Nat.le_succ n)).op = ModuleCat.ofHom T := by
  simpa only [tail, SequentialTailDifference.tail, SequentialCofinalIndex.functor,
    SequentialCofinalIndex.tail, Functor.comp_map, Functor.op_map, Monotone.functor] using
      LinearEndomorphismTower.tower_transition T (n + 1)

def tailTowerMap : tail ⟶ A := NatTrans.ofOpSequence (fun _ => 𝟙 _)
  (fun n => by rw [tail_transition, LinearEndomorphismTower.tower_transition]; simp)

@[simp]
theorem tailTowerMap_app (n : ℕᵒᵖ) : tailTowerMap.app n = 𝟙 (ModuleCat.of k V) := rfl

instance tailTowerMap_isIso : IsIso tailTowerMap := by
  haveI (n : ℕᵒᵖ) : IsIso (tailTowerMap.app n) := by rw [tailTowerMap_app]; infer_instance
  infer_instance

def tailTowerIso : tail ≅ A := asIso tailTowerMap

def nativeCokernelTailMap : sequentialLimOne A ⟶ sequentialLimOne A :=
  SequentialTailDifference.limOneMap 1 A ≫ sequentialLimOneMap tailTowerIso.hom

def standardCokernelTailMap : cokernel D ⟶ cokernel D :=
  (LinearEndomorphismTower.differenceCokernelIsoLimOne T).hom ≫ nativeCokernelTailMap ≫
    (LinearEndomorphismTower.differenceCokernelIsoLimOne T).inv

def timeSelection : ModuleCat.of k (ℕ → V) ⟶ ModuleCat.of k (ℕ → V) :=
  ModuleCat.ofHom (LinearMap.pi (fun n => LinearMap.proj (n + 1)))

/-- Every original chosen product coordinate reads the actual tuple tail. -/
@[reassoc]
theorem product_readout : timeSelection ≫ (LinearEndomorphismTower.productIso T).hom =
    (LinearEndomorphismTower.productIso T).hom ≫ SequentialTailDifference.selection 1 A ≫
      sequentialProductMap tailTowerIso.hom := by
  apply Pi.hom_ext
  intro n
  rw [Category.assoc, LinearEndomorphismTower.productIso_projection,
    Category.assoc, sequentialProductMap_π]
  simp only [tailTowerIso, asIso_hom, tailTowerMap_app, Category.comp_id]
  rw [SequentialTailDifference.selection_π_assoc,
    LinearEndomorphismTower.productIso_projection]
  ext x
  rfl

@[reassoc]
theorem standardCokernelTailMap_projection : cokernel.π D ≫ standardCokernelTailMap =
    timeSelection ≫ cokernel.π D := by
  simp only [standardCokernelTailMap, nativeCokernelTailMap, Category.assoc]
  rw [LinearEndomorphismTower.differenceCokernelIsoLimOne_projection_assoc,
    SequentialTailDifference.limOneMap_projection_assoc, sequentialLimOneπ_comp_map_assoc,
    ← product_readout_assoc, ← LinearEndomorphismTower.differenceCokernelIsoLimOne_projection_assoc]
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]

theorem timeSelection_diagonal (r : ℕ) : timeSelection.hom (diagonal r) = diagonal (r + 1) := by
  funext n
  change Finsupp.single ((n + 1) + r) (1 : k) = Finsupp.single (n + (r + 1)) (1 : k)
  congr 1
  omega

/-- This fixes the value of the actual native tail quotient map. -/
theorem standardCokernelTailMap_value (r : ℕ) :
    standardCokernelTailMap.hom (cokernelClass (diagonal r)) = cokernelClass (diagonal (r + 1)) := by
  change (cokernel.π D ≫ standardCokernelTailMap).hom (diagonal r) = _
  rw [standardCokernelTailMap_projection]
  change (cokernel.π D).hom (timeSelection.hom (diagonal r)) = _
  rw [timeSelection_diagonal]
  rfl

theorem native_tail_class_nonzero : standardCokernelTailMap.hom (cokernelClass (diagonal 0)) ≠ 0 := by
  rw [standardCokernelTailMap_value]
  exact diagonalClass_ne_zero 1

theorem native_tail_class_changed :
    standardCokernelTailMap.hom (cokernelClass (diagonal 0)) ≠ cokernelClass (diagonal 0) := by
  rw [standardCokernelTailMap_value]
  exact Ne.symm diagonalClasses_distinct

def nativeHolimTailMap : NativeSequentialHolimOne.object A ⟶ NativeSequentialHolimOne.object A :=
  SequentialTailNativeOne.map 1 A ≫ NativeSequentialHolimOne.map tailTowerIso.hom

def standardHolimIso : cokernel D ≅ (NativeSequentialHolimOne.object A).homology 1 :=
  LinearEndomorphismTower.differenceCokernelIsoLimOne T ≪≫ (degreeZeroTowerHolimHomologyOneIso A).symm

@[reassoc]
theorem nativeHolimTailMap_readout : homologyMap nativeHolimTailMap 1 ≫ standardHolimIso.inv =
    standardHolimIso.inv ≫ standardCokernelTailMap := by
  dsimp only [nativeHolimTailMap, standardHolimIso, Iso.trans_inv, Iso.symm_inv,
    standardCokernelTailMap, nativeCokernelTailMap]
  rw [homologyMap_comp]
  simp only [Category.assoc]
  rw [NativeSequentialHolimOne.concreteIso_naturality_assoc,
    SequentialTailNativeOne.concreteIso_value_assoc]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]

def holimClass (r : ℕ) := standardHolimIso.hom.hom (cokernelClass (diagonal r))

theorem nativeHolimTailMap_class : (homologyMap nativeHolimTailMap 1).hom (holimClass 0) = holimClass 1 := by
  apply (ModuleCat.mono_iff_injective standardHolimIso.inv).mp inferInstance
  change (homologyMap nativeHolimTailMap 1 ≫ standardHolimIso.inv).hom (holimClass 0) = _
  rw [nativeHolimTailMap_readout]
  simp only [holimClass, ModuleCat.inv_hom_apply, standardCokernelTailMap_value]

def nativeDerivedTailMap :=
  (LinearEndomorphismTower.differenceCokernelIsoRightDerived T).inv ≫ standardCokernelTailMap ≫
    (LinearEndomorphismTower.differenceCokernelIsoRightDerived T).hom

theorem nativeDerivedTailMap_class : nativeDerivedTailMap.hom (derivedClass 0) = derivedClass 1 := by
  change (LinearEndomorphismTower.differenceCokernelIsoRightDerived T).hom.hom
    (standardCokernelTailMap.hom
      ((LinearEndomorphismTower.differenceCokernelIsoRightDerived T).inv.hom (derivedClass 0))) = _
  simp only [derivedClass, ModuleCat.inv_hom_apply, standardCokernelTailMap_value]

example : nativeDerivedTailMap.hom (derivedClass 0) ≠ 0 := by
  rw [nativeDerivedTailMap_class]
  exact derivedClass_ne_zero 1

example : nativeDerivedTailMap.hom (derivedClass 0) ≠ derivedClass 0 := by
  rw [nativeDerivedTailMap_class]
  exact Ne.symm derivedClasses_distinct

end SequentialTailFinsuppMaps
