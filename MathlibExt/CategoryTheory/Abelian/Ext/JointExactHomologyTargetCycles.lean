/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.JointExactHomologyCycleDetection
public import Mathlib.LinearAlgebra.Prod

/-!
# Actual joint target cycle classes and boundary module

The two original target cycle modules give their native product module. Its
actual class map is surjective and has exactly the product of the two original
boundary kernels. The original joint exact cycle map gives the actual joint
homology class formula, keeping the two target Ext worlds independent.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Abelian.Ext.CoefficientObstructionDiagram

universe uC vC wC uD vD wD uE vE wE uA

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasExt.{wC} C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasExt.{wD} D]
  {E : Type uE} [Category.{vE} E] [Abelian E] [HasExt.{wE} E]
  {A : Type uA} [Ring A]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  (G : C ⥤ E) [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  {X Y : C} (r : Retract X Y)
  (S : ShortComplex (CoefficientObstructionDiagram C A)) (m : ℕ)

/-- **The original two exact cycle maps give their actual joint product map.**
For original `F,G,S,r,m`, \(Z_C(S)\to Z_D(FS)\times Z_E(GS)\) sends `z` to its
two actual exact cycle images, with independent target module carriers.

Source: earned original exact cycle linear maps and native linear-map product.
-/
def jointExactHomologyCycleMap : coefficientCycles r S m →ₗ[A]
    (coefficientCycles (r.map F) (S.map (exactCoefficientFunctor F)) m ×
      coefficientCycles (r.map G) (S.map (exactCoefficientFunctor G)) m) :=
  (exactCoefficientCycleLinearMap F r S m).prod (exactCoefficientCycleLinearMap G r S m)

/-- **The actual joint target cycle boundary module is the product of the original two boundaries.**
For original `F,G,S,r,m`, \(B_{D,E}=B_D(FS)\times B_E(GS)\) is a native submodule
of the actual product target cycle module.

Source: actual original target boundary modules and native submodule product.
-/
def jointExactHomologyTargetBoundaries : Submodule A
    (coefficientCycles (r.map F) (S.map (exactCoefficientFunctor F)) m ×
      coefficientCycles (r.map G) (S.map (exactCoefficientFunctor G)) m) :=
  (coefficientBoundaries (r.map F) (S.map (exactCoefficientFunctor F)) m).prod
    (coefficientBoundaries (r.map G) (S.map (exactCoefficientFunctor G)) m)

/-- **The actual joint target cycle-class map is the product of the original native class maps.**
For original `F,G,S,r,m`, it sends `(z_D,z_E)` to `([z_D],[z_E])` in the actual
two native target homology modules.

Source: actual original target class maps and native linear-map product map.
-/
def jointExactHomologyTargetClassMap :
    (coefficientCycles (r.map F) (S.map (exactCoefficientFunctor F)) m ×
      coefficientCycles (r.map G) (S.map (exactCoefficientFunctor G)) m) →ₗ[A]
    ((coefficientHomologyFunctor (r.map F) m).obj (S.map (exactCoefficientFunctor F)) ×
      (coefficientHomologyFunctor (r.map G) m).obj (S.map (exactCoefficientFunctor G))) :=
  (coefficientCycleClass (r.map F) (S.map (exactCoefficientFunctor F)) m).hom.prodMap
    (coefficientCycleClass (r.map G) (S.map (exactCoefficientFunctor G)) m).hom

/-- **The actual joint exact homology class has the original joint exact cycle representative.**
For original `F,G,S,r,m,z`, the class image under the native joint map is the
joint target class of its actual two exact cycle images.

Source: the two earned original exact homology class formulas.
-/
theorem jointExactHomologyLinearMap_class (z : coefficientCycles r S m) :
    jointExactHomologyLinearMap F G r S m ((coefficientCycleClass r S m).hom z) =
      jointExactHomologyTargetClassMap F G r S m (jointExactHomologyCycleMap F G r S m z) := by
  apply Prod.ext
  · exact exactCoefficientHomologyLinearMap_class F r S m z
  · exact exactCoefficientHomologyLinearMap_class G r S m z

/-- **The actual joint target class map is surjective onto the full target homology product.**
For original `F,G,S,r,m`, the two actual native cycle-class surjections provide
an original cycle pair for every target homology pair.

Source: earned original target cycle-class representatives, with no target outcome input.
-/
theorem jointExactHomologyTargetClassMap_surjective :
    Function.Surjective (jointExactHomologyTargetClassMap F G r S m) := by
  intro h
  obtain ⟨z, hz⟩ := coefficientCycleClass_surjective (r.map F)
    (S.map (exactCoefficientFunctor F)) m h.1
  obtain ⟨z', hz'⟩ := coefficientCycleClass_surjective (r.map G)
    (S.map (exactCoefficientFunctor G)) m h.2
  exact ⟨(z, z'), Prod.ext hz hz'⟩

/-- **The actual joint target class kernel is exactly the original product boundary module.**
For original `F,G,S,r,m`, a target cycle pair has zero class iff both original
target cycles belong to their actual boundary modules.

Source: the two earned native class-zero boundary criteria and product coordinates.
-/
theorem jointExactHomologyTargetClassMap_kernel :
    (jointExactHomologyTargetClassMap F G r S m).ker =
      jointExactHomologyTargetBoundaries F G r S m := by
  apply Submodule.ext
  intro z
  constructor
  · intro hz
    exact ⟨(coefficientCycleClass_zero_iff (r.map F) (S.map (exactCoefficientFunctor F)) m z.1).mp
        (congrArg Prod.fst hz),
      (coefficientCycleClass_zero_iff (r.map G) (S.map (exactCoefficientFunctor G)) m z.2).mp
        (congrArg Prod.snd hz)⟩
  · rintro ⟨hz, hz'⟩
    apply Prod.ext
    · exact (coefficientCycleClass_zero_iff (r.map F)
        (S.map (exactCoefficientFunctor F)) m z.1).mpr hz
    · exact (coefficientCycleClass_zero_iff (r.map G)
        (S.map (exactCoefficientFunctor G)) m z.2).mpr hz'

end CategoryTheory.Abelian.Ext.CoefficientObstructionDiagram
