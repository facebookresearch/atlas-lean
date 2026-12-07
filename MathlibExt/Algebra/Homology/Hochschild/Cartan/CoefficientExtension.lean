/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.Hochschild.Cartan.NormalizedCartan
public import MathlibExt.Algebra.Homology.Hochschild.NonUnital.UnitalComparison
public import Mathlib.LinearAlgebra.TensorProduct.Prod

/-!
# The native derivation coefficient extension

The coefficient module M×M has the actual left action
a·(x,y)=(a·x,D(a)·x+a·y) and diagonal symmetric right action.
The Leibniz rule earns the left representation. These actions feed
the existing nonunital coefficient Hochschild constructor; its
boundary square will supply contraction anticommutation.

No differential or anticommutation law is an input field, and no
Connes operator is assigned to the coefficient extension.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open MathlibExt.LinearAlgebra
open scoped TensorProduct

universe u v w

namespace ModuleCat.Algebra.Hochschild.Cartan.CoefficientExtension

variable (k : Type u) [CommRing k] (A : Type v) [CommRing A] [Algebra k A]
  (M : Type w) [AddCommGroup M] [Module k M] [Module A M]
  [SMulCommClass k A M] [IsScalarTower k A M]

local instance : Module Aᵐᵒᵖ M := Module.oppositeOfCommutingAction A M
local instance : SMulCommClass A Aᵐᵒᵖ M := Module.oppositeOfCommutingAction_actionsComm A M
local instance : SMulCommClass k Aᵐᵒᵖ M := Module.oppositeOfCommutingAction_smulComm A M (R := k)
local instance : IsScalarTower k Aᵐᵒᵖ M := Module.oppositeOfCommutingAction_isScalarTower A M (R := k)

/-- The existing ordinary coefficient left representation. -/
abbrev leftBase : A →ₙₐ[k] Module.End k M :=
  (Algebra.lsmul k k M (A := A)).toNonUnitalAlgHom

/-- The existing symmetric coefficient right representation. -/
abbrev rightBase : Aᵐᵒᵖ →ₙₐ[k] Module.End k M :=
  (Algebra.lsmul k k M (A := Aᵐᵒᵖ)).toNonUnitalAlgHom

/-- The actual derivation extension's left representation is earned from D's Leibniz rule. -/
def leftAction (D : Derivation k A A) : A →ₙₐ[k] Module.End k (M × M) where
  toFun a := FirstOrder.lift (leftBase k A M a) (leftBase k A M (D a))
  map_zero' := by simp only [map_zero, FirstOrder.lift_zero]
  map_add' a b := by
    simp only [map_add, FirstOrder.lift_add]
  map_smul' r a := by
    simp only [map_smul, FirstOrder.lift_smul]
  map_mul' a b := by
    change FirstOrder.lift (leftBase k A M (a * b)) (leftBase k A M (D (a * b))) =
      (FirstOrder.lift (leftBase k A M a) (leftBase k A M (D a))).comp
        (FirstOrder.lift (leftBase k A M b) (leftBase k A M (D b)))
    rw [FirstOrder.lift_comp]
    congr 1
    · exact map_mul (leftBase k A M) a b
    · rw [D.leibniz]
      simp only [smul_eq_mul]
      rw [mul_comm b (D a)]
      simp only [map_add, map_mul, Module.End.mul_eq_comp]
      abel

/-- The actual diagonal right action uses the existing symmetric coefficient representation. -/
def rightAction : Aᵐᵒᵖ →ₙₐ[k] Module.End k (M × M) where
  toFun a := FirstOrder.lift (rightBase k A M a) 0
  map_zero' := by simp only [map_zero, FirstOrder.lift_zero]
  map_add' a b := by simp only [map_add, ← FirstOrder.lift_add, add_zero]
  map_smul' r a := by simp only [map_smul, ← FirstOrder.lift_smul, smul_zero]
  map_mul' a b := by
    change FirstOrder.lift (rightBase k A M (a * b)) 0 =
      (FirstOrder.lift (rightBase k A M a) 0).comp (FirstOrder.lift (rightBase k A M b) 0)
    rw [FirstOrder.lift_comp]
    simp only [map_mul, Module.End.mul_eq_comp, LinearMap.zero_comp,
      LinearMap.comp_zero, add_zero]

/-- Both actual coefficient actions commute, including the derivation term. -/
theorem actions_commute (D : Derivation k A A) (a : A) (b : Aᵐᵒᵖ) (m : M × M) :
    leftAction k A M D a (rightAction k A M b m) =
      rightAction k A M b (leftAction k A M D a m) := by
  apply Prod.ext
  · exact smul_comm a b m.1
  · change D a • (b • m.1) + a • (b • m.2) = b • (D a • m.1 + a • m.2)
    rw [smul_add, smul_comm (D a) b, smul_comm a b]

/-- The ordinary symmetric coefficient representations commute. -/
theorem ordinary_actions_commute (a : A) (b : Aᵐᵒᵖ) (m : M) :
    leftBase k A M a (rightBase k A M b m) = rightBase k A M b (leftBase k A M a m) :=
  smul_comm a b m

/-- The actual ordinary coefficient complex, using the existing Hochschild engine. -/
abbrev baseComplex : ChainComplex (ModuleCat.{max u v w} k) ℕ :=
  NonUnital.complex (leftBase k A M) (rightBase k A M) (ordinary_actions_commute k A M)

/-- The actual derivation coefficient complex is constructed by that same native engine. -/
abbrev extensionComplex (D : Derivation k A A) :
    ChainComplex (ModuleCat.{max u v w} k) ℕ :=
  NonUnital.complex (leftAction k A M D) (rightAction k A M) (actions_commute k A M D)

/-- The ordinary nonunital-coordinate complex is the existing symmetric coefficient complex. -/
def baseIso :
    baseComplex k A M ≅ Symmetric.chainComplex k A M :=
  NonUnital.complexIsoUnital (k := k) (A := A) (M := M)

@[simp]
theorem baseIso_hom_f (n : ℕ) : (baseIso k A M).hom.f n = 𝟙 _ :=
  NonUnital.complexIsoUnital_hom_f n

@[simp]
theorem baseIso_inv_f (n : ℕ) : (baseIso k A M).inv.f n = 𝟙 _ :=
  NonUnital.complexIsoUnital_inv_f n

/-- The native nonunital and symmetric coefficient boundaries agree on their common tensor objects. -/
theorem base_boundary (n : ℕ) :
    (baseComplex k A M).d (n + 1) n = (Symmetric.chainComplex k A M).d (n + 1) n := by
  simpa only [baseIso_hom_f, Category.id_comp, Category.comp_id] using
    ((baseIso k A M).hom.comm (n + 1) n).symm

/-- Native tensor distribution gives the two actual coefficient components. -/
def tensorIso (D : Derivation k A A) (n : ℕ) :
    (extensionComplex k A M D).X n ≅
      ModuleCat.of k ((baseComplex k A M).X n × (baseComplex k A M).X n) :=
  (TensorProduct.prodLeft k k M M (TensorPower k n A)).toModuleIso

/-- Inject the first actual coefficient component. -/
def coefficientInclusion (D : Derivation k A A) (n : ℕ) :
    (baseComplex k A M).X n →ₗ[k] (extensionComplex k A M D).X n :=
  TensorProduct.map (LinearMap.inl k M M) LinearMap.id

/-- Read the second actual coefficient component. -/
def coefficientProjection (D : Derivation k A A) (n : ℕ) :
    (extensionComplex k A M D).X n →ₗ[k] (baseComplex k A M).X n :=
  TensorProduct.map (LinearMap.snd k M M) LinearMap.id

/-- The actual coefficient contraction is the signed last-face corner of the native extension. -/
def contraction (D : Derivation k A A) (n : ℕ) :
    (baseComplex k A M).X (n + 1) ⟶ (baseComplex k A M).X n :=
  ModuleCat.ofHom
    ((-1 : k) ^ (n + 2) • ((coefficientProjection k A M D n).comp
      (((NonUnital.face (leftAction k A M D) (rightAction k A M) (actions_commute k A M D)
          n (Fin.last (n + 1))).hom).comp (coefficientInclusion k A M D (n + 1)))))

/-- The native coefficient corner retains the actual last-factor derivative and coefficient action. -/
theorem contraction_tprod (D : Derivation k A A) (n : ℕ) (m : M) (a : Fin (n + 1) → A) :
    (contraction k A M D n).hom (m ⊗ₜ[k] PiTensorProduct.tprod k a) =
      (-1 : k) ^ (n + 2) •
        (D (a (Fin.last n)) • m ⊗ₜ[k] PiTensorProduct.tprod k (hochschildDropLast a)) := by
  simpa only [contraction, LinearMap.smul_apply, LinearMap.comp_apply,
    coefficientInclusion, coefficientProjection, TensorProduct.map_tmul, LinearMap.id_apply,
    LinearMap.inl_apply, LinearMap.snd_apply, NonUnital.face_last_tprod,
    leftAction, FirstOrder.lift_snd, map_zero, add_zero]
end ModuleCat.Algebra.Hochschild.Cartan.CoefficientExtension
