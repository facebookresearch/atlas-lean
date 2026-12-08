/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.CategoryTheory.Monoidal.Comon_
public import Mathlib.LinearAlgebra.StdBasis
public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.Tactic

/-!
# The finite arrow coalgebra

The free module on two vertices and one arrow has grouplike vertex
coproducts and arrow coproduct `g ⊗ a + a ⊗ h`. Its counit takes both
vertices to one and the arrow to zero. Native finite-basis calculations
prove the comonoid laws over an arbitrary commutative ring.
-/

@[expose] public section
noncomputable section

open CategoryTheory MonoidalCategory
open scoped TensorProduct ComonObj

universe u

namespace ModuleCat.ArrowCoalgebra

variable (R : Type u) [CommRing R]

/-- The original finite free carrier with its independent vertex and arrow coordinates. -/
abbrev carrier : ModuleCat.{u} R := ModuleCat.of R (Fin 3 → R)

/-- A standard basis vector of the native finite free module. -/
def e (i : Fin 3) : carrier R := Pi.single i 1

/-- The original counit is the sum of the two vertex coordinates. -/
def counitLinear : carrier R →ₗ[R] R := LinearMap.proj 0 + LinearMap.proj 1

/-- The original coproduct uses the two grouplike vertices and one skew arrow. -/
def comulLinear : carrier R →ₗ[R] (carrier R ⊗[R] carrier R) :=
  (LinearMap.toSpanSingleton R _ (e R 0 ⊗ₜ[R] e R 0)).comp (LinearMap.proj 0) +
  (LinearMap.toSpanSingleton R _ (e R 1 ⊗ₜ[R] e R 1)).comp (LinearMap.proj 1) +
  (LinearMap.toSpanSingleton R _ (e R 0 ⊗ₜ[R] e R 2 + e R 2 ⊗ₜ[R] e R 1)).comp
    (LinearMap.proj 2)

@[simp] theorem counit_e0 : counitLinear R (e R 0) = 1 := by simp [counitLinear, e]
@[simp] theorem counit_e1 : counitLinear R (e R 1) = 1 := by simp [counitLinear, e]
@[simp] theorem counit_e2 : counitLinear R (e R 2) = 0 := by simp [counitLinear, e]
@[simp] theorem comul_e0 : comulLinear R (e R 0) = e R 0 ⊗ₜ[R] e R 0 := by
  simp [comulLinear, e]
@[simp] theorem comul_e1 : comulLinear R (e R 1) = e R 1 ⊗ₜ[R] e R 1 := by
  simp [comulLinear, e]
@[simp] theorem comul_e2 : comulLinear R (e R 2) = e R 0 ⊗ₜ[R] e R 2 + e R 2 ⊗ₜ[R] e R 1 := by
  simp [comulLinear, e]

/-- The actual finite-basis coproduct and counit earn the native comonoid structure. -/
def comonObj : ComonObj (carrier R) where
  counit := ModuleCat.ofHom (counitLinear R)
  comul := ModuleCat.ofHom (comulLinear R)
  counit_comul := by
    apply ModuleCat.hom_ext
    apply (Pi.basisFun R (Fin 3)).ext
    intro i
    simp only [Pi.basisFun_apply]
    change (counitLinear R).rTensor (carrier R) (comulLinear R (e R i)) =
      (TensorProduct.lid R (carrier R)).symm (e R i)
    fin_cases i <;> simp [e, TensorProduct.lid_symm_apply]
  comul_counit := by
    apply ModuleCat.hom_ext
    apply (Pi.basisFun R (Fin 3)).ext
    intro i
    simp only [Pi.basisFun_apply]
    change (counitLinear R).lTensor (carrier R) (comulLinear R (e R i)) =
      (TensorProduct.rid R (carrier R)).symm (e R i)
    fin_cases i <;> simp [e, TensorProduct.rid_symm_apply]
  comul_assoc := by
    apply ModuleCat.hom_ext
    apply (Pi.basisFun R (Fin 3)).ext
    intro i
    simp only [Pi.basisFun_apply]
    change (comulLinear R).lTensor (carrier R) (comulLinear R (e R i)) =
      TensorProduct.assoc R (carrier R) (carrier R) (carrier R)
        ((comulLinear R).rTensor (carrier R) (comulLinear R (e R i)))
    fin_cases i <;> simp [e, TensorProduct.tmul_add, TensorProduct.add_tmul, add_assoc]

instance carrier_comonObj : ComonObj (carrier R) := comonObj R

/-- The actual native coalgebra object on this original finite free carrier. -/
def coalgebra : Comon (ModuleCat.{u} R) := Comon.mk (carrier R)

/-- The first actual vertex point. -/
def leftPoint : 𝟙_ (ModuleCat.{u} R) ⟶ carrier R :=
  ModuleCat.ofHom (LinearMap.toSpanSingleton R _ (e R 0))

/-- The second actual vertex point. -/
def rightPoint : 𝟙_ (ModuleCat.{u} R) ⟶ carrier R :=
  ModuleCat.ofHom (LinearMap.toSpanSingleton R _ (e R 1))

@[simp] theorem leftPoint_apply (r : R) : leftPoint R r = r • e R 0 := rfl
@[simp] theorem rightPoint_apply (r : R) : rightPoint R r = r • e R 1 := rfl

attribute [local instance] ComonObj.instTensorUnit

instance leftPoint_isComonHom : IsComonHom (leftPoint R) where
  hom_counit := by ext r; simp [leftPoint, comonObj, counitLinear, e]
  hom_comul := by
    ext r
    change comulLinear R (r • e R 0) =
      TensorProduct.map (LinearMap.toSpanSingleton R _ (e R 0))
        (LinearMap.toSpanSingleton R _ (e R 0)) ((TensorProduct.lid R R).symm r)
    simp [TensorProduct.lid_symm_apply, TensorProduct.tmul_smul]

instance rightPoint_isComonHom : IsComonHom (rightPoint R) where
  hom_counit := by ext r; simp [rightPoint, comonObj, counitLinear, e]
  hom_comul := by
    ext r
    change comulLinear R (r • e R 1) =
      TensorProduct.map (LinearMap.toSpanSingleton R _ (e R 1))
        (LinearMap.toSpanSingleton R _ (e R 1)) ((TensorProduct.lid R R).symm r)
    simp [TensorProduct.lid_symm_apply, TensorProduct.tmul_smul]

/-- Every original element has the three finite basis coordinates. -/
theorem coordinates (x : carrier R) :
    x = x 0 • e R 0 + x 1 • e R 1 + x 2 • e R 2 := by
  ext i
  fin_cases i <;> simp [e]

end ModuleCat.ArrowCoalgebra
