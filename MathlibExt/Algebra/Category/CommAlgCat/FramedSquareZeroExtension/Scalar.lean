/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import MathlibExt.Algebra.Category.CommAlgCat.FramedSquareZeroExtension.CoefficientAdditivity
public import Mathlib.Algebra.Module.LinearMap.Basic

/-!
# Scalar multiplication on framed square-zero extension classes

Multiplication by r on an S-module M induces coefficient pushout on the framed extension
classes of S by M. Identity and composition of coefficient maps give one and multiplication
of scalars. Addition of coefficient maps and their additive action on Baer classes give the
two distributive laws. These operations make the existing Baer abelian group an S-module.

The action depends only on the scalar's endomorphism of M. In particular, a scalar
annihilating M annihilates every extension class. The base ring has an independent universe;
no flatness of the coefficient module is needed.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory

universe v u

namespace CommAlgCat

open FramedSquareZeroExtension

variable {k : Type v} [CommRing k] {S : CommAlgCat.{u} k}
variable {M : ModuleCat.{u} ↥S}

local notation "idM" => (LinearMap.id : M.carrier →ₗ[↥S] M.carrier)

/-- A scalar acts by actual coefficient pushout along its multiplication endomorphism of M. -/
def exalcommScalar (r : ↥S) (c : Exalcomm S M) : Exalcomm S M :=
  exalcommPushoutHom (r • idM) c

private theorem scalarCoefficient_one : (1 : ↥S) • idM = idM :=
  one_smul ↥S idM

private theorem scalarCoefficient_mul (r s : ↥S) :
    (r * s) • idM = (r • idM).comp (s • idM) := by
  ext m
  simp only [LinearMap.smul_apply, LinearMap.id_apply, LinearMap.comp_apply, mul_smul]

private theorem scalarCoefficient_add (r s : ↥S) :
    (r + s) • idM = r • idM + s • idM := add_smul r s idM

private theorem scalarCoefficient_zero : (0 : ↥S) • idM = 0 :=
  zero_smul ↥S idM

private theorem exalcommScalar_one (c : Exalcomm S M) : exalcommScalar (1 : ↥S) c = c := by
  change exalcommPushout ((1 : ↥S) • idM) c = c
  rw [scalarCoefficient_one]
  exact exalcommPushout_id c

private theorem exalcommScalar_mul (r s : ↥S) (c : Exalcomm S M) :
    exalcommScalar (r * s) c = exalcommScalar r (exalcommScalar s c) := by
  change exalcommPushout ((r * s) • idM) c =
    exalcommPushout (r • idM) (exalcommPushout (s • idM) c)
  rw [scalarCoefficient_mul]
  exact (exalcommPushout_comp (s • idM) (r • idM) c).symm

private theorem exalcommScalar_zero_class (r : ↥S) :
    exalcommScalar r (0 : Exalcomm S M) = 0 :=
  (exalcommPushoutHom (r • idM)).map_zero

private theorem exalcommScalar_add_class (r : ↥S) (c d : Exalcomm S M) :
    exalcommScalar r (c + d) = exalcommScalar r c + exalcommScalar r d :=
  (exalcommPushoutHom (r • idM)).map_add c d

private theorem exalcommScalar_add (r s : ↥S) (c : Exalcomm S M) :
    exalcommScalar (r + s) c = exalcommScalar r c + exalcommScalar s c := by
  change exalcommPushout ((r + s) • idM) c =
    exalcommPushout (r • idM) c + exalcommPushout (s • idM) c
  rw [scalarCoefficient_add]
  exact exalcommPushout_addCoefficient (r • idM) (s • idM) c

private theorem exalcommScalar_zero (c : Exalcomm S M) :
    exalcommScalar (0 : ↥S) c = 0 := by
  change exalcommPushout ((0 : ↥S) • idM) c = 0
  rw [scalarCoefficient_zero]
  exact exalcommPushout_zeroCoefficient c

/-- The actual coefficient-pushout action is a module structure on the Baer abelian group. -/
noncomputable instance instModuleExalcomm (S : CommAlgCat.{u} k) (M : ModuleCat.{u} ↥S) :
    Module ↥S (Exalcomm S M) where
  smul := exalcommScalar
  one_smul := exalcommScalar_one
  mul_smul := exalcommScalar_mul
  smul_zero := exalcommScalar_zero_class
  smul_add := exalcommScalar_add_class
  add_smul := exalcommScalar_add
  zero_smul := exalcommScalar_zero

/-- The module action is the pushout of the actual multiplication-r coefficient map. -/
@[simp]
theorem exalcomm_smul_eq_pushout (r : ↥S) (c : Exalcomm S M) :
    r • c = exalcommPushout (r • idM) c := rfl

/-- A scalar multiple of a representative is its actual coefficient-pushout representative. -/
@[simp]
theorem exalcomm_smul_mk (r : ↥S) (e : FramedSquareZeroExtension S M) :
    (r • (_root_.Quotient.mk' e : Exalcomm S M)) =
      _root_.Quotient.mk' (e.pushout (r • idM)) := by
  rw [exalcomm_smul_eq_pushout, exalcommPushout_mk]

/-- Scalars with the same action on the coefficient module have the same action on classes. -/
theorem exalcomm_smul_eq_of_coefficient (r s : ↥S)
    (h : ∀ m : M.carrier, r • m = s • m) (c : Exalcomm S M) : r • c = s • c := by
  have hφ : r • idM = s • idM := by
    ext m
    exact h m
  rw [exalcomm_smul_eq_pushout, exalcomm_smul_eq_pushout, hφ]

/-- Every scalar annihilating M also annihilates its actual framed extension classes. -/
theorem exalcomm_smul_eq_zero_of_coefficient (r : ↥S)
    (h : ∀ m : M.carrier, r • m = 0) (c : Exalcomm S M) : r • c = 0 := by
  have hφ : r • idM = 0 := by
    ext m
    exact h m
  rw [exalcomm_smul_eq_pushout, hφ, exalcommPushout_zeroCoefficient]

end CommAlgCat
