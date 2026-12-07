/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.CategoryTheory.Monoidal.Internal.Types.Grp
public import Mathlib.CategoryTheory.Monoidal.Hopf_

/-!
# Native group objects as Hopf objects in types

The native group-to-group-object functor already supplies multiplication,
unit and inversion. Diagonal and terminal maps supply the comonoid.
The Cartesian identities prove the bimonoid laws, and the native group
inverse identities prove the two Hopf laws. This gives a functor from
groups to native Hopf objects without constructing another group law.
-/

@[expose] public section
noncomputable section

open CategoryTheory MonoidalCategory

universe u

namespace CategoryTheory.Hopf.Types

variable (G : GrpCat.{u})

local instance groupObject : GrpObj (G : Type u) :=
  (GrpTypeEquivalenceGrp.inverse.obj G).grp

/-- The canonical diagonal comonoid on the native group carrier. -/
def comonObj : ComonObj (G : Type u) where
  counit := ↾fun _ => PUnit.unit
  comul := ↾fun x => (x, x)
  counit_comul := by ext x; rfl
  comul_counit := by ext x; rfl
  comul_assoc := by ext x; rfl

/-- The native multiplication and diagonal satisfy the actual bimonoid compatibility laws. -/
def bimonObj : BimonObj (G : Type u) where
  toMonObj := inferInstance
  toComonObj := comonObj G
  mul_comul := by ext x; rfl
  one_comul := by ext x; rfl
  mul_counit := by ext x; rfl
  one_counit := by ext x; cases x; rfl

/-- The native group inverse is an antipode for this constructed bimonoid. -/
def hopfObj : HopfObj (G : Type u) where
  toBimonObj := bimonObj G
  antipode := GrpObj.inv (X := (G : Type u))
  antipode_left := by
    ext x
    change x⁻¹ * x = 1
    exact inv_mul_cancel x
  antipode_right := by
    ext x
    change x * x⁻¹ = 1
    exact mul_inv_cancel x

/-- The native Hopf object associated to a group. -/
def object : Hopf (Type u) where
  X := G
  hopf := hopfObj G

/-- The native group carrier is retained. -/
@[simp] theorem object_X : (object G).X = G := rfl

/-- The native antipode is the given group inverse. -/
@[simp] theorem object_antipode_apply (g : G) :
    HopfObj.antipode (X := (object G).X) g = g⁻¹ := rfl

/-- The coproduct is the actual diagonal. -/
@[simp] theorem object_comul_apply (g : G) :
    ComonObj.comul (X := (object G).X) g = (g, g) := rfl

/-- The multiplication is the native group multiplication. -/
@[simp] theorem object_mul_apply (g h : G) :
    MonObj.mul (X := (object G).X) (g, h) = g * h := rfl

/-- Native group homomorphisms preserve the constructed diagonal and terminal maps. -/
def map {G H : GrpCat.{u}} (f : G ⟶ H) : object G ⟶ object H :=
  InducedCategory.homMk (Comon.Hom.mk'
    (MonTypeEquivalenceMon.inverse.map ((forget₂ GrpCat MonCat).map f))
    (by apply Mon.Hom.ext; ext x; rfl)
    (by apply Mon.Hom.ext; ext x; rfl))

/-- Forgetting the native Hopf image map gives the given group homomorphism. -/
@[simp] theorem map_base {G H : GrpCat.{u}} (f : G ⟶ H) :
    (map f).hom.hom.hom = ↾f := rfl

/-- Native groups give a functor of native Hopf objects. -/
def functor : GrpCat.{u} ⥤ Hopf (Type u) where
  obj := object
  map := map
  map_id _ := by apply InducedCategory.hom_ext; apply Bimon.ext; rfl
  map_comp _ _ := by apply InducedCategory.hom_ext; apply Bimon.ext; rfl

end CategoryTheory.Hopf.Types
