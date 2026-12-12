/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.LinearAlgebra.TensorProduct.Tower

/-!
# Extension of scalars to a noncommutative algebra

For a commutative ring `k` and a ring `E` with its given `k`-algebra structure,
the objects are the native tensor products `E ⊗[k] X` and the maps are native
`LinearMap.baseChange`. The target algebra need not be commutative.

Both module categories use the common carrier universe `max u v w`, where
`u` and `v` are the ring universes and `w` is an auxiliary module universe.
This permits restriction of scalars in the same two categories without a
smallness hypothesis or a second module encoding.
-/

@[expose] public section
noncomputable section

open CategoryTheory
open scoped TensorProduct

namespace ModuleCat.AlgebraScalarExtension

universe u v w

variable (k : Type u) [CommRing k] (E : Type v) [Ring E] [Algebra k E]

/-- The native tensor module over the target algebra. -/
def obj (X : ModuleCat.{max u v w} k) : ModuleCat.{max u v w} E :=
  ModuleCat.of E (E ⊗[k] X)

/-- The original coefficient map extended to an `E`-linear map by native base change. -/
def map {X Y : ModuleCat.{max u v w} k} (f : X ⟶ Y) : obj k E X ⟶ obj k E Y :=
  ModuleCat.ofHom (f.hom.baseChange E)

/-- The coefficient map acts on the second factor of a pure scalar tensor. -/
@[simp]
theorem map_tmul {X Y : ModuleCat.{max u v w} k} (f : X ⟶ Y) (e : E) (x : X) :
    map k E f (e ⊗ₜ[k] x) = e ⊗ₜ[k] f x := rfl

/-- Native base change preserves the identity coefficient map. -/
theorem map_id (X : ModuleCat.{max u v w} k) : map k E (𝟙 X) = 𝟙 (obj k E X) := by
  apply ModuleCat.hom_ext
  change (LinearMap.id : X →ₗ[k] X).baseChange E = LinearMap.id
  exact LinearMap.baseChange_id

/-- Native base change preserves the actual composite of coefficient maps. -/
theorem map_comp {X Y Z : ModuleCat.{max u v w} k} (f : X ⟶ Y) (g : Y ⟶ Z) :
    map k E (f ≫ g) = map k E f ≫ map k E g := by
  apply ModuleCat.hom_ext
  change (g.hom.comp f.hom).baseChange E = (g.hom.baseChange E).comp (f.hom.baseChange E)
  exact LinearMap.baseChange_comp f.hom g.hom

end ModuleCat.AlgebraScalarExtension

namespace ModuleCat

universe u v w

variable (k : Type u) [CommRing k] (E : Type v) [Ring E] [Algebra k E]

/-- Extension of scalars to an arbitrary `k`-algebra using the native tensor modules and maps. -/
def algebraScalarExtension :
    ModuleCat.{max u v w} k ⥤ ModuleCat.{max u v w} E where
  obj := AlgebraScalarExtension.obj k E
  map := AlgebraScalarExtension.map k E
  map_id := AlgebraScalarExtension.map_id k E
  map_comp := AlgebraScalarExtension.map_comp k E

/-- The generalized scalar-extension functor is additive in the original coefficient map. -/
instance algebraScalarExtension_additive : (algebraScalarExtension.{u, v, w} k E).Additive where
  map_add {X Y f g} := by
    apply ModuleCat.hom_ext
    change (f.hom + g.hom).baseChange E = f.hom.baseChange E + g.hom.baseChange E
    exact LinearMap.baseChange_add f.hom g.hom

end ModuleCat
