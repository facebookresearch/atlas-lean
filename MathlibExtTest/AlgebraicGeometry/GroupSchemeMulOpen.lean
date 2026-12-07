/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.GroupSchemeMulOpen

/-!
# Tests for the openness of multiplication on a group scheme over a field
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
  CartesianMonoidalCategory MonObj

namespace MathlibExtTest.AlgebraicGeometry.GroupSchemeMulOpen

universe u

/-- The multiplication `G ×_k G ⟶ G` of a group scheme over a field is an open map. -/
example {k : Type u} [Field k] {G : Scheme.{u}} (f : G ⟶ Spec (.of k)) [GrpObj (Over.mk f)] :
    IsOpenMap (μ[Over.mk f]).left.base :=
  isOpenMap_mul_of_grpObj f

/-- In particular, the image under the multiplication of an open subset of `G ×_k G` is open. -/
example {k : Type u} [Field k] {G : Scheme.{u}} (f : G ⟶ Spec (.of k)) [GrpObj (Over.mk f)]
    (W : Set (Over.mk f ⊗ Over.mk f).left) (hW : IsOpen W) :
    IsOpen ((μ[Over.mk f]).left.base '' W) :=
  isOpenMap_mul_of_grpObj f W hW

/-- The image of the whole of `G ×_k G` under the multiplication is open. -/
example {k : Type u} [Field k] {G : Scheme.{u}} (f : G ⟶ Spec (.of k)) [GrpObj (Over.mk f)] :
    IsOpen (Set.range (μ[Over.mk f]).left.base) :=
  (isOpenMap_mul_of_grpObj f).isOpen_range

end MathlibExtTest.AlgebraicGeometry.GroupSchemeMulOpen
