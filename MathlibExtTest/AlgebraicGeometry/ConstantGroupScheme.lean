/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.ConstantGroupScheme

/-!
# Tests for constant group schemes
-/

@[expose] public section

namespace MathlibExtTest.AlgebraicGeometry.ConstantGroupScheme

open CategoryTheory _root_.AlgebraicGeometry

universe u

/-- The constant group scheme is a group object in schemes over the base. -/
noncomputable example (S : Scheme.{u}) (G : Type u) [Group G] : GrpObj (Scheme.constant S G) :=
  inferInstance

open scoped MonObj in
/-- Its points over `T` are the locally constant maps from `T` to `G`, with pointwise
multiplication. -/
example (S : Scheme.{u}) (G : Type u) [Group G] (T : Over S) (g h : T ⟶ Scheme.constant S G) :
    Scheme.constantHomEquiv S G T (g * h) =
      Scheme.constantHomEquiv S G T g * Scheme.constantHomEquiv S G T h :=
  Scheme.constantHomEquiv_mul g h

/-- The point corresponding to a locally constant function takes the value `f x` at `x`. -/
example (S : Scheme.{u}) (G : Type u) (T : Over S) (f : LocallyConstant T.left G) (x : T.left) :
    Scheme.constantIndex S G (((Scheme.constantHomEquiv S G T).symm f).left x) = f x := by
  rw [← Scheme.constantHomEquiv_apply, Equiv.apply_symm_apply]

/-- Over a connected nonempty `T`, the points are the elements of `G`. -/
noncomputable example (S : Scheme.{u}) (G : Type u) [Group G] (T : Over S) [ConnectedSpace T.left] :
    (T ⟶ Scheme.constant S G) ≃ G :=
  Scheme.constantHomEquivOfConnected T

/-- For a finite group over a field, the constant group scheme is finite étale, of order `|G|`. -/
example (k : Type u) [Field k] (G : Type u) [Group G] [Fintype G] :
    IsFinite (Scheme.constant (Spec (.of k)) G).hom ∧ Etale (Scheme.constant (Spec (.of k)) G).hom ∧
      Module.finrank k (G → k) = Fintype.card G :=
  ⟨inferInstance, inferInstance, Module.finrank_fintype_fun_eq_card k⟩

/-- For a finite type over a field, the constant scheme is `Spec (G → k)`. -/
noncomputable example (k : Type u) [Field k] (G : Type u) [Finite G] :
    (Scheme.constant (Spec (.of k)) G).left ≅ Spec (.of (G → k)) :=
  Scheme.constantIsoSpec k G

end MathlibExtTest.AlgebraicGeometry.ConstantGroupScheme
