/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.AlgebraicGeometry.Group.SchemeTangentSpace

/-! Tests for `MathlibExt.AlgebraicGeometry.Group.SchemeTangentSpace`. -/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory IsLocalRing MonObj AlgebraicGeometry

namespace MathlibExtTest.SchemeTangentSpace

universe u

variable {k : Type u} [Field k]

attribute [local instance] Scheme.stalkAlgebra

-- The cotangent map is `Ideal.mapCotangent` of the stalk map, by definition.
example {X Y : Over (Spec (.of k))} (φ : X ⟶ Y) (x : X.left) :
    Scheme.Hom.cotangentMap φ x =
      Ideal.mapCotangent (maximalIdeal _) (maximalIdeal _) (Scheme.Hom.stalkAlgHom φ x)
        (Scheme.Hom.maximalIdeal_le_comap_stalkAlgHom φ x) :=
  rfl

-- The differential is `k`-linear, from `T_x X` to `T_{φ x} Y`.
example {X Y : Over (Spec (.of k))} (φ : X ⟶ Y) (x : X.left) (c : k)
    (v w : Scheme.tangentSpace X x) :
    Scheme.Hom.differential φ x (c • v + w) =
      c • Scheme.Hom.differential φ x v + Scheme.Hom.differential φ x w := by
  simp

-- The chain rule, evaluated at a tangent vector.
example {X Y Z : Over (Spec (.of k))} (φ : X ⟶ Y) (ψ : Y ⟶ Z) (x : X.left)
    (v : Scheme.tangentSpace X x) :
    Scheme.Hom.differential (φ ≫ ψ) x v =
      Scheme.Hom.differential ψ (φ.left x) (Scheme.Hom.differential φ x v) :=
  LinearMap.congr_fun (Scheme.Hom.differential_comp φ ψ x) v

-- The Lie algebra of a group scheme is a `k`-vector space.
noncomputable example (G : Over (Spec (.of k))) [GrpObj G] : Module k (GrpObj.lie G) :=
  inferInstance

-- A constant morphism to the identity has zero differential.
example (G : Over (Spec (.of k))) [GrpObj G] (X : Over (Spec (.of k))) (x : X.left) :
    Scheme.Hom.differential (toUnit X ≫ η[G]) x = 0 :=
  Scheme.Hom.differential_eq_zero_of_factors η[G] x

end MathlibExtTest.SchemeTangentSpace
