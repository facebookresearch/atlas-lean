/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.Group.SchemeTangentSpaceDualNumbers

/-! Tests for `MathlibExt.AlgebraicGeometry.Group.SchemeTangentSpaceDualNumbers`. -/

open CategoryTheory MonoidalCategory MonObj AlgebraicGeometry

namespace SchemeTangentSpaceDualNumbersTest

#check @Scheme.tangentSpaceEquivDualNumberPoints

/-- The Lie algebra of a group scheme is the set of `k[ε]`-points restricting to the identity. -/
noncomputable example {k : Type} [Field k] (G : Over (Spec (.of k))) [GrpObj G] :
    GrpObj.lie G ≃
      {q : Spec (.of (DualNumber k)) ⟶ G.left //
        q ≫ G.hom = Spec.map (CommRingCat.ofHom (algebraMap k (DualNumber k))) ∧
          Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom k k k).toRingHom) ≫ q =
            (η[G] : 𝟙_ _ ⟶ G).left} :=
  Scheme.tangentSpaceEquivDualNumberPoints η[G]

/-- A dual-number point lies over the structure map of `Spec k[ε]`. -/
example {k : Type} [Field k] (X : Over (Spec (.of k))) (p : 𝟙_ (Over (Spec (.of k))) ⟶ X)
    (v : Scheme.tangentSpace X (Scheme.pointOfSection p)) :
    (Scheme.tangentSpaceEquivDualNumberPoints p v).1 ≫ X.hom =
      Spec.map (CommRingCat.ofHom (algebraMap k (DualNumber k))) :=
  (Scheme.tangentSpaceEquivDualNumberPoints p v).2.1

end SchemeTangentSpaceDualNumbersTest
