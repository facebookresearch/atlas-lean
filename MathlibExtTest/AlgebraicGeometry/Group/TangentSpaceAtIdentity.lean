/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.Group.TangentSpaceAtIdentity

/-! Tests for `MathlibExt.AlgebraicGeometry.Group.TangentSpaceAtIdentity`. -/

open CategoryTheory MonoidalCategory MonObj AlgebraicGeometry

namespace TangentSpaceAtIdentityTest

attribute [local instance] Scheme.stalkAlgebra

#check @GrpObj.tangentSpaceAtIdentity_properties

/-- The Lie algebra of a group scheme smooth of relative dimension `d` has dimension `d`. -/
example {k : Type} [Field k] (G : Over (Spec (.of k))) [GrpObj G] (d : ℕ)
    [SmoothOfRelativeDimension d G.hom] : Module.finrank k (GrpObj.lie G) = d :=
  (GrpObj.tangentSpaceAtIdentity_properties G).2.2.2 d

/-- The identity morphism preserves the identity. -/
example {k : Type} [Field k] (G : Over (Spec (.of k))) [GrpObj G] :
    ∃ h : (𝟙 G : G ⟶ G).left (Scheme.pointOfSection η[G]) = Scheme.pointOfSection η[G],
      ((Scheme.tangentSpaceCongr h).toLinearMap ∘ₗ
          Scheme.Hom.differential (𝟙 G) (Scheme.pointOfSection η[G]) :
          GrpObj.lie G →ₗ[k] GrpObj.lie G) =
        (Scheme.tangentSpaceCongr h).toLinearMap ∘ₗ
          (Scheme.Hom.cotangentMap (𝟙 G) (Scheme.pointOfSection η[G])).dualMap :=
  (GrpObj.tangentSpaceAtIdentity_properties G).2.2.1 G (𝟙 G) (Category.comp_id _)

end TangentSpaceAtIdentityTest
