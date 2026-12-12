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
    [SmoothOfRelativeDimension d G.hom] : Module.rank k (GrpObj.lie G) = d :=
  (GrpObj.tangentSpaceAtIdentity_properties G).2.2.2 d

/-- The differential of the identity morphism acts on dual-number points as the identity. -/
example {k : Type} [Field k] (G : Over (Spec (.of k))) [GrpObj G] (v : GrpObj.lie G) :
    (Scheme.tangentSpaceEquivDualNumberPoints η[G]
        (Scheme.tangentSpaceCongr (Category.comp_id _)
          (Scheme.Hom.differential (𝟙 G) η[G] v))).1 =
      (Scheme.tangentSpaceEquivDualNumberPoints η[G] v).1 ≫ (𝟙 G : G ⟶ G).left :=
  (GrpObj.tangentSpaceAtIdentity_properties G).2.2.1 G (𝟙 G) (Category.comp_id _) v

/-- The point of a tangent vector at the identity is the spectrum of an algebra map whose
`ε`-coefficients are the values of the vector. -/
example {k : Type} [Field k] (G : Over (Spec (.of k))) [GrpObj G] (v : GrpObj.lie G)
    (m : IsLocalRing.maximalIdeal (G.left.presheaf.stalk (Scheme.pointOfSection η[G]))) :
    ∃ φ : G.left.presheaf.stalk (Scheme.pointOfSection η[G]) →ₐ[k] DualNumber k,
      (φ m).snd = v ((IsLocalRing.maximalIdeal _).toCotangent m) := by
  obtain ⟨φ, hφ, -⟩ := (GrpObj.tangentSpaceAtIdentity_properties G).2.1 v
  exact ⟨φ, hφ m⟩

end TangentSpaceAtIdentityTest
