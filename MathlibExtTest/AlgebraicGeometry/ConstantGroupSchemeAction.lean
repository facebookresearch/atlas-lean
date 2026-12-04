/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.ConstantGroupSchemeAction

/-!
# Tests for actions of connected groups on constant group schemes
-/

@[expose] public section

namespace MathlibExtTest.AlgebraicGeometry.ConstantGroupSchemeAction

open CategoryTheory CartesianMonoidalCategory MonoidalCategory _root_.AlgebraicGeometry

universe u

/-- For a monoid scheme `E` with connected underlying scheme, a morphism `E ⊗ ∐_γ S ⟶ ∐_γ S` to a
constant scheme on which the unit acts trivially is the second projection. -/
example (S : Scheme.{u}) (G : Type u) (E : Over S) [MonObj E] [ConnectedSpace E.left]
    (a : E ⊗ Scheme.constant S G ⟶ Scheme.constant S G)
    (hone : lift (toUnit _ ≫ MonObj.one) (𝟙 _) ≫ a = 𝟙 (Scheme.constant S G)) :
    a = snd E (Scheme.constant S G) :=
  Scheme.eq_snd_of_connectedSpace a hone

attribute [local instance] MonoidalCategory.selfLeftAction in
/-- A connected group scheme over a field acts trivially on a finite constant group scheme: on
points, `g • γ = γ`. -/
example (k : Type u) [Field k] (G : Type u) [Group G] [Finite G] (E : Over (Spec (.of k)))
    [GrpObj E] [ConnectedSpace E.left] [ModObj E (Scheme.constant (Spec (.of k)) G)]
    (T : Over (Spec (.of k))) (g : T ⟶ E) (γ : T ⟶ Scheme.constant (Spec (.of k)) G) :
    lift g γ ≫ (ModObj.smul (M := E) (X := Scheme.constant (Spec (.of k)) G) :
      E ⊗ Scheme.constant (Spec (.of k)) G ⟶ Scheme.constant (Spec (.of k)) G) = γ := by
  rw [Scheme.smul_eq_snd_of_connectedSpace, lift_snd]

end MathlibExtTest.AlgebraicGeometry.ConstantGroupSchemeAction
