/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicTopology.SimplicialSet.NativeRealizationDiagonalIso

/-!
# Test the native comparison on generators in distinct diagram degrees

The actual two coend relations reduce two arbitrary original weights to the identity at the
same evaluation degree. No diagonal coincidence of the two original diagram degrees is assumed.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

universe w

open CategoryTheory Opposite MonoidalCategory
open SSet.RealizationDiagonalGenerators
open scoped Simplicial

namespace NativeRealizationPairTest

/-- Even in original degrees 1 and 2 the actual coends have the same diagonal lift at degree 0. -/
theorem lift_nonmatching_degrees (X Y : SimplicialObject SSet.{w})
    (u : ⦋0⦌ ⟶ ⦋1⦌) (v : ⦋0⦌ ⟶ ⦋2⦌)
    (x : (X.obj (op ⦋1⦌)).obj (op ⦋0⦌)) (y : (Y.obj (op ⦋2⦌)).obj (op ⦋0⦌)) :
    (comparison X Y).app (op ⦋0⦌)
        (generator (X ⊗ Y) (𝟙 ⦋0⦌)
          ⟨(X.map u.op).app (op ⦋0⦌) x, (Y.map v.op).app (op ⦋0⦌) y⟩) =
      ⟨generator X u x, generator Y v y⟩ :=
  comparison_lifts_generator_pair X Y u v x y

/-- The inverse recovers the lift on those same distinct-degree original generators. -/
theorem inverse_nonmatching_degrees (X Y : SimplicialObject SSet.{w})
    (u : ⦋0⦌ ⟶ ⦋1⦌) (v : ⦋0⦌ ⟶ ⦋2⦌)
    (x : (X.obj (op ⦋1⦌)).obj (op ⦋0⦌)) (y : (Y.obj (op ⦋2⦌)).obj (op ⦋0⦌)) :
    (comparisonIso X Y).inv.app (op ⦋0⦌) ⟨generator X u x, generator Y v y⟩ =
      generator (X ⊗ Y) (𝟙 ⦋0⦌)
        ⟨(X.map u.op).app (op ⦋0⦌) x, (Y.map v.op).app (op ⦋0⦌) y⟩ :=
  inverse_generator_pair X Y u v x y

example (X Y : SimplicialObject SSet.{w}) :
    comparison X Y ≫ (comparisonIso X Y).inv = 𝟙 _ ∧
      (comparisonIso X Y).inv ≫ comparison X Y = 𝟙 _ := by
  rw [comparison_eq_iso_hom, Iso.hom_inv_id, Iso.inv_hom_id]
  exact ⟨rfl, rfl⟩

end NativeRealizationPairTest
