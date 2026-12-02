/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.AlgebraicTopology.Reedy.SimplexCategory

/-!
# The canonical epi--image--mono factorization of simplex maps

Mathlib supplies the simplex category's Reedy structure. This file gives its
explicit image factorization and identifies the entire record with Mathlib's
selected factor, retaining the middle simplex and both morphisms.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open CategoryTheory HomotopicalAlgebra MorphismProperty Limits

namespace SimplexCategory

/-- The complete original epi--image--mono factorization of a simplex map. -/
def reedyFactor {i j : SimplexCategory} (f : i ⟶ j) :
    (epimorphisms SimplexCategory).MapFactorizationData (monomorphisms SimplexCategory) f :=
  MorphismProperty.MapFactorizationData.mk (image f) (factorThruImage f) (image.ι f)
    (image.fac f) inferInstance inferInstance

/-- Every original complete epi--mono factor is the canonical native record. -/
theorem reedyFactor_unique {i j : SimplexCategory} (f : i ⟶ j)
    (a : (epimorphisms SimplexCategory).MapFactorizationData (monomorphisms SimplexCategory) f) :
    a = reedyFactor f := by
  exact Subsingleton.elim _ _

/-- The original image factor is exactly Mathlib's selected native factor, including both maps. -/
theorem reedyFactor_eq_canonical {i j : SimplexCategory} (f : i ⟶ j) :
    reedyFactor f = reedyStructure.mapFactorizationData f :=
  (reedyFactor_unique f _).symm

end SimplexCategory
