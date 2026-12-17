/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.RepresentationTheory.PermutationFinThree

/-!
# Concrete tests for the real three-coordinate permutation representation

The tests distinguish the coordinate action and the axis/plane coordinates on
nonconstant triples. The rational-field example checks that the reused
one-dimensional irreducibility result is no longer specific to complex scalars.
-/

@[expose] public section

namespace MathlibExtTest.RepresentationTheory.PermutationFinThree

open MathlibExt.RepresentationTheory.PermutationFinThree
open scoped Matrix

/-- A transposition exchanges the selected coordinates of a nonconstant triple. -/
example : permutationRepresentation (Equiv.swap (0 : Fin 3) 1) ![2, 5, 7] = ![5, 2, 7] := by
  rw [permutationRepresentation_apply]
  ext k
  fin_cases k <;> norm_num [Function.comp_def, Equiv.swap_apply_def]

/-- A nonconstant triple has mean one and standard coordinates `(3,0,-3)`. -/
example : axisStandardEquiv ![4, 1, -2] = (1, standardVector 3 0) := by
  apply Prod.ext
  · norm_num [axisStandardEquiv, coordinateMean, coordinateSum]
  · apply Subtype.ext
    ext k
    fin_cases k <;>
      norm_num [axisStandardEquiv, coordinateMean, coordinateSum,
        standardVector, standardCoordinatesEquiv]

/-- The one-dimensional criterion works over the rational field for any group. -/
example {G : Type*} [Group G] : (Representation.trivial ℚ G ℚ).IsIrreducible :=
  CharacterTheory.isIrreducible_of_finrank_eq_one _ (Module.finrank_self ℚ)

end MathlibExtTest.RepresentationTheory.PermutationFinThree

#print axioms CharacterTheory.isIrreducible_of_finrank_eq_one
#print axioms MathlibExt.RepresentationTheory.PermutationFinThree.permutationRepresentation
#print axioms MathlibExt.RepresentationTheory.PermutationFinThree.axisStandardEquiv_equivariant
#print axioms MathlibExt.RepresentationTheory.PermutationFinThree.standardSpace_finrank
#print axioms MathlibExt.RepresentationTheory.PermutationFinThree.standardRepresentation_irreducible
#print axioms MathlibExt.RepresentationTheory.PermutationFinThree.axisRepresentation_irreducible
