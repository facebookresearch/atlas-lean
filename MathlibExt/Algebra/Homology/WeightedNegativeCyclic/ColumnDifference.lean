/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.WeightedNegativeCyclic.ColumnLimit
public import MathlibExt.Algebra.Homology.SequentialMilnorSplit

/-!
# The actual negative-column product difference is epic

The finite-column bonding maps have explicit sections on degree modules.
The public recursive difference theorem uses those sections to prove that
the tower's standard product difference is epic. No chain-map section and
no splitting of the homology tower is asserted.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite
open MathlibExt.Algebra.Homology.GradedMixedCochainModels

universe u

namespace MathlibExt.Algebra.Homology.WeightedNegativeCyclic.ColumnDifference

variable {R : Type u} [CommRing R] {G : GradedMixed R} {p : ℤ}
  (M : NegativeCyclicModel G p)

/-- The actual zero-extension sections of adjacent finite-column degree modules. -/
def degreeSections : SequentialDegreeSections (ColumnTower.tower M) :=
  fun n k => FiniteColumns.extendFinite G p n (Nat.le_succ k)

/-- Their composite with the original bonding map is identity in each degree. -/
@[reassoc]
theorem degreeSections_bonding (n : ℤ) (k : ℕ) :
    degreeSections M n k ≫
        ((ColumnTower.tower M).map (homOfLE (Nat.le_succ k)).op).f n = 𝟙 _ :=
  FiniteColumns.extendFinite_cut G p n (Nat.le_succ k)

/-- The standard difference of the actual cochain truncation tower is epic. -/
instance difference_epi : Epi (sequentialDifference (ColumnTower.tower M)) :=
  epi_sequentialDifference_of_degree_sections (ColumnTower.tower M)
    (degreeSections M) (degreeSections_bonding M)

end MathlibExt.Algebra.Homology.WeightedNegativeCyclic.ColumnDifference
