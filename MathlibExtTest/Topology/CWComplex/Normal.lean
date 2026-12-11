/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.CWComplex.Normal

/-!
# Tests for the normality of CW complexes
-/

@[expose] public section

open Set Topology

namespace MathlibExtTest.Topology.CWComplex.Normal

variable {X : Type*} [TopologicalSpace X] [T2Space X]

-- The instance is found for a CW complex in a Hausdorff space.
example {C : Set X} [CWComplex C] : NormalSpace C := inferInstance

-- Together with the Hausdorff property, a CW complex is a `T₄` space.
example {C : Set X} [CWComplex C] : T4Space C := inferInstance

-- Two disjoint closed subsets of a CW complex have disjoint open neighbourhoods.
example {C : Set X} [CWComplex C] {s t : Set C} (hs : IsClosed s) (ht : IsClosed t)
    (hst : Disjoint s t) : SeparatedNhds s t :=
  normal_separation hs ht hst

-- A subcomplex is again a CW complex, hence normal.
example {C : Set X} [CWComplex C] (E : CWComplex.Subcomplex C) :
    NormalSpace (E : Set X) := inferInstance

-- A space whose cells cover everything is normal.
example [CWComplex (univ : Set X)] : NormalSpace X := CWComplex.normalSpace_of_univ

-- A discrete space is a CW complex with only zero-cells.
example {Y : Type*} [TopologicalSpace Y] [DiscreteTopology Y] : NormalSpace Y :=
  CWComplex.normalSpace_of_univ

end MathlibExtTest.Topology.CWComplex.Normal
