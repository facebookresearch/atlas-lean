/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RepresentationTheory.Homological.ContCohomology.CohomologicalDimension

open ContinuousCohomology

#check @cohomologicalDimension
#check @cohomologicalDimension_le_iff
#check @cohomologicalPDimension_le_cohomologicalDimension

-- The four invariants are ordered as `cd_p ≤ cd ≤ scd` and `cd_p ≤ scd_p ≤ scd`.
example (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (p : ℕ) :
    cohomologicalPDimension G p ≤ strictCohomologicalDimension G :=
  (cohomologicalPDimension_le_cohomologicalDimension G p).trans
    (cohomologicalDimension_le_strictCohomologicalDimension G)

example (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (p : ℕ) :
    cohomologicalPDimension G p ≤ strictCohomologicalDimension G :=
  (cohomologicalPDimension_le_strictCohomologicalPDimension G p).trans
    (strictCohomologicalPDimension_le_strictCohomologicalDimension G p)
