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

#check @cohomologicalDimension_eq_iSup_cohomologicalPDimension
#check @strictCohomologicalDimension_eq_iSup_strictCohomologicalPDimension
#check @cohomologicalDimension_eq_iSup_and_strictCohomologicalDimension_eq_iSup

-- For a compact, zero-dimensional `G`, a bound on every `cd_p G` bounds `cd G`.
example (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [ZeroDimensionalSpace G] (n : ℕ∞) (h : ∀ p : Nat.Primes, cohomologicalPDimension G p ≤ n) :
    cohomologicalDimension G ≤ n :=
  (cohomologicalDimension_eq_iSup_and_strictCohomologicalDimension_eq_iSup G).1.le.trans
    (iSup_le h)

-- The same for the strict dimensions.
example (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [ZeroDimensionalSpace G] (n : ℕ∞)
    (h : ∀ p : Nat.Primes, strictCohomologicalPDimension G p ≤ n) :
    strictCohomologicalDimension G ≤ n :=
  (cohomologicalDimension_eq_iSup_and_strictCohomologicalDimension_eq_iSup G).2.le.trans
    (iSup_le h)

-- Conversely, the supremum gives back `cd_p G ≤ cd G` for each prime `p`.
example (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [ZeroDimensionalSpace G] (p : Nat.Primes) :
    cohomologicalPDimension G p ≤ cohomologicalDimension G :=
  (cohomologicalDimension_eq_iSup_cohomologicalPDimension G).ge.trans' <|
    le_iSup (fun p : Nat.Primes ↦ cohomologicalPDimension G p) p
