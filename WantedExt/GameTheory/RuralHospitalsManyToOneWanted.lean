/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.GameTheory.Matching.CollegeAdmissions
public import MathlibExt.GameTheory.Matching.ResidentDeferredAcceptance

@[expose] public section

namespace WantedExt.GameTheory

open MathlibExt.GameTheory.Matching.RuralHospitals
open MathlibExt.GameTheory.Matching.CollegeAdmissions

/-- **Roth's rural hospitals theorem**, for many-to-one Hospitals–Residents markets. Residents
are `S`, hospitals `C`, quotas `q`; a stable assignment is
`MathlibExt.GameTheory.Matching.CollegeAdmissions.IsStable`, which is the page's notion of
stability for these markets. Across any two stable assignments:

* the same residents are matched — a resident matched under one is matched under the other;
* every hospital is assigned the same number of residents;
* every hospital that does not fill its quota is assigned exactly the same set of residents.

The third conclusion is stated from an under-subscribed hospital in the first assignment; by
the second conclusion such a hospital is under-subscribed in both, so the statement is
symmetric in the two assignments.

The page's first sentence, that resident-proposing deferred acceptance produces a stable
matching every resident weakly prefers to any other stable matching, is already in the
library: `MathlibExt.GameTheory.Matching.CollegeAdmissions.residentDA_stable` and
`residentDA_optimal`, with the matching itself `residentDA`. This statement is the invariance
across stable matchings, which those two do not give.

Source: [A. E. Roth, *On the Allocation of Residents to Rural Hospitals: A General Property of
Two-Sided Matching Markets* (Theorems 1 and 2)][roth1986rural]; the same result is Theorem 5.12
of A. E. Roth and M. A. O. Sotomayor, *Two-Sided Matching: A Study in Game-Theoretic Modeling
and Analysis*, Cambridge University Press (1990). -/
theorem_wanted rural_hospitals {S C : Type*} [Fintype S] [Finite C] {q : C → ℕ}
    (sp : MPrefsSingle S C) (cp : WPrefsSingle S C)
    (a b : Assignment S C q) (ha : IsStable sp cp a) (hb : IsStable sp cp b) :
    (∀ s : S, (a.assign s).isSome = (b.assign s).isSome) ∧
      (∀ c : C, (roster a.assign c).card = (roster b.assign c).card) ∧
      ∀ c : C, (roster a.assign c).card < q c → roster a.assign c = roster b.assign c

end WantedExt.GameTheory
