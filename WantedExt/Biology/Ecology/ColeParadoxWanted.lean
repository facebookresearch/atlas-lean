/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Cole's paradox: an annual with `b + 1` offspring matches an immortal perennial with `b`

Cole (1954) compares two life histories under discrete annual breeding, maturity at age one,
and no mortality at any age. A semelparous annual leaving `B` offspring has growth factor
`λ = B`, so `r = ln B`. An immortal iteroparous perennial leaving `b` offspring every year
satisfies the discrete Euler–Lotka equation `∑_{x ≥ 1} b λ^{-x} = 1`, whose only positive
solution is `λ = b + 1`, so `r = ln (b + 1)` (Cole's eq. (23)). Hence the annual matches the
perennial exactly when `B = b + 1`: one extra offspring per year compensates for immortality.
Cole calls this setting biologically unattainable; with juvenile or adult mortality the
equivalence changes, which is outside Cole's statement.

Sources: L. C. Cole, "The population consequences of life history phenomena", Q. Rev. Biol.
29 (1954) 103–137, pp. 117–119, eqs. (21), (23), (24).
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Domains.Biology.Ecology.ColePerennialGrowth
public import Domains.Biology.Ecology.ColeParadox

@[expose] public section

namespace WantedExt.Biology.Ecology.ColeParadoxWanted


end WantedExt.Biology.Ecology.ColeParadoxWanted
