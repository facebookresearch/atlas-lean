/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.Hastad.Pipeline
public import CSLibExt.Computability.Complexity.PolyTimeLib

/-!
# Håstad's reduction runs in polynomial time

For fixed parameters, the map from a bitstring to Håstad's MAX-3SAT instance is polynomial-time
computable, and so are encoding the instance as a bitstring and counting the clauses an
assignment satisfies.

Source: J. Håstad, "Some optimal inapproximability results", Journal of the ACM 48 (2001),
798-859, §5-6 (the reduction has polynomial size for fixed parameters).
-/

@[expose] public section

namespace Cslib.Complexity.Hastad

open MetaMathlibExt.ComplexityTheory
open MetaMathlibExt.Complexity.KeyTheorems.ThreeXorToExactThreeCNF

/-- **Håstad's instance is polynomial-time computable.** For fixed parameters `P`, the map
`x ↦ hastadInstance P x` is polynomial-time computable. -/
theorem isPolyTime_hastadInstance (P : Params) : IsPolyTime (hastadInstance P) := by
  sorry

/-- **Encoding an instance as a bitstring is polynomial-time computable.** -/
theorem isPolyTime_bitEncode_instance :
    IsPolyTime (fun I : List Bool × Cslib.Logic.LegacyPL.CNF =>
      (MetaMathlibExt.BitstringEncoding.bitEncode I : List Bool)) := by
  sorry

/-- **Counting satisfied clauses is polynomial-time computable.** -/
theorem isPolyTime_satisfiedCount :
    IsPolyTime (fun z : Cslib.Logic.LegacyPL.CNF × List Bool => satisfiedCount z.1 z.2) := by
  sorry

end Cslib.Complexity.Hastad
