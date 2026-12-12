/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.Hastad.CSPGame
public import CSLibExt.Complexity.Hastad.LongCodeTest
public import CSLibExt.Complexity.Hastad.ParallelRepetition
public import CSLibExt.Complexity.Hastad.Max3SATValue
public import CSLibExt.Computability.Complexity.Karp.ColorComplete

/-!
# The MAX-3SAT gap of Håstad's reduction

For every `ε > 0` some parameters make Håstad's instance of a 3-colorable graph have optimum at
least `c_Y` times its number of clauses, and the instance of any other bitstring optimum at most
`c_N` times its number of clauses, with `c_N < (7/8 + ε) c_Y`. On these instances the MAX-3SAT
value of an assignment is its number of satisfied clauses.

Source: J. Håstad, "Some optimal inapproximability results", Journal of the ACM 48 (2001),
798-859, Theorem 6.5.
-/

@[expose] public section

namespace Cslib.Complexity.Hastad

open MetaMathlibExt.Complexity.KeyTheorems.Hastad
open MetaMathlibExt.Complexity.KeyTheorems.ThreeXorToExactThreeCNF
open Cslib.Complexity.Karp

/-- **The gap of Håstad's reduction.** For every rational `ε > 0` there are parameters `P` and
rationals `0 ≤ c_N < (7/8 + ε) c_Y` such that for every bitstring `x`, with `(u, φ)` the instance
`hastadInstance P x` and `y` its encoding: `φ` has a clause; the MAX-3SAT value of every
assignment on `y` is its number of satisfied clauses of `φ`; if `x` encodes a 3-colorable graph the
optimum of `y` is at least `c_Y |φ|`; otherwise it is at most `c_N |φ|`.

Source: J. Håstad, "Some optimal inapproximability results", Journal of the ACM 48 (2001),
798-859, Theorem 6.5. -/
theorem hastad_gap (ε : ℚ) (hε : 0 < ε) :
    ∃ P : Params, ∃ cY cN : ℚ, 0 ≤ cN ∧ cN < (7 / 8 + ε) * cY ∧ ∀ x : List Bool,
      0 < (hastadInstance P x).2.length ∧
      (∀ a : List Bool, hastadVal (MetaMathlibExt.BitstringEncoding.bitEncode
          (hastadInstance P x)) a = satisfiedCount (hastadInstance P x).2 a) ∧
      (col3Dec x = true → cY * (hastadInstance P x).2.length ≤
          hastadOpt (MetaMathlibExt.BitstringEncoding.bitEncode (hastadInstance P x))) ∧
      (col3Dec x = false →
          hastadOpt (MetaMathlibExt.BitstringEncoding.bitEncode (hastadInstance P x)) ≤
            cN * (hastadInstance P x).2.length) := by
  sorry

end Cslib.Complexity.Hastad
