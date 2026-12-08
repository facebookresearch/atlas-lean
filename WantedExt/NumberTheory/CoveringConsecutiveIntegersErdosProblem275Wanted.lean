/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Covering `2^r` consecutive integers (Erdős Problem 275)

Erdős Problem 275: if a finite system of `r` congruences `a_i (mod n_i)` (the `n_i` not necessarily
distinct) covers `2^r` consecutive integers, then it covers all integers.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.Int.ModEq
public import MathlibExt.NumberTheory.CoveringSystem.ConsecutiveIntegers

@[expose] public section

namespace MathlibExt.NumberTheory.CoveringConsecutiveIntegersErdosProblem275Wanted

/-!
Source: T. F. Bloom, Erdős Problems, Problem #275, https://www.erdosproblems.com/275 (status PROVED
(LEAN)). UnsolvedMath record UM-30006801 (`EP-275`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

The moduli are positive integers (a congruence modulo `0` is not a congruence class).
formal-conjectures `ErdosProblems/275.lean` omits positivity, a stronger form; this module keeps the
hypothesis of the source (no code imported).
-/

end MathlibExt.NumberTheory.CoveringConsecutiveIntegersErdosProblem275Wanted
