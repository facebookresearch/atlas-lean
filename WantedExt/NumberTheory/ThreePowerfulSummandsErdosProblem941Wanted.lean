/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Sums of at most three powerful numbers (Erdős Problem 941)

Erdős Problem 941: are all large integers the sum of at most three powerful numbers (i.e. if `p ∣ n`
then `p² ∣ n`)?
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Order.Filter.AtTopBot.Defs
public import MathlibExt.NumberTheory.KFull

@[expose] public section

namespace MathlibExt.NumberTheory.ThreePowerfulSummandsErdosProblem941Wanted

/-!
Source: T. F. Bloom, Erdős Problems, Problem #941, https://www.erdosproblems.com/941 (status
PROVED). UnsolvedMath record UM-30007096 (`EP-941`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

Powerful numbers are MathlibExt's `Nat.IsKFull 2`: positive integers `m` with `p² ∣ m` for every
prime `p ∣ m` (so `1` is powerful). 'At most three' is a list of at most three powerful summands.
formal-conjectures has no statement of this problem.
-/

/-- Erdős Problem 941: every sufficiently large integer is the sum of at most three powerful
numbers (`Nat.IsKFull 2`, MathlibExt: `m ≥ 1` with `p² ∣ m` for every prime `p ∣ m`; `1` is
powerful). -/
def sumOfAtMostThreePowerful : Prop :=
  ∀ᶠ n : ℕ in Filter.atTop, ∃ s : List ℕ, s.length ≤ 3 ∧ (∀ x ∈ s, Nat.IsKFull 2 x) ∧ s.sum = n

/--
**Large integers are sums of three powerful numbers.**
Every sufficiently large integer is the sum of at most three powerful numbers, a positive integer
$m$ being powerful when $p^2 \mid m$ for every prime $p \mid m$.

It asserts the proposition [Erdős Problem 941 (sums of at most three powerful
numbers)](sum-of-at-most-three-powerful.md).

Sources:
- T. F. Bloom, Erdős Problems, Problem #941, https://www.erdosproblems.com/941 (page read 11
  December 2026, in a stored copy of 28 November 2026; records: "This was given in 1986 in the
  Oberwolfach problem book as a problem of Erdős and Ivić. It was proved by Heath-Brown [He88].").
- D. R. Heath-Brown, Ternary quadratic forms and sums of three square-full numbers (1988), 137–163.
-/
public theorem_wanted sumOfAtMostThreePowerful_holds : sumOfAtMostThreePowerful

end MathlibExt.NumberTheory.ThreePowerfulSummandsErdosProblem941Wanted
