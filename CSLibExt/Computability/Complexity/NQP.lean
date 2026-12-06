/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Classes

/-!
# Nondeterministic quasi-polynomial time

For `k ≥ 1`, `NTIME[2 ^ (log^k n)]` is the class of languages decided by nondeterministic
multi-tape Turing machines in time `2 ^ (C * (log^k n))` for some constant `C ≥ 1`, and `NQP`
is the union of these classes over all `k ≥ 1`, that is, `NTIME[n ^ (log n)^{O(1)}]`. The bound
is stated with `Nat.log 2` for the binary logarithm. The repository's `NTIME` only allows an
outer linear slack `c₁ * t n + c₂` on the time bound, which cannot absorb the inner
multiplicative constant `C`: at `k = 1` and `n = 2 ^ m`, time `2 ^ (2 * m)` exceeds
`c₁ * 2 ^ m + c₂` by the unbounded factor `2 ^ m` (up to the constant `c₁`). Hence the
fixed-`k` class carries an explicit existential positive `C` inside the exponent.

Source: C. Murray and R. Williams, "Circuit lower bounds for nondeterministic quasi-polytime:
an easy witness lemma for NP and NQP", Proceedings of the 50th Annual ACM Symposium on Theory of
Computing (STOC 2018); SIAM Journal on Computing 49 (2020); the abstract and the opening of
Section 1 define `NQP = NTIME[n ^ (log n)^{O(1)}]`.
-/

@[expose] public section

namespace Cslib.Complexity.Classes

open MetaMathlibExt.ComplexityTheory

/-- **Nondeterministic quasi-polynomial time (NQP).** `NQP` is the union, over all `k ≥ 1`, of
`NTIME[2 ^ (log^k n)]`: the decision problems `L` whose language is decided by a
nondeterministic multi-tape Turing machine in time `2 ^ (C * (log^k n))` for some constant
`C ≥ 1`, with `log` the binary logarithm.

Source: C. Murray and R. Williams, "Circuit lower bounds for nondeterministic quasi-polytime:
an easy witness lemma for NP and NQP", STOC 2018 and SIAM Journal on Computing 49 (2020), the
abstract and Section 1. -/
def NQP : DecisionComplexityClass :=
  {L | ∃ k, 1 ≤ k ∧ ∃ C, 0 < C ∧
    langOf L ∈ NTIME (fun n => 2 ^ (C * ((Nat.log 2 n) ^ k)))}

end Cslib.Complexity.Classes
