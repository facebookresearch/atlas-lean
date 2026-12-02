/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Nondeterministic quasi-polynomial time

Source:
C. Murray and R. Williams, "Circuit lower bounds for nondeterministic
quasi-polytime: an easy witness lemma for NP and NQP", Proceedings of the
50th Annual ACM Symposium on Theory of Computing (STOC 2018);
SIAM Journal on Computing 49 (2020).
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Computability.Complexity
public import MathlibExt.Computability.BinaryNatEncoding
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.Complexity.Classes


@[expose] public section

namespace Cslib.NQPWanted

open Cslib.Complexity.Classes
open MetaMathlibExt.ComplexityTheory

/-!
# Nondeterministic quasi-polynomial time

For `k ≥ 1`, `NTIME[2 ^ (log^k n)]` is the class of languages decided by
nondeterministic multi-tape Turing machines in time `2 ^ (C * (log^k n))`
for some constant `C ≥ 1`, and `NQP` is the union of these classes over all
`k ≥ 1`. The bound is stated with `Nat.log 2` for the binary logarithm.
The repository's `NTIME` only allows an outer linear slack
`c₁ * t n + c₂` on the time bound, which cannot absorb the inner
multiplicative constant `C`: at `k = 1` and `n = 2 ^ m`, time
`2 ^ (2 * m)` exceeds `c₁ * 2 ^ m + c₂` by the unbounded factor `2 ^ m`
(up to the constant `c₁`). Hence the fixed-`k` class carries an explicit
existential positive `C` inside the exponent.
-/

/-- **Nondeterministic quasi-polynomial time (NQP).** `NQP` is the union,
over all `k ≥ 1`, of `NTIME[2 ^ (log^k n)]`: the decision problems `L`
whose language is decided by a nondeterministic multi-tape Turing machine
in time `2 ^ (C * (log^k n))` for some constant `C ≥ 1`.

Source: C. Murray and R. Williams, "Circuit lower bounds for
nondeterministic quasi-polytime: an easy witness lemma for NP and NQP",
Proceedings of the 50th Annual ACM Symposium on Theory of Computing
(STOC 2018); SIAM Journal on Computing 49 (2020). -/
def NQP : DecisionComplexityClass :=
  {L | ∃ k, 1 ≤ k ∧ ∃ C, 0 < C ∧
    langOf L ∈ NTIME (fun n => 2 ^ (C * ((Nat.log 2 n) ^ k)))}

/-- **NP ⊆ NQP ⊆ NEXP, and both inclusions are strict.** Nondeterministic
quasi-polynomial time sits strictly between NP and NEXP; both separations
follow from the nondeterministic time hierarchy theorem
(`MetaMathlibExt.Complexity.KeyTheorems.NondetTimeHierarchy.nondet_time_hierarchy`).

Source: C. Murray and R. Williams, "Circuit lower bounds for
nondeterministic quasi-polytime: an easy witness lemma for NP and NQP",
Proceedings of the 50th Annual ACM Symposium on Theory of Computing
(STOC 2018); SIAM Journal on Computing 49 (2020). -/
public theorem_wanted nqp_strict_sandwich :
    NP ⊆ NQP ∧
      NQP ⊆ NEXP ∧
      (∃ L, L ∈ NQP ∧ L ∉ NP) ∧
      ∃ L, L ∈ NEXP ∧ L ∉ NQP

end Cslib.NQPWanted
