/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Complexity.Classes
public import Mathlib.Data.Nat.Prime.Defs

/-!
# Razborov–Smolensky: MOD_p is not in ACC0(q)

`modDec_notMem_ac0Mod` states that for distinct primes `p` and `q`, the language `modDec p`
(`MOD_p`, true when the number of true entries is not divisible by `p`) is not in `AC0Mod q`, the
class `ACC0(q) = AC0[q]` of polynomial-size, constant-depth circuit families with mod gates of
modulus `q`. Its case `p = 2`, `q = 3` is
`MetaMathlibExt.Complexity.KeyTheorems.Smolensky.smolensky`.

In the library's circuit model a mod gate of positive modulus `m` is true when the number of its
true inputs is divisible by `m`: it computes the negation of `MOD_m`.
-/

@[expose] public section

namespace Cslib.Complexity.Classes

/-- **Razborov–Smolensky: $\mathrm{MOD}_p$ is not in $\mathsf{ACC}^0(q)$.** For distinct primes
$p$ and $q$, the decision problem $\mathrm{MOD}_p$, which accepts a bitstring exactly when the
number of its true entries is not divisible by $p$, is not in
$\mathsf{ACC}^0(q) = \mathsf{AC}^0[q]$ (`AC0Mod q`). That is, there are no depth bound $d$,
polynomial $P$ with natural-number coefficients and family $(C_n)$ of well-formed flat Boolean
circuits, $C_n$ on $n$ inputs, built from input, constant and NOT gates, unbounded fan-in AND and
OR gates and mod gates of modulus $q$, such that for every $n$, $C_n$ has at most $P(n)$ gates and
depth at most $d$, and for every bitstring $x$ of length $n$, $\mathrm{MOD}_p(x)$ is true if and
only if $C_n$ has a last gate and its value on $x$ is true. The family need not be uniform. A mod
gate of modulus $q$ is true exactly when the number of its true inputs, counted with multiplicity,
is divisible by $q$.

Its case $p = 2$, $q = 3$ is `MetaMathlibExt.Complexity.KeyTheorems.Smolensky.smolensky`, as
$\mathrm{MOD}_2$ is the parity language (`modDec_two`).

Source: S. Arora and B. Barak, *Computational Complexity: A Modern Approach*, web draft of
2007-01-08, Section 13.2: Theorem 13.5 and its proof for parity versus $\mathsf{ACC}^0(3)$
(Steps 1 and 2). -/
public theorem_wanted modDec_notMem_ac0Mod {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) : modDec p ∉ AC0Mod q

end Cslib.Complexity.Classes
