/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Batteries.Util.ProofWanted
public import Mathlib.RingTheory.Radical.Basic
public import MathlibExt.NumberTheory.ReducedResidueLongestAP
public import MathlibExt.NumberTheory.ReducedResiduePrimeBound
public import MathlibExt.NumberTheory.ReducedResidueAverage
public import MathlibExt.NumberTheory.ReducedResidueLongestAPAbsLeastAPLengthPrimeOfModFourEqOne
public import MathlibExt.NumberTheory.ReducedResidueLongestAPIsLeastLongestAPLengthPrimeOfModFourEqOne
public import MathlibExt.NumberTheory.ReducedResidueLongestAPLongestAPLengthMinOfNotSquarefreeOfNotIsPrimePow
public import MathlibExt.NumberTheory.ReducedResidueLongestAPIsLeastLongestAPLengthPrimePow
public import MathlibExt.NumberTheory.ReducedResidueLongestAPIsGreatestLongestAPLength
public import MathlibExt.NumberTheory.ReducedResidueEvenSquarefreeBounds
public import MathlibExt.NumberTheory.ReducedResidueCenteredNonSquarefree
public import MathlibExt.NumberTheory.ReducedResidueLongestAPAbsLeastAPLengthOddSquarefree

/-!
# Longest arithmetic progressions in the reduced residue systems `R_m(n)`

For integers `m` and `n > 1`, Phothila, Thoket and Kanasri study the reduced residue system
`R_m(n) = {a ∈ ℤ | m + 1 ≤ a ≤ m + n, gcd(a, n) = 1}` modulo `n`, the length `f_m(n)` of the
longest arithmetic progressions contained in it, the length `f_m(d, n)` of the longest ones
with common difference `d`, and `g(n) = f_{-⌈n/2⌉}(n)` for the system of absolute least
reduced residues. Throughout, `gpf(n)` is written `n.primeFactors.sup id` (the largest prime
factor of `n` for `n > 1`) and `rad(n)` is `UniqueFactorizationMonoid.radical n`.

The definitions, the squarefree fixed-difference bound, the formula for twice an odd prime, and
the absolute least residue formula and minimum for primes congruent to three modulo four are in
`MathlibExt.NumberTheory.ReducedResidueLongestAP`. The formula for `g(p)` for primes congruent
to one modulo four is in
`MathlibExt.NumberTheory.ReducedResidueLongestAPAbsLeastAPLengthPrimeOfModFourEqOne`. The
result `absLeastAPLength_odd_squarefree` for odd squarefree `n` is proved in
`MathlibExt.NumberTheory.ReducedResidueLongestAPAbsLeastAPLengthOddSquarefree`.

Source: Chaninat Phothila, Natthakan Thoket and Narakorn Rompurk Kanasri, *Length of the Longest
Arithmetic Progressions in a Certain Reduced Residue System*, INTEGERS 26 (2026), Article A6.
-/

namespace MetaMathlibExt

@[expose] public section

/-- **Longest progressions of absolute least residues: prime powers.** Let $p$ be a prime and
$r \ge 1$, with $r \ge 2$ when $p$ is odd. Then the length $g(p^r)$ of the longest arithmetic
progression in the absolute least reduced residue system modulo $p^r$ is $p^{r-1}$.

Source: Chaninat Phothila, Natthakan Thoket and Narakorn Rompurk Kanasri, *Length of the Longest
Arithmetic Progressions in a Certain Reduced Residue System*, INTEGERS 26 (2026), Article A6,
Theorem 1 (`integers-2026-A6-thm-1`). -/
public theorem_wanted absLeastAPLength_prime_pow {p r : ℕ} (hp : p.Prime) (hr : 1 ≤ r)
    (h : p = 2 ∨ 2 ≤ r) : absLeastAPLength (p ^ r) = p ^ (r - 1)


end

end MetaMathlibExt
