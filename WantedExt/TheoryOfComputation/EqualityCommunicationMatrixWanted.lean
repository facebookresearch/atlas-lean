/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Computability.CommunicationComplexity.Deterministic

@[expose] public section

namespace MathlibExt.Computability.CommunicationComplexity

open Protocol

/-- **Communication matrix of equality is the identity matrix.** For every `n` and every field
`K`, the communication matrix `commMatrix K (eqFn n)` of the `n`-bit equality function over `K`
is the identity matrix on `{0, 1}ⁿ` (the `2 ^ n × 2 ^ n` identity matrix `I_{2 ^ n}`), and hence
has rank `2 ^ n` (E. Kushilevitz and N. Nisan, *Communication Complexity*, Cambridge University
Press, 1997, Section 1.4; A. Rao and A. Yehudayoff, *Communication Complexity and
Applications*, Cambridge University Press, 2020, Chapter 2). -/
public theorem_wanted commMatrix_eqFn (n : ℕ) (K : Type*) [Field K] :
    commMatrix K (eqFn n) = 1 ∧ (commMatrix K (eqFn n)).rank = 2 ^ n

end MathlibExt.Computability.CommunicationComplexity
