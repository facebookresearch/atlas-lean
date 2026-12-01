/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Further extensions of Sury's identity

Statements from Gregory Dresden and Xiaoya Gao, "Further Extensions
of Sury's Identity", *Journal of Integer Sequences* 29 (2026),
Article 26.3.2
(<https://cs.uwaterloo.ca/journals/JIS/VOL29/Dresden/dresden34.html>).

The generic sequences are taken over `ℚ`.  In Theorem 2 the paper
allows a negative offset `k`; the negative terms are the ones obtained
by running the recurrence backward, which uses `c₂ ≠ 0`.  We encode
that extension directly by requiring the recurrence at every integer
index.

For the Fibonacci and Lucas specializations, `j`-step means the
subsequence of terms with indices `j*n`, and offset `k` means indices
`j*n + k`.  Fibonacci values use Mathlib's signed `Int.fib`, cast to
`ℚ`; its negative-index convention is the standard one used in the
paper.  The Lucas extension uses `L_{-m} = (-1)^m * L_m`.
Signed values are needed for the `n = 0` case of Theorem 3 and for
negative offsets in Theorem 5 (`lucas_step_offset_sury_fib_sum`, now proved in
`MathlibExt.NumberTheory.Recurrences.SuryIdentityExtensionsLucasStepOffsetSuryFibSum`).
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.NumberTheory.Recurrences.FibonacciStepSuryIdentity
public import MathlibExt.NumberTheory.Recurrences.SuryIdentityExtensions
public import MathlibExt.NumberTheory.Recurrences.SuryIdentityExtensionsFibStepOffsetSurySum
public import MathlibExt.NumberTheory.Recurrences.SuryIdentityExtensionsLucasStepOffsetSuryFibSum

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.NumberTheory.Recurrences.SuryIdentityExtensionsWanted

end MathlibExt.NumberTheory.Recurrences.SuryIdentityExtensionsWanted
