/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Arndt and De Morgan compositions

Statements from Brian Hopkins and Aram Tangboonduangjit, *Arndt and De Morgan Compositions*,
INTEGERS 26 (2026), Article A64.

The permutations `U` and `V` act on Mathlib's `Composition n`; the counts are over tuples of
positive integers, as in `kArndtCompositionCount`. The number `a(n, k)` of generalized Arndt
compositions of `n` (pairwise condition `c_{2i-1} > c_{2i} + k`) is `kArndtTotalCount k n`, the
sum over the number of parts of `kArndtCompositionCount k n m`
(`MathlibExt/Combinatorics/Enumerative/KArndtRecurrence.lean`).
`c^{2k}_o(n)` and `c^{2k+1}_e(n)` are `oddOrSmallEvenCompositionCount k n` and
`evenOrSmallOddCompositionCount k n`. The permutations `U` and `V` of the paper act on the list of
parts pair by pair; a final unpaired part `c` is the pair `(c, 0)` and maps to `c` parts `1`.
The map `arndtU`, its values and the theorem that it permutes compositions are in
`MathlibExt/Combinatorics/Enumerative/ArndtU.lean`; the same for `arndtV` is in
`MathlibExt/Combinatorics/Enumerative/ArndtV.lean`.
-/
module

import Batteries.Util.ProofWanted
public import MathlibExt.Combinatorics.Enumerative.ArndtU
public import MathlibExt.Combinatorics.Enumerative.ArndtUFixed
public import MathlibExt.Combinatorics.Enumerative.ArndtVFixed
public import MathlibExt.Combinatorics.Enumerative.ParityRestrictedCompositions
public import MathlibExt.Combinatorics.Enumerative.ArndtOddCompositions
public import MathlibExt.NumberTheory.PadovanSequence
public import WantedExt.Combinatorics.Enumerative.ArndtCompositionsGeneratingFunctionsWanted

namespace MetaMathlibExt

@[expose] public section

/-- **Compositions of $5$ into even or small odd parts.** $c^1_e(5) = 10$ and $c^3_e(5) = 15$,
where $c^{2k+1}_e(n)$ is the number of compositions of $n$ in which every part is even or at
most $2k + 1$.

Source: Brian Hopkins and Aram Tangboonduangjit, *Arndt and De Morgan Compositions*, INTEGERS 26
(2026), Article A64, Table 6 and the discussion after Theorem 6. -/
theorem evenOrSmallOddCompositionCount_five :
    evenOrSmallOddCompositionCount 0 5 = 10 ∧ evenOrSmallOddCompositionCount 1 5 = 15 := by
  decide

end

end MetaMathlibExt
