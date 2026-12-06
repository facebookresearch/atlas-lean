/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import MathlibExt.NumberTheory.LucasnomialSum
public import MathlibExt.NumberTheory.LucasSequence
public import MathlibExt.NumberTheory.LucasTetrahedralRecurrence
public import MathlibExt.NumberTheory.PellNumberSequence
public import MathlibExt.NumberTheory.LucasPolytopicNumberHasSumInvLucasBracketMulSucc
public import MathlibExt.NumberTheory.LucasPolytopicNumberEvenLambertSeries
public import MathlibExt.NumberTheory.LucasPolytopicNumberDerivative
public import MathlibExt.NumberTheory.LucasTriangularSquareDifference

/-!
# Simplicial `d`-polytopic numbers on Lucas sequences

Statements from Ronald Orozco López, *Simplicial d-Polytopic Numbers Defined on Lucas
Sequences*, Journal of Integer Sequences 28 (2025), Article 25.5.6 (arXiv `2501.11490`).

The bracket `{n}_{s,t}` is `lucasBracket P n` and the fibonomial `[n, k]_{s,t}` is
`lucasnomial P n k` from `MathlibExt.NumberTheory.LucasPolytopicNumber`. The constants
`φ_{s,t}`, `φ'_{s,t}` are the two roots of `x ^ 2 - s x - t`; in the polynomial identities
they are any real pair with `φ + φ' = s` and `φ φ' = -t` (each identity was checked for both
orderings), and in the series identity they are the paper's
`φ = (s + √(s ^ 2 + 4 t)) / 2`, `φ' = (s - √(s ^ 2 + 4 t)) / 2`. The series identity
`hasSum_inv_lucasBracket_mul_succ` is proved in
`MathlibExt.NumberTheory.LucasPolytopicNumberHasSumInvLucasBracketMulSucc`. The paper's `q` is
`φ' / φ` (stated in the proof of Theorem 13), so
`(φ^d x; q)_{d+1} = ∏_{k ≤ d} (1 - φ^{d-k} φ'^k x)`.
-/

namespace MetaMathlibExt

@[expose] public section

end

end MetaMathlibExt
