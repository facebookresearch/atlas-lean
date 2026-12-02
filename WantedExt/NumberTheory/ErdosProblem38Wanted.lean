/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Erdős Problem 38
-/
module

public import MathlibExt.Combinatorics.Additive.Basis
public import Mathlib.Combinatorics.Schnirelmann
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Filter.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Batteries.Util.ProofWanted

@[expose] public section

open Set
open scoped Pointwise

namespace MathlibExt.NumberTheory.ErdosProblem38Wanted

/-! Source record `FC-ErdosProblem38`, ported from FormalConjectures
`ErdosProblems/38.lean` (`theorem erdos_38`) and checked against
erdosproblems.com/38. `IsWeakAddBasis` is MathlibExt's (ported from FC's
`FormalConjecturesForMathlib`, additive version written directly);
`schnirelmannDensity` is Mathlib's. The `answer(True)` wrapper is elaborated
to a direct proposition. Status: claimed to hold (unrefereed) (sparse random set; see the
forum proof linked in the FC file). -/

open Classical in
/-- A non-basis whose single-point augmentations all boost interval counts. -/
def conjecture : Prop :=
  ∃ B : Set ℕ, ¬ B.IsWeakAddBasis ∧ ∃ f : ℝ → ℝ, (∀ α, 0 < α → α < 1 → f α > 0) ∧
    ∀ (A : Set ℕ) (N : ℕ),
      let α := schnirelmannDensity A
      ∃ b ∈ B, (Ioc 0 N ∩ (A ∪ (A + {b}))).ncard ≥ (α + f α) * N

/--
Claimed to hold (unrefereed): The is claimed to hold polarity is supported. The constructed B has O((log x)^6) counting, so
it is not a weak basis of any order (Lean ¬IsWeakAddBasis); the quantifier order (f before A, N;
every N) matches; alpha ∈ {0,1} is satisfied by choosing f = 0 there. Scope limitation: Lean
uses ¬IsWeakAddBasis (fails as soon as some natural is not a sum of at most n elements), which
is strictly weaker than the source's 'not an additive basis' (the write-up defines an asymptotic
basis: every sufficiently large integer in hB). So the Lean existential admits sets such as B =
ℕ \ {1} and may be easier than the source. The source-faithful non-basis condition would use
¬B.IsAsymptoticAddBasis; the registered weaker proposition is retained rather than silently
repaired. This records external mathematics; no external Lean proof was replayed or imported by
this migration. Source: Erdős Problems #38, https://www.erdosproblems.com/38; Erdős Problems #38
discussion thread, https://www.erdosproblems.com/forum/thread/38; A resolution of Erdős Problem
38 (38.pdf, commit bcb7d91),
https://github.com/spicylemonade/erdos-38/blob/bcb7d915ebdde042e443760d1b26c1f9fdb24a45/38.pdf.
Moved from `OpenConjectures/NumberTheory/ErdosProblem38`.
-/
public theorem_wanted conjecture_holds : conjecture

end MathlibExt.NumberTheory.ErdosProblem38Wanted
