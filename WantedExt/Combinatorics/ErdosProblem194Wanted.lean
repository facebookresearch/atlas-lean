/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Erdős Problem 194
-/
module

public import MathlibExt.Combinatorics.AP.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Filter.Basic
public import Mathlib.Order.RelClasses
public import Batteries.Util.ProofWanted

@[expose] public section

open Filter

namespace MathlibExt.Combinatorics.ErdosProblem194Wanted

/-! Source record `FC-ErdosProblem194`, ported from FormalConjectures
`ErdosProblems/194.lean` (`theorem erdos_194`) and checked against
erdosproblems.com/194. `List.IsAPOfLength` is MathlibExt's;
`IsStrictTotalOrder` is Mathlib's. Status: resolved false
(Ardal–Brown–Jungić [ABJ11], even for `k = 3`). The historical positive
proposition is preserved as `conjecture`; the counterexample itself is
documented but is not formalized in this entry. -/

/-- Every real ordering contains a monotone `k`-term progression
(the historical question, disproved). -/
def conjecture : Prop :=
  ∀ k ≥ 3, ∀ r : ℝ → ℝ → Prop, IsStrictTotalOrder ℝ r →
    ∃ s : List ℝ, s.IsAPOfLength k ∧ (s.Pairwise r ∨ s.Pairwise (flip r))

/--
Resolved false: Ardal-Brown-Jungic prove that some linear ordering of R has no monotone 3-term
AP. They call such orderings chaotic: a+c=2b never has b strictly between a and c. The Lean
target says every strict total order on R contains, for every k>=3, a k-term AP list that is
r-chain-ordered or reverse-ordered. Their order at k=3 refutes it. A constant list (d=0) can
never be Pairwise for a strict order, so no degenerate witness exists. This records external
mathematics; no external Lean proof was replayed or imported by this migration. Source: H.
Ardal, T. C. Brown, V. Jungic, Chaotic orderings of the rationals and reals, Amer. Math. Monthly
118 (2011), no. 10, 921-925 (author PDF), DOI 10.4169/amer.math.monthly.118.10.921,
https://www.sfu.ca/~vjungic/tbrown/tom-3.pdf; Erdos Problems #194,
https://www.erdosproblems.com/194. Moved from `OpenConjectures/Combinatorics/ErdosProblem194`.
-/
public theorem_wanted conjecture_refuted : ¬ conjecture

end MathlibExt.Combinatorics.ErdosProblem194Wanted
