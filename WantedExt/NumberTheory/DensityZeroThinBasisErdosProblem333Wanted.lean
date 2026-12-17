/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Thin bases for sets of density zero (Erdős Problem 333)

Erdős Problem 333: let `A ⊆ ℕ` have density zero. Is there `B` with `A ⊆ B + B` and `|B ∩ {1, …, N}|
= o(N^{1/2})`?
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Set.Card

@[expose] public section

namespace MathlibExt.NumberTheory.DensityZeroThinBasisErdosProblem333Wanted

/-!
Source: T. F. Bloom, Erdős Problems, Problem #333, https://www.erdosproblems.com/333 (status
DISPROVED (LEAN)). UnsolvedMath record UM-30006827 (`EP-333`), dataset ulamai/UnsolvedMath v1.8.0,
CC BY 4.0.

Density zero is natural density zero. `B ⊆ ℕ` may contain `0`: with `B` restricted to positive
integers, `A = {1}` (never in `B + B`) would be a trivial counterexample. Compared with the
formal-conjectures statement `ErdosProblems/333.lean` (identical statement; no code imported).
-/

open Filter Topology Asymptotics
open scoped Pointwise

/-- Erdős Problem 333: every `A ⊆ ℕ` of natural density zero satisfies `A ⊆ B + B` for some
`B ⊆ ℕ` with `|B ∩ {1, …, N}| = o(N^{1/2})`. -/
def densityZeroHasThinBasis : Prop :=
  ∀ A : Set ℕ, Tendsto (fun N : ℕ => ((A ∩ Set.Icc 1 N).ncard : ℝ) / N) atTop (𝓝 0) →
    ∃ B : Set ℕ, A ⊆ B + B ∧
      (fun N : ℕ => ((B ∩ Set.Icc 1 N).ncard : ℝ)) =o[atTop] fun N : ℕ => Real.sqrt N

/-- **Sets of density zero need not have thin bases.**

It is not the case that every set $A$ of natural numbers with $|A \cap \{1, \dots, N\}|/N \to 0$ as
$N \to \infty$ is contained in $B + B$ for some set $B$ of natural numbers with $|B \cap \{1, \dots,
N\}| = o(N^{1/2})$.

This refutes [Erdős Problem 333 (thin bases for sets of density
zero)](density-zero-has-thin-basis.md), the statement recorded as a proposition; the refutation
follows from Erdős and Newman (1977), Theorem 2 (p. 422), which states for finite sets that most
sets $A$ of type $(n, N)$ satisfy $m_A > \min(n/\log N, N^{1/2}/2)$, by the condensation process the
paper invokes for infinite sets (p. 420); that Theorem 2 implies a negative answer is observed in
Bloom, Erdős Problems #333 (as read on 28 November 2026). Here a set of type $(n, N)$ has $n$
elements, the largest being $N$, and $m_A$ is the minimum number of elements in a set $B$ with $A
\subseteq B + B$ (pp. 420–421).

Source: T. F. Bloom, Erdős Problems, Problem #333, https://www.erdosproblems.com/333.

Source: P. Erdős and D. J. Newman, Bases for sets of integers, J. Number Theory 9 (1977),
420–425. -/
public theorem_wanted densityZeroHasThinBasis_refuted : ¬ densityZeroHasThinBasis

end MathlibExt.NumberTheory.DensityZeroThinBasisErdosProblem333Wanted
