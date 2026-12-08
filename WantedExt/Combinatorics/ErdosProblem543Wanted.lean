/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Erdős Problem 543
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Batteries.Util.ProofWanted

@[expose] public section

namespace MathlibExt.Combinatorics.ErdosProblem543Wanted

/-! Problem record from the UnsolvedMath dataset (ulamai/UnsolvedMath v1.8.0, record `EP-543`),
CC BY 4.0. -/


-- Every element of G is a sum of a subfamily of A (empty sum = 0 allowed)
/-- Every element of `G` is the sum of some subset of `A`, the empty sum `0` included. -/
def IsSubsetSumComplete {G : Type} [AddCommGroup G] (A : Finset G) : Prop :=
  ∀ g : G, ∃ S : Finset G, S ⊆ A ∧ S.sum id = g

-- Uniform distribution on k-element subsets: at least half are complete
/-- At least half of the `k`-element subsets of `G` satisfy `IsSubsetSumComplete`, so a uniformly
random `k`-subset is complete with probability at least `1/2`. Both counts are zero, and the
inequality holds vacuously, when `k` exceeds the order of `G`. -/
def HasRandomCoveringProperty {G : Type} [AddCommGroup G] [Fintype G] (k : ℕ) :
  Prop := by
  classical
  exact 2 * (((Finset.univ : Finset G).powersetCard k).filter (fun A => IsSubsetSumComplete (G
    := G) A)).card ≥
    ((Finset.univ : Finset G).powersetCard k).card

-- k is valid for N iff every abelian group of order N has the covering property with k
/-- Every finite abelian group `G : Type` of order `N` has `HasRandomCoveringProperty` for `k`. -/
def IsValidKForN (N k : ℕ) : Prop :=
  ∀ (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G], Fintype.card G = N →
    HasRandomCoveringProperty (G := G) k

-- minimal valid k, 0 as unreachable fallback (for N≥1 a valid k exists via k = N)
/-- The least `k` with `IsValidKForN N k`, or `0` if no such `k` exists. -/
@[nolint defsWithUnderscore] -- Preserve the source helper name during relocation.
noncomputable def f_erdos543 (N : ℕ) : ℕ :=
  letI := Classical.propDecidable (∃ k, IsValidKForN N k)
  if h : ∃ k, IsValidKForN N k then
    @Nat.find (fun k => IsValidKForN N k) (Classical.decPred _) h
  else 0

-- binary logarithm log₂ x = log x / log 2
/-- The base-2 logarithm, `Real.log x / Real.log 2`. -/
noncomputable def log2Real (x : ℝ) : ℝ :=
  Real.log x / Real.log 2

-- f(N) ≤ log₂ N + o(log log N) as N→∞  (eventual ε-quantifier form)
/-- For every `ε > 0`, eventually in `N`, `f_erdos543 N ≤ log₂ N + ε * log (log N)`. -/
def conjecture : Prop :=
  ∀ ε > (0 : ℝ), ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    (f_erdos543 N : ℝ) ≤ log2Real (N : ℝ) + ε * Real.log (Real.log (N : ℝ))

-- Carried source audit `UM-00002168-Q001` (see the Moved/ record).

/--
Claimed not to hold (unrefereed): Ma-Tang (arXiv:2602.05768v2, same f(N) definition: least k such that a uniformly
random k-subset of any abelian group of order N has full subset sums with probability >= 1/2)
prove f(p) >= log2 p + (1/(2 log 2) + o(1)) log log p for primes p. Taking eps = 1/(4 log 2)
contradicts the Lean claim f(N) <= log2 N + eps log log N for all large primes. The site and
database record it as disproved. This records external mathematics; no external Lean proof was
replayed or imported by this migration. Source: J. Ma, Q. Tang, An Erdos problem on random
subset sums in finite abelian groups, arXiv:2602.05768v2 (19 Mar 2026),
https://arxiv.org/abs/2602.05768v2; T. F. Bloom, Erdos Problem #543 (accessed 26 Nov 2026),
https://www.erdosproblems.com/543. Moved from `OpenConjectures/Combinatorics/ErdosProblem543`.
-/
public theorem_wanted conjecture_refuted : ¬ conjecture

end MathlibExt.Combinatorics.ErdosProblem543Wanted
