/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Phylogenetics.MLSupertreeConvergence
public import Domains.Biology.Phylogenetics.WeightedSplitRestriction

/-!
# Maximum likelihood supertree rate for at least four taxa

The target uses the pendant-inclusive BHV metric on compatible split lengths, not the distance
between combinatorial topologies. Restriction suppresses degree-two vertices by summing lengths.
Each locus has its own reference measure and density. No consistency of these models under
restriction from a larger leaf set to a smaller one is assumed.

Sources: V. Dinh and L. S. T. Ho, *Convergence of maximum likelihood supertree reconstruction*,
AIMS Mathematics 6 (2021), 8854–8867, doi:10.3934/math.2021513, §§2–3, Theorem 1.
-/

@[expose] public section

namespace Phylogenetics.Supertree

open MeasureTheory InformationTheory
open scoped ENNReal

/-- The closed tree space with every branch length bounded above by `g`.
Hypotheses: finitely many decidable leaf labels. The bound is positive in the rate theorem.
Sources: Dinh and Ho (2021), doi:10.3934/math.2021513, §2, bounded tree space. -/
abbrev BoundedTree (X : Type) [Fintype X] [DecidableEq X] (g : ℝ) :=
  {T : SplitTree X // ∀ A, T.val A ≤ g}

/-- Polynomial rate for maximum likelihood estimation of a resolved metric supertree.
Hypotheses: there are `n ≥ 4` labeled taxa, and each branch of a candidate tree has length at most
`g > 0`. The true tree has `2n−3` positive edges (each counted by both of its split sides).
Hypotheses: among the first `k ≥ K > 0` loci every quartet occurs at least `c k^γ` times,
with `c > 0` and `γ > 1/2`.
Hypotheses: on every leaf subset the observation law has positive measurable density with respect
to a common reference measure on bounded gene trees and integrates to one. Observations at
different loci have the product of the corresponding true laws.
Hypotheses: a positive BHV distance between the restricted parameters implies positive KL in nats.
Hypotheses: the log densities are locally Lipschitz in the parameter on a ball about each tree,
with constants and radii independent of the gene-tree outcome.
Hypotheses: for all parameters within distance `r > 0` of the truth, the locus KL is at least
`a dᵐ`, where `d` is the restricted BHV distance, `a > 0` and `m ≥ 2`.
Hypotheses: the estimator at each sample size is a measurable maximizer of the observed sum of log
densities over the bounded tree space. For every `δ > 0`, eventually its BHV error is at most
`Cδ (log k / k^(γ−1/2))^(1/m)` with probability at least `1−δ`.
Sources: Dinh and Ho (2021), doi:10.3934/math.2021513, Assumptions 2.1–2.3 and Theorem 1;
arXiv:2105.01723v1, §§2–3. The quartet cardinality requirement is explicit here. -/
theorem_wanted maximumLikelihoodSupertree_rate {n : ℕ} (_hn : 4 ≤ n) {g : ℝ} (_hg : 0 < g)
    (T₀ : BoundedTree (Fin n) g)
    (_hresolved : (Finset.univ.filter (fun A => 0 < T₀.val.val A)).card = 2 * (2 * n - 3))
    (L : ℕ → Finset (Fin n)) {c γ : ℝ} {K : ℕ} (_hc : 0 < c) (_hγ : 1 / 2 < γ)
    (_hK : 0 < K) (_hcover : QuartetCoverage L c γ K)
    (ν : (S : Finset (Fin n)) → Measure (BoundedTree S g))
    (p : (S : Finset (Fin n)) → BoundedTree (Fin n) g → BoundedTree S g → ℝ)
    (_hpos : ∀ S T y, 0 < p S T y) (_hmeas : ∀ S T, Measurable (p S T))
    (P : (S : Finset (Fin n)) → BoundedTree (Fin n) g → Measure (BoundedTree S g))
    (_hlaw : ∀ S T, P S T = (ν S).withDensity (fun y => ENNReal.ofReal (p S T y)))
    (_hprob : ∀ S T, IsProbabilityMeasure (P S T))
    (_hident : ∀ (S : Finset (Fin n)) (T : BoundedTree (Fin n) g),
      0 < SplitTree.bhv (SplitTree.restrict T₀.val S)
        (SplitTree.restrict T.val S) → 0 < klDiv (P S T₀) (P S T))
    (_hlip : ∀ (S : Finset (Fin n)) (T : BoundedTree (Fin n) g),
      ∃ R > (0 : ℝ), ∃ M > (0 : ℝ), ∀ U V : BoundedTree (Fin n) g,
      SplitTree.bhv T.val U.val < R → SplitTree.bhv T.val V.val < R → ∀ y,
        |Real.log (p S U y) - Real.log (p S V y)| ≤ M * SplitTree.bhv U.val V.val)
    {a r m : ℝ} (_ha : 0 < a) (_hr : 0 < r) (_hm : 2 ≤ m)
    (_hKL : ∀ (S : Finset (Fin n)) (T : BoundedTree (Fin n) g), SplitTree.bhv T₀.val T.val ≤ r →
      ENNReal.ofReal (a * SplitTree.bhv (SplitTree.restrict T₀.val S)
        (SplitTree.restrict T.val S) ^ m) ≤ klDiv (P S T₀) (P S T))
    (E : (k : ℕ) → ((i : Fin k) → BoundedTree (L i) g) → BoundedTree (Fin n) g)
    (_hE : ∀ k, Measurable (E k))
    (_hMLE : ∀ (k : ℕ) (x : (i : Fin k) → BoundedTree (L i) g) (T : BoundedTree (Fin n) g),
      (∑ i : Fin k, Real.log (p (L i) T (x i))) ≤
      ∑ i : Fin k, Real.log (p (L i) (E k x) (x i))) :
    ∀ δ > (0 : ℝ), ∃ C > (0 : ℝ), ∃ N > 0, ∀ k ≥ N,
      1 - δ ≤ (Measure.pi (fun i : Fin k => P (L i) T₀)).real
        {x | SplitTree.bhv (E k x).val T₀.val ≤ C * (Real.log k / (k : ℝ) ^ (γ - 1/2)) ^ (1/m)}

end Phylogenetics.Supertree
