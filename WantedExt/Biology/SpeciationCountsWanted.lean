/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Tree.Basic
public import Mathlib.NumberTheory.Harmonic.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent

@[expose] public section

namespace WantedExt.Biology.SpeciationCountsWanted

open scoped BigOperators Topology
open Filter

/-- At forward event `e + 1`, choose one of the `e + 1` current leaves. Uniform histories
are independent uniform choices at every step of the embedded pure-birth Yule chain. -/
abbrev SplitHistory (n : ℕ) := (e : Fin (n - 1)) → Fin (e.val + 1)

/-- Replace leaf `i`, in left-to-right order, by a split labeled with its forward event rank.
The tree construction supplies indices smaller than the current number of leaves. -/
def splitLeaf (k i : ℕ) : BinaryTree ℕ → BinaryTree ℕ
  | .nil => .node k .nil .nil
  | .node a l r =>
      if i < l.numLeaves then .node a (splitLeaf k i l) r
      else .node a l (splitLeaf k (i - l.numLeaves) r)

/-- The ranked tree after `n - 1` splits, starting from one leaf. For `n ≥ 1` it has `n`
leaves; internal-node labels are the speciation events `1, …, n - 1`. -/
def yuleTree (n : ℕ) (h : SplitHistory n) : BinaryTree ℕ :=
  (List.finRange (n - 1)).foldl (fun t e => splitLeaf (e.val + 1) (h e).val t) .nil

/-- Internal-node event ranks on the lineage to the `i`-th leaf, in forward order.
Its length is the root-to-tip edge depth. -/
def lineage : BinaryTree ℕ → ℕ → List ℕ
  | .nil, _ => []
  | .node a l r, i =>
      a :: (if i < l.numLeaves then lineage l i else lineage r (i - l.numLeaves))

/-- Common event ranks, including the MRCA event for distinct tips. Removing the last
entry therefore gives exactly the events strictly ancestral to their MRCA. -/
def commonEvents (a b : List ℕ) : List ℕ :=
  ((a.zip b).takeWhile (fun z => z.1 == z.2)).map Prod.fst

/-- Expectation under the conditioned Yule topology law: independent uniform leaf splits
until there are `n ≥ 1` tips. Equal exponential clocks of positive rate select a current lineage
uniformly; their holding times do not enter this embedded law. Outside the positive-rate
parameter domain this definition returns zero, without a probability interpretation. -/
noncomputable def treeExpectation (rate : ℝ) (n : ℕ) (f : BinaryTree ℕ → ℝ) : ℝ :=
  if 0 < rate then 𝔼 h : SplitHistory n, f (yuleTree n h) else 0

/-- Independently sample a uniform tip. A probability interpretation requires `n ≥ 1`;
all expectations here are finite averages, so no integrability convention is needed. -/
noncomputable def tipExpectation (rate : ℝ) (n : ℕ) (f : List ℕ → ℝ) : ℝ :=
  treeExpectation rate n (fun t => 𝔼 i : Fin n, f (lineage t i.val))

/-- Independently sample a uniform ordered pair of distinct tips. For symmetric observables
this agrees with uniform unordered-pair sampling. A probability interpretation requires
`n ≥ 2`; the average on an empty set outside this domain is zero. -/
noncomputable def pairExpectation (rate : ℝ) (n : ℕ) (f : List ℕ → List ℕ → ℝ) : ℝ :=
  treeExpectation rate n (fun t =>
    𝔼 ij ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun ij => ij.1 ≠ ij.2),
      f (lineage t ij.1.val) (lineage t ij.2.val))

noncomputable def tipMean (rate : ℝ) (n : ℕ) : ℝ :=
  tipExpectation rate n (fun a => (a.length : ℝ))

noncomputable def ancestorMean (rate : ℝ) (n : ℕ) : ℝ :=
  pairExpectation rate n (fun a b => ((commonEvents a b).dropLast.length : ℝ))

noncomputable def tipVariance (rate : ℝ) (n : ℕ) : ℝ :=
  tipExpectation rate n (fun a => ((a.length : ℝ) - tipMean rate n) ^ 2)

noncomputable def ancestorVariance (rate : ℝ) (n : ℕ) : ℝ :=
  pairExpectation rate n (fun a b =>
    (((commonEvents a b).dropLast.length : ℝ) - ancestorMean rate n) ^ 2)

/-- Second-order harmonic sum, with real reciprocals. -/
noncomputable def harmonicSecond (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.Icc 1 n, 1 / (i : ℝ) ^ 2

/-- The finite product `b_{n,y}`. Its factors are positive for `y > -1`. -/
noncomputable def bProduct (n : ℕ) (y : ℝ) : ℝ :=
  ∏ i ∈ Finset.Icc 1 n, (i : ℝ) / (y + i)

/-- Independent Bernoulli-`p` marks on all `n - 1` events, independent of the topology and
sampling. The product weights form a probability law when `0 ≤ p ≤ 1`. -/
noncomputable def markExpectation (n : ℕ) (p : ℝ)
    (f : (Fin (n - 1) → Bool) → ℝ) : ℝ :=
  ∑ m : Fin (n - 1) → Bool, (∏ e, if m e then p else 1 - p) * f m

/-- Number of marked events on a lineage whose ranks lie in `1, …, n - 1`. -/
def markedCount (n : ℕ) (m : Fin (n - 1) → Bool) (a : List ℕ) : ℕ :=
  a.countP (fun k => if hk : k - 1 < n - 1 then m ⟨k - 1, hk⟩ else false)

/-- Total edge-count distance over unordered distinct-tip pairs in a tree with `n` leaves.
The common event prefix includes their MRCA, whose edge depth is the length after removing
its last event. -/
def totalArea (n : ℕ) (t : BinaryTree ℕ) : ℕ :=
  ∑ ij ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun ij => ij.1 < ij.2),
    let a := lineage t ij.1.val
    let b := lineage t ij.2.val
    a.length + b.length - 2 * (commonEvents a b).dropLast.length

/-- Speciation counts on a positive-rate pure-birth Yule tree conditioned on its number of
extant tips, using the embedded uniform-splitting topology law. The single-tip count is edge
depth; the pair count excludes the MRCA event. Single-tip statements require `n ≥ 1`, and
pair statements require `n ≥ 2` and uniform distinct-tip sampling. Independent event marks
have parameter `0 ≤ p ≤ 1`. Finite sampling spaces give finite moments and PGFs for every
`s > 0`. Counts and their laws are independent of the positive speciation rate.

The product notation agrees with its Gamma-function characterization for `y > -1`.
The pair PGF at `s = 3/2` is `(n+1)/(n-1) * (H_{n+1} - 3/2)`, the removable limit of the
ordinary expression; this corrects the printed special case in equation (11). Total area
uses edge-count distance.

K. Bartoszek, "Quantifying the effects of anagenetic and cladogenetic evolution",
arXiv:1305.2378 (2013), Section 2, Lemma 2.1, Theorem 2.1, the moment and total-area formulas,
and Appendix A, https://doi.org/10.48550/arXiv.1305.2378.
Published in Mathematical Biosciences 254 (2014), 42–57,
https://doi.org/10.1016/j.mbs.2014.06.002. -/
public theorem_wanted speciation_counts (rate : ℝ) (hrate : 0 < rate) :
    (∀ μ : ℝ, 0 < μ → treeExpectation μ = treeExpectation rate) ∧
    (∀ (n : ℕ) (y : ℝ), -1 < y →
      bProduct n y = Real.Gamma ((n : ℝ) + 1) * Real.Gamma (y + 1) /
        Real.Gamma ((n : ℝ) + y + 1)) ∧
    pairExpectation rate 3 (fun a b => (3 / 2 : ℝ) ^ (commonEvents a b).dropLast.length) =
      7 / 6 ∧
    (∀ n : ℕ, 1 ≤ n →
      (∀ s : ℝ, 0 < s →
        tipExpectation rate n (fun a => s ^ a.length) =
          1 / ((n : ℝ) * bProduct (n - 1) (2 * s - 1))) ∧
      tipMean rate n = 2 * (harmonic n : ℝ) - 2 ∧
      tipVariance rate n =
        2 * ((harmonic n : ℝ) - 1 - 2 * (harmonicSecond n - 1)) ∧
      (∀ p : ℝ, 0 ≤ p → p ≤ 1 →
        markExpectation n p (fun m =>
          tipExpectation rate n (fun a => (markedCount n m a : ℝ))) = p * tipMean rate n) ∧
      treeExpectation rate n (fun t => (totalArea n t : ℝ)) =
        2 * (n : ℝ) * ((n : ℝ) + 1) * (harmonic n : ℝ) - 4 * (n : ℝ) ^ 2) ∧
    (∀ n : ℕ, 2 ≤ n →
      (∀ k : ℕ, 1 ≤ k → k ≤ n - 1 →
        pairExpectation rate n (fun a b => if (commonEvents a b).getLastD 0 = k then 1 else 0) =
          2 * ((n : ℝ) + 1) / (((n : ℝ) - 1) * ((k : ℝ) + 1) * ((k : ℝ) + 2))) ∧
      (∀ s : ℝ, 0 < s → s ≠ 3 / 2 →
        pairExpectation rate n (fun a b => s ^ (commonEvents a b).dropLast.length) =
          (((n : ℝ) + 1) - 2 / ((n : ℝ) * bProduct (n - 1) (2 * s - 1))) /
            (((n : ℝ) - 1) * (3 - 2 * s))) ∧
      pairExpectation rate n (fun a b => (3 / 2 : ℝ) ^ (commonEvents a b).dropLast.length) =
        ((n : ℝ) + 1) / ((n : ℝ) - 1) * ((harmonic (n + 1) : ℝ) - 3 / 2) ∧
      Tendsto (fun s : ℝ =>
          (((n : ℝ) + 1) - 2 / ((n : ℝ) * bProduct (n - 1) (2 * s - 1))) /
            (((n : ℝ) - 1) * (3 - 2 * s)))
        (𝓝[≠] (3 / 2 : ℝ))
        (𝓝 (((n : ℝ) + 1) / ((n : ℝ) - 1) * ((harmonic (n + 1) : ℝ) - 3 / 2))) ∧
      ancestorMean rate n = 4 * ((n : ℝ) - (harmonic n : ℝ)) / ((n : ℝ) - 1) - 2 ∧
      ancestorVariance rate n =
        6 - 8 * ((n : ℝ) + 1) * ((harmonic n : ℝ) - 1) ^ 2 / ((n : ℝ) - 1) ^ 2 -
          4 * ((harmonic n : ℝ) - 1) / ((n : ℝ) - 1) +
          8 * (harmonicSecond n - 1) / ((n : ℝ) - 1) ∧
      (∀ p : ℝ, 0 ≤ p → p ≤ 1 →
        markExpectation n p (fun m => pairExpectation rate n (fun a b =>
          (markedCount n m (commonEvents a b).dropLast : ℝ))) = p * ancestorMean rate n)) ∧
    Tendsto (ancestorMean rate) atTop (𝓝 2) ∧
    Asymptotics.IsEquivalent atTop (tipVariance rate) (fun n : ℕ => 2 * Real.log n) ∧
    Tendsto (ancestorVariance rate) atTop (𝓝 6) ∧
    Asymptotics.IsEquivalent atTop
      (fun n : ℕ => treeExpectation rate n (fun t => (totalArea n t : ℝ)))
      (fun n : ℕ => 2 * (n : ℝ) ^ 2 * Real.log n)

end WantedExt.Biology.SpeciationCountsWanted
