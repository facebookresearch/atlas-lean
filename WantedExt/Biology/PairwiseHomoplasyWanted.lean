/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Bioinformatics.Phylogenetics.Parsimony
public import CSLibExt.Bioinformatics.PopulationGenetics.HudsonKaplan
public import Mathlib.Data.Finset.Sort
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-! # Refined incompatibility and the pairwise homoplasy index -/

@[expose] public noncomputable section

namespace WantedExt.Biology.PairwiseHomoplasyWanted

open Cslib.Bioinformatics.Phylogenetics FelsensteinPruning Parsimony
open MathlibExt.Biology.Phylogenetics.TreeCount
open scoped BigOperators

/-- Put the existing unit substitution cost on every edge of a planar topology. -/
def unitTree {N : ℕ} {S : Type*} [DecidableEq S] : PlaneTree (Fin N) → Tree (Fin N) S Cost
  | .leaf x => .leaf x
  | .node a b => .node unitCost (unitTree a) unitCost (unitTree b)

/-- The number of distinct observed states, rather than the size of the state alphabet. -/
def observedStateCount {N : ℕ} {S : Type*} [DecidableEq S] (χ : Fin N → S) : ℕ :=
  (Finset.univ.image χ).card

/-- Mutation counts of two characters explained on one tree, with each sampled taxon
labeling exactly one leaf. The two site costs are kept separate, including on edges where
both sites change. -/
def jointHistoryCosts {N : ℕ} {S : Type*} [DecidableEq S]
    (χ ψ : Fin N → S) : Set (ℕ × ℕ) :=
  {c | ∃ t : PlaneTree.On (Finset.univ : Finset (Fin N)),
    ∃ a b : S, ∃ x y : Labeling (unitTree (S := S) t.val),
      Agrees χ (unitTree t.val) a x ∧ Agrees ψ (unitTree t.val) b y ∧
      edgeCost (unitTree t.val) a x = (c.1 : WithTop ℕ) ∧
      edgeCost (unitTree t.val) b y = (c.2 : WithTop ℕ)}

/-- Total mutations in a joint history: the sum of the two site-specific counts. -/
def jointMutationTotals {N : ℕ} {S : Type*} [DecidableEq S]
    (χ ψ : Fin N → S) : Set ℕ :=
  {c | ∃ p ∈ jointHistoryCosts χ ψ, c = p.1 + p.2}

/-- Compatibility means that both characters have a homoplasy-free realization on
one topology, each using precisely one fewer mutation than its observed state count. -/
def JointCompatible {N : ℕ} {S : Type*} [DecidableEq S]
    (χ ψ : Fin N → S) : Prop :=
  (observedStateCount χ - 1, observedStateCount ψ - 1) ∈ jointHistoryCosts χ ψ

/-- In a history without recombination, homoplasies are the mutations in excess of
one origin for each non-ancestral observed state. Subtraction takes place in the integers. -/
def jointHomoplasyTotals {N : ℕ} {S : Type*} [DecidableEq S]
    (χ ψ : Fin N → S) : Set ℤ :=
  {h | ∃ c ∈ jointMutationTotals χ ψ,
    h = (c : ℤ) - (observedStateCount χ - 1) - (observedStateCount ψ - 1)}

/-- For a score matrix `l`, the refined incompatibility of sites `i` and `j`:
`l i j - (|χ_i| - 1) - (|χ_j| - 1)` in the integers, where `|χ_i|` is the number of distinct
observed states at site `i`. With `l` the joint maximum-parsimony score this is the refined
incompatibility score. -/
def refinedIncompatibility {N m : ℕ} {S : Type*} [DecidableEq S]
    (χ : Fin N → Fin m → S) (l : Fin m → Fin m → ℕ) (i j : Fin m) : ℤ :=
  (l i j : ℤ) - (observedStateCount (χ · i) - 1) -
    (observedStateCount (χ · j) - 1)

/-- A site is parsimony informative when two distinct states each occur in at least
two sampled sequences. -/
def ParsimonyInformative {N : ℕ} {S : Type*} [DecidableEq S]
    (χ : Fin N → S) : Prop :=
  ∃ a b : S, a ≠ b ∧
    2 ≤ (Finset.univ.filter fun x => χ x = a).card ∧
    2 ≤ (Finset.univ.filter fun x => χ x = b).card

/-- Retain precisely the informative alignment positions. -/
def informativeSites {N m : ℕ} {S : Type*} [DecidableEq S]
    (χ : Fin N → Fin m → S) : Finset (Fin m) := by
  classical
  exact Finset.univ.filter fun i => ParsimonyInformative (χ · i)

/-- Enumerate informative positions increasingly, preserving alignment order. -/
def informativePosition {N m : ℕ} {S : Type*} [DecidableEq S]
    (χ : Fin N → Fin m → S) : Fin (informativeSites χ).card → Fin m :=
  fun i => ((informativeSites χ).orderIsoOfFin rfl i).val

/-- The refined incompatibility matrix on the informative sites in alignment order. -/
def incompatibilityMatrix {N m : ℕ} {S : Type*} [DecidableEq S]
    (χ : Fin N → Fin m → S) (l : Fin m → Fin m → ℕ) :
    Fin (informativeSites χ).card → Fin (informativeSites χ).card → ℤ :=
  fun i j => refinedIncompatibility χ l (informativePosition χ i) (informativePosition χ j)

/-- The proportion of informative sites among the alignment's `m` positions. -/
def informativeProportion (n m : ℕ) : ℝ := (n : ℝ) / (m : ℝ)

/-- `min (max ⌊w * (n / m)⌋₊ 1) (n - 1)`: the window width `w` (in bases) times the informative
proportion `n / m`, floored and clamped to `[1, n - 1]`. The source sets `k = w q` with no rounding
rule. Used with `n ≥ 2` and `0 ≤ w`, where the natural floor is the integer floor. -/
def integerWindow (n m : ℕ) (w : ℝ) : ℕ :=
  min (max ⌊w * informativeProportion n m⌋₊ 1) (n - 1)

/-- Pairs in the first `k` upper off-diagonals. Zero-based indexing preserves the
ordered differences in the one-based formula. -/
def windowPairs (n k : ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p => p.1 < p.2 ∧ p.2.val - p.1.val ≤ k

/-- For an `n × n` integer matrix `M` and a window `k`: `2 / (k (2n - k - 1)) * ∑ M i j` over the
pairs `i < j` with `j - i ≤ k` (division and denominator subtraction in `ℝ`). -/
def pairwiseHomoplasyIndex {n : ℕ} (M : Fin n → Fin n → ℤ) (k : ℕ) : ℝ :=
  2 / ((k : ℝ) * (2 * (n : ℝ) - (k : ℝ) - 1)) *
    ∑ p ∈ windowPairs n k, (M p.1 p.2 : ℝ)

/-- **Refined incompatibility, the binary four-gamete criterion and the PHI index.** For a finite
alignment with at least one sampled sequence and at least two informative sites, construct the joint
maximum-parsimony scores over trees containing every sampled taxon exactly once. Both sites share a
topology, and their mutation counts are added. The score is at least the sum of their observed state
counts minus two. Its excess is nonnegative, vanishes exactly for compatible characters, and is the
minimum homoplasy count among histories without recombination. For characters encoded by two
distinct states, zero excess is also equivalent to the absence of the existing four-gamete
condition.

Retain exactly the informative sites in alignment order. For nonnegative window width `w`
in bases and informative proportion `q = n / m`, use the explicit page refinement
`k = min (max (floor (w * q)) 1) (n - 1)`. Then `1 ≤ k < n`, and the PHI formula is the
mean of the refined incompatibility matrix over pairs at distance at most `k`. Their count
is `∑ d ∈ Icc 1 k, (n - d) = k * (2*n - k - 1) / 2`.

A small PHI relative to the distribution obtained by uniformly permuting informative-site
order indicates greater local compatibility and provides evidence of recombination. This is
a qualitative interpretation, without a specified significance threshold or testing algorithm.

Source: T. C. Bruen, H. Philippe and D. Bryant, "A Simple and Robust Statistical Test for
Detecting the Presence of Recombination", Genetics 172 (2006), 2665–2681.
https://doi.org/10.1534/genetics.105.048975 -/
def_wanted refinedIncompatibilityAndPhi {N m : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (χ : Fin N → Fin m → S) (hN : 0 < N) (hn : 2 ≤ (informativeSites χ).card)
    (w : ℝ) (hw : 0 ≤ w) :
    {l : Fin m → Fin m → ℕ //
      (∀ i j,
        IsLeast (jointMutationTotals (χ · i) (χ · j)) (l i j) ∧
        (observedStateCount (χ · i) - 1) + (observedStateCount (χ · j) - 1) ≤ l i j ∧
        0 ≤ refinedIncompatibility χ l i j ∧
        (JointCompatible (χ · i) (χ · j) ↔ refinedIncompatibility χ l i j = 0) ∧
        IsLeast (jointHomoplasyTotals (χ · i) (χ · j))
          (refinedIncompatibility χ l i j) ∧
        (∀ (B : Fin N → Fin m → Bool) (e : Bool ↪ S),
          (∀ x, χ x i = e (B x i)) → (∀ x, χ x j = e (B x j)) →
          (refinedIncompatibility χ l i j = 0 ↔
            ¬Cslib.Bioinformatics.PopulationGenetics.HudsonKaplan.FourGametes B i j))) ∧
      (let n := (informativeSites χ).card
       let k := integerWindow n m w
       let M := incompatibilityMatrix χ l
       1 ≤ k ∧ k < n ∧
       ((windowPairs n k).card : ℝ) = ∑ d ∈ Finset.Icc 1 k, ((n - d : ℕ) : ℝ) ∧
       (∑ d ∈ Finset.Icc 1 k, ((n - d : ℕ) : ℝ)) =
         (k : ℝ) * (2 * (n : ℝ) - (k : ℝ) - 1) / 2 ∧
       pairwiseHomoplasyIndex M k =
         (∑ p ∈ windowPairs n k, (M p.1 p.2 : ℝ)) / (windowPairs n k).card)}

end WantedExt.Biology.PairwiseHomoplasyWanted
