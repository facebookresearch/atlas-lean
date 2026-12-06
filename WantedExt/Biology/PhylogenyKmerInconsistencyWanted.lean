/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Bioinformatics.Assembly.DeBruijn
public import CSLibExt.Bioinformatics.Phylogenetics.BranchLengthTree
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Probability.ProbabilityMassFunction.Basic

@[expose] public section

namespace WantedExt.Biology.PhylogenyKmerInconsistencyWanted

open Cslib.Bioinformatics.Phylogenetics
open Cslib.Bioinformatics.Assembly.DeBruijn
open MeasureTheory
open scoped ENNReal

/-- Leaf labels, with multiplicity, in traversal order. -/
def leafLabels {n : ℕ} : BranchLengthTree (Fin n) → List (Fin n)
  | .leaf i => [i]
  | .node _ l _ r => leafLabels l ++ leafLabels r

/-- The labeled rooted topology, represented by its clades; child order and branch lengths
are discarded. For uniquely labeled trees, equality identifies isomorphic labeled rooted trees. -/
def rootedClades {n : ℕ} : BranchLengthTree (Fin n) → Finset (Finset (Fin n))
  | .leaf i => {{i}}
  | .node _ l _ r =>
      insert ((leafLabels l ++ leafLabels r).toFinset) (rootedClades l ∪ rootedClades r)

/-- The rate-one binary CFN generator. -/
def cfnRate : Matrix (Fin 2) (Fin 2) ℝ := fun i j => if i = j then -1 else 1

/-- Whole-sequence overlapping `k`-mer counts at every leaf. For `k = 0`, the sole word is
empty and its count is `m + 1`; for `m < k`, all counts are zero. -/
def wholeCounts {n m : ℕ} (k : ℕ) (a : Fin m → Fin n → Fin 2) :
    Fin n → (Fin k → Fin 2) → ℕ :=
  fun i w => (kmers k (List.ofFn fun j => a j i)).count (List.ofFn w)

/-- Joint law of the leaf count vectors under CFN, for positive branch lengths and unique leaf
labels. Felsenstein's column likelihood uses a uniform root state and independent rate-one edge
processes; the product gives independent sites. The finite sum pushes the alignment law
forward to whole-sequence counts. -/
noncomputable def countLaw {n : ℕ} (T : BranchLengthTree (Fin n)) (k m : ℕ) :
    Measure (Fin n → (Fin k → Fin 2) → ℕ) :=
  ∑ a : Fin m → Fin n → Fin 2,
    (∏ j : Fin m, ENNReal.ofReal (T.columnLik cfnRate (fun _ => 1 / 2) (a j))) •
      Measure.dirac (wholeCounts k a)

/-- Success probability under a probability count law, allowing randomized estimators.
Deterministic estimators are included as point-mass outputs. -/
noncomputable def successProbability {n : ℕ} (T : BranchLengthTree (Fin n)) (k m : ℕ)
    (estimator : (Fin n → (Fin k → Fin 2) → ℕ) → PMF (Finset (Finset (Fin n)))) : ℝ :=
  (∫⁻ x, estimator x (rootedClades T) ∂countLaw T k m).toReal

/-- **Statistical inconsistency of phylogeny reconstruction from whole-sequence k-mer counts.**
For each `n ≥ 3`, two trees with positive branch lengths and exactly the labels `Fin n` have
nonisomorphic rooted topologies and distinct CFN column laws. They can be chosen independently
of `k`. For every fixed `k`, their joint count laws are probability measures, their normalized
total variation has limsup below one, and every count-only estimator has success at most
`1 - ε` on at least one tree, uniformly for `m ≥ k`. The constant may depend on `k` and the
trees, but not on the estimator or sequence length. This bounds worst-case reconstruction
error; counting words in separate blocks is outside the observation model.

Source: Wai-Tong Louis Fan, Brandon Legried and Sebastien Roch,
*An impossibility result for phylogeny reconstruction from k-mer counts*, arXiv:2010.14460,
Theorem 1 and Section 3.1, https://doi.org/10.48550/arXiv.2010.14460.
The source uses positive `k`; the empty-word convention extends the statement to `k = 0`.
Rooted clades distinguish the source's three-leaf trees `((A,C),B)` and `((A,B),C)`.
Mathlib's `tvDist` is divided by two to use probability TV with maximum one. -/
public theorem_wanted statisticalInconsistency (n : ℕ) (hn : 3 ≤ n) :
    ∃ T₁ T₂ : BranchLengthTree (Fin n),
      T₁.LengthsPos ∧ T₂.LengthsPos ∧
      (leafLabels T₁).Perm (List.ofFn (fun i : Fin n => i)) ∧
      (leafLabels T₂).Perm (List.ofFn (fun i : Fin n => i)) ∧
      rootedClades T₁ ≠ rootedClades T₂ ∧
      (∃ c : Fin n → Fin 2,
        T₁.columnLik cfnRate (fun _ => 1 / 2) c ≠
          T₂.columnLik cfnRate (fun _ => 1 / 2) c) ∧
      ∀ k : ℕ,
        (∀ m : ℕ, IsProbabilityMeasure (countLaw T₁ k m) ∧
          IsProbabilityMeasure (countLaw T₂ k m)) ∧
        Filter.limsup (fun m : ℕ => tvDist (countLaw T₁ k m) (countLaw T₂ k m) / 2)
          Filter.atTop < 1 ∧
        ∃ ε : ℝ, 0 < ε ∧ ∀ m : ℕ, k ≤ m →
          ∀ estimator : (Fin n → (Fin k → Fin 2) → ℕ) → PMF (Finset (Finset (Fin n))),
            min (successProbability T₁ k m estimator) (successProbability T₂ k m estimator)
              ≤ 1 - ε

end WantedExt.Biology.PhylogenyKmerInconsistencyWanted
