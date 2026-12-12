/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Phylogenetics.WeightedCographEditing.Characterization
public import Domains.Biology.Phylogenetics.WeightedCographEditing.Greedy

/-! # Binary DS-tree realizability and the min-cut approximation guarantees -/

open Finset SimpleGraph
open scoped ENNReal
open WantedExt.Biology.ComputationalBiology.LCAReconciliationWanted

@[expose] public section

namespace Domains.Biology.Phylogenetics.WeightedCographEditing

variable {V S : Type*} [Fintype V] [Fintype S]

/-- The relation graphs displayed by rooted binary duplication/speciation trees are exactly the
cographs on nonempty gene sets. A rooted tree cannot display a graph on no genes.

Source: Dondi, Lafond and El-Mabrouk, [Relation graphs](https://doi.org/10.1186/s13015-017-0096-x),
citing Hellmuth et al. (2013), [Orthology relations, symbolic ultrametrics, and cographs](https://doi.org/10.1007/s00285-012-0525-6). -/
theorem_wanted satisfiable_iff_p4Free [Nonempty V] (G : SimpleGraph V) :
    Satisfiable G ↔ P4Free G

/-- Cutting the input graph or its complement on the cheapest nontrivial split costs at
most an optimum MinWES correction. The two event labels encode the two possible cut kinds.

Source: Dondi, Lafond and El-Mabrouk, [Lemma 4](https://doi.org/10.1186/s13015-017-0096-x). -/
theorem_wanted minCrossCost_le_optWESOn (w : Sym2 V → ℝ≥0∞) (G : SimpleGraph V)
    (Z : Finset V) (hZ : 1 < Z.card) :
    (⨅ split : {s : Finset V × Finset V × Event // Cut (fun _ _ _ => True) Z s.1 s.2.1 s.2.2},
      crossCost w G split.val.2.2 split.val.1 split.val.2.1) ≤ optWESOn w G Z

/-- The unrestricted recursive minimum-cut algorithm has a factor-`n` bound on each nonempty
gene set. In particular the claim quantifies over all choices of a minimum eligible cut.

Source: Dondi, Lafond and El-Mabrouk, [Theorem 2](https://doi.org/10.1186/s13015-017-0096-x). -/
theorem_wanted greedyWES_approx (I : Instance V S) (Z : Finset V) (hZ : Z.Nonempty) :
    ∃ H, GreedyOn I.weight (fun _ _ _ => True) I.graph H Z ∧
      ∀ H', GreedyOn I.weight (fun _ _ _ => True) I.graph H' Z →
        P4Free (H'.induce (Z : Set V)) ∧
        costOn I.weight I.graph H' Z ≤ (Z.card : ℝ≥0∞) * optWESOn I.weight I.graph Z

/-- The variant that uses the root clades of the restricted species tree for its speciation
cut achieves factor `n`, using the species-consistent rather than the unrestricted optimum.

Source: Dondi, Lafond and El-Mabrouk, [Theorem 3](https://doi.org/10.1186/s13015-017-0096-x). -/
theorem_wanted greedyWEC_approx (T : RootedBinTree S) (I : Instance V {s // T.IsLeaf s})
    (Z : Finset V) (hZ : Z.Nonempty) :
    ∃ H, GreedyOn I.weight (SpeciesSplit T I.species) I.graph H Z ∧
      ∀ H', GreedyOn I.weight (SpeciesSplit T I.species) I.graph H' Z →
        Consistent T (fun x : (Z : Set V) => I.species x.val) (H'.induce (Z : Set V)) ∧
        costOn I.weight I.graph H' Z ≤ (Z.card : ℝ≥0∞) * optWECOn T I.species I.weight I.graph Z

/-- Bad ties in the unrestricted algorithm can cost at least `n − 3` times the optimum on
unit-weight graphs of size `n`. The cited example does not assert this for the consistent
variant or for every choice of minimum cut.

Source: Dondi, Lafond and El-Mabrouk, [Figure 2 and the paragraph after Theorem 2](https://doi.org/10.1186/s13015-017-0096-x). -/
theorem_wanted greedyWES_bad_ties (n : ℕ) (hn : 4 ≤ n) :
    ∃ G H : SimpleGraph (Fin n),
      optWESOn (fun _ => 1) G univ = 1 ∧
      GreedyOn (fun _ => 1) (fun _ _ _ => True) G H univ ∧
      ((n - 3 : ℕ) : ℝ≥0∞) ≤ costOn (fun _ => 1) G H univ

end Domains.Biology.Phylogenetics.WeightedCographEditing
