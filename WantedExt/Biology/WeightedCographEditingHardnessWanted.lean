/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Phylogenetics.WeightedCographEditing.RelationTree
public import CSLibExt.Computability.Complexity.Karp.Color
public import WantedExt.TheoryOfComputation.UniqueGamesConjectureWanted

/-! # Conditional hardness for weighted editing with explicit bit encodings -/

open SimpleGraph
open scoped ENNReal
open WantedExt.Biology.ComputationalBiology.LCAReconciliationWanted
open MetaMathlibExt.ComplexityTheory
open MetaMathlibExt.Complexity.KeyTheorems.UniqueGamesConjecture

@[expose] public section

namespace Domains.Biology.Phylogenetics.WeightedCographEditing

/-- Input for weighted deletion or editing: the species identifier of each vertex, its edge
list, and a dense table of weights. Entries used for distinct pairs are the upper-triangular
entries of the table. Positive natural numbers encode finite weights and `0` encodes infinity.

Source: Dondi, Lafond and El-Mabrouk, [Theorem 1 and Corollary 1](https://doi.org/10.1186/s13015-017-0096-x).

This is an explicit finite encoding derived here for the hardness statements. The reduction's
rational weights are integers after multiplying them all by two, which preserves ratios. -/
abbrev EncodedInput := List ℕ × List (ℕ × ℕ) × List ℕ

/-- The input graph, using the same edge-list decoder as the unweighted cograph problems.

Source: Dondi, Lafond and El-Mabrouk, [Problem statements](https://doi.org/10.1186/s13015-017-0096-x). -/
def EncodedInput.graph (I : EncodedInput) : SimpleGraph (Fin I.1.length) :=
  Cslib.Complexity.Karp.edgeGraph I.1.length I.2.1

/-- The finite encoding's symmetric pair weights, with `0` representing a forbidden edit.

Source: Dondi, Lafond and El-Mabrouk, [Problem statements](https://doi.org/10.1186/s13015-017-0096-x).

The encoding convention for forbidden edits is derived here. -/
def EncodedInput.weight (I : EncodedInput) : Sym2 (Fin I.1.length) → ℝ≥0∞ :=
  Sym2.lift ⟨fun a b =>
    let c := I.2.2[min a.val b.val * I.1.length + max a.val b.val]?.getD 0
    if c = 0 then ⊤ else c, fun a b => by
      dsimp only
      rw [min_comm a.val b.val, max_comm a.val b.val]⟩

/-- A list gives one in-range, low-endpoint-first entry per unordered edge.

Source: Dondi, Lafond and El-Mabrouk, [Relation graphs](https://doi.org/10.1186/s13015-017-0096-x).

The endpoint and uniqueness checks are derived here for the bit encoding. -/
def ValidEdgeList (n : ℕ) (es : List (ℕ × ℕ)) : Prop :=
  es.Nodup ∧ ∀ e ∈ es, e.1 < e.2 ∧ e.2 < n

/-- Valid encoded instances describe a nonempty gene family and implement the species and
weight conventions of the source. Diagonal and lower-triangular entries are not read.

Source: Dondi, Lafond and El-Mabrouk, [Problem statements](https://doi.org/10.1186/s13015-017-0096-x).

The length checks are derived here for the bit encoding. -/
def EncodedInput.Valid (I : EncodedInput) : Prop :=
  I.1 ≠ [] ∧ ValidEdgeList I.1.length I.2.1 ∧ I.2.2.length = I.1.length ^ 2 ∧
    ∀ x y : Fin I.1.length, x ≠ y →
      if I.1[x.val] = I.1[y.val] then ¬ I.graph.Adj x y ∧ I.weight s(x, y) = ⊤
      else I.weight s(x, y) < ⊤

/-- A polynomial-time approximation for the weighted correction problem returns a feasible
edit whose weight is at most `c` times the weight of any feasible edit. If `deleteOnly`, the
output must be a spanning subgraph of the input graph. The approximation contract is only
on well-formed inputs. Inputs and output edge lists have Atlas's canonical bit encodings.

Source: Dondi, Lafond and El-Mabrouk, [Theorem 1 and Corollary 1](https://doi.org/10.1186/s13015-017-0096-x).

The quantified comparator is the approximation guarantee without division by a zero optimum. -/
def HasApprox (deleteOnly : Bool) (c : ℕ) : Prop :=
  ∃ f : EncodedInput → List (ℕ × ℕ), IsPolyTime f ∧ ∀ I, I.Valid →
    let H := Cslib.Complexity.Karp.edgeGraph I.1.length (f I)
    ValidEdgeList I.1.length (f I) ∧ P4Free H ∧ (deleteOnly = true → H ≤ I.graph) ∧
      ∀ K : SimpleGraph (Fin I.1.length), P4Free K → (deleteOnly = true → K ≤ I.graph) →
        cost I.weight I.graph H ≤ (c : ℝ≥0∞) * cost I.weight I.graph K

/-- Encoded input for MinWEC: the basic relation instance plus a species tree given by a root
index and a parent index for every vertex. The root's parent slot is ignored.

Source: Dondi, Lafond and El-Mabrouk, [MinWEC and Corollary 2](https://doi.org/10.1186/s13015-017-0096-x).

The finite parent-table encoding is derived here. -/
abbrev EncodedConsInput := EncodedInput × ℕ × List ℕ

/-- The root and all other parents agree with the table, and every gene is assigned to the
species-tree leaf whose index is its encoded species.

Source: Dondi, Lafond and El-Mabrouk, [Definition 1 and MinWEC](https://doi.org/10.1186/s13015-017-0096-x).

The decoder relation is derived here; using a well-formed tree witness does not give the
algorithm extra input beyond the encoded root and parent table. -/
def DecodesSpecies (I : EncodedConsInput) (T : RootedBinTree (Fin I.2.2.length))
    (label : Fin I.1.1.length → {u // T.IsLeaf u}) : Prop :=
  T.root.val = I.2.1 ∧
    (∀ u : Fin I.2.2.length, u ≠ T.root → ∃ p, T.parent u = some p ∧ p.val = I.2.2[u.val]) ∧
    ∀ u : Fin I.1.1.length, (label u).val.val = I.1.1[u.val]

/-- A polynomial-time approximation for MinWEC must output a species-consistent graph, at
cost at most `c` times that of any species-consistent correction. The contract applies to
well-formed graph inputs and their decoded binary species trees.

Source: Dondi, Lafond and El-Mabrouk, [Corollary 2](https://doi.org/10.1186/s13015-017-0096-x). -/
def HasConsApprox (c : ℕ) : Prop :=
  ∃ f : EncodedConsInput → List (ℕ × ℕ), IsPolyTime f ∧ ∀ I, I.1.Valid →
    ∀ (T : RootedBinTree (Fin I.2.2.length)) (s : Fin I.1.1.length → {u // T.IsLeaf u}),
      DecodesSpecies I T s →
      let H := Cslib.Complexity.Karp.edgeGraph I.1.1.length (f I)
      ValidEdgeList I.1.1.length (f I) ∧ Consistent T s H ∧
        ∀ K : SimpleGraph (Fin I.1.1.length), Consistent T s K →
          cost I.1.weight I.1.graph H ≤ (c : ℝ≥0∞) * cost I.1.weight I.1.graph K

/-- Under the unique games conjecture, there is no polynomial-time constant-factor
approximation for weighted cograph deletion.

Source: Dondi, Lafond and El-Mabrouk, [Theorem 1](https://doi.org/10.1186/s13015-017-0096-x). -/
theorem_wanted no_constApprox_deletion (hUGC : uniqueGamesConjecture) (c : ℕ) (hc : 1 ≤ c) :
    ¬ HasApprox true c

/-- Under the unique games conjecture, there is no polynomial-time constant-factor
approximation for weighted cograph editing (MinWES).

Source: Dondi, Lafond and El-Mabrouk, [Corollary 1](https://doi.org/10.1186/s13015-017-0096-x). -/
theorem_wanted no_constApprox_editing (hUGC : uniqueGamesConjecture) (c : ℕ) (hc : 1 ≤ c) :
    ¬ HasApprox false c

/-- Under the unique games conjecture, there is no polynomial-time constant-factor
approximation for weighted editing to species-tree consistency (MinWEC).

Source: Dondi, Lafond and El-Mabrouk, [Corollary 2](https://doi.org/10.1186/s13015-017-0096-x). -/
theorem_wanted no_constApprox_consistency (hUGC : uniqueGamesConjecture) (c : ℕ) (hc : 1 ≤ c) :
    ¬ HasConsApprox c

end Domains.Biology.Phylogenetics.WeightedCographEditing
