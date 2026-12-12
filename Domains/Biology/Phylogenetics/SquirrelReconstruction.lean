/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.InducedQuarnets
public import CSLibExt.Algorithms.Lean.Approximation.MetricTSP

/-!
# Squirrel's exact-tour reconstruction relation

This lets the paper's tie breaking vary. Step A2 is represented by its output
contract, a binary refinement of the consensus, because the consistency argument
uses only that contract. This is not an implementation of Quartetjoining.

Source: Holtgrefe et al., <https://doi.org/10.1093/molbev/msaf067>, Algorithms 1–3
and open UEA author manuscript,
<https://ueaeprints.uea.ac.uk/id/eprint/98904/1/Squirrel_manuscript_biorxiv2.pdf>,
Appendix A (proof of Theorem 1).
-/

@[expose] public section

namespace Domains.Biology.Phylogenetics.QuarnetPuzzling

open Cslib.Algorithms.Lean.MetricTSP (tourCost)
open WantedExt.Biology.ComputationalBiology.PhylogeneticTreeSpaceWanted (IsThick)

/-- A split is unanimous if every two-by-two four-set has the corresponding quartet.
A cycle is not a vote for either quartet split.

Source: Holtgrefe et al., <https://doi.org/10.1093/molbev/msaf067>,
open UEA author manuscript,
<https://ueaeprints.uea.ac.uk/id/eprint/98904/1/Squirrel_manuscript_biorxiv2.pdf>,
Appendix A before Lemma A.2 (Berry–Gascuel characterization). -/
def IsUnanimous {n : ℕ} (Q : DenseInput (Taxon n)) (A : Finset (Taxon n)) : Prop :=
  ∀ L : FourSet (Taxon n), TwoTwo A L.val →
    Q.shape L = .quartet (restrictedSides A L.val)

/-- The Berry–Gascuel consensus has exactly the unanimous nontrivial splits.

Source: Holtgrefe et al., <https://doi.org/10.1093/molbev/msaf067>, Step A1
and open UEA author manuscript,
<https://ueaeprints.uea.ac.uk/id/eprint/98904/1/Squirrel_manuscript_biorxiv2.pdf>,
Appendix A before Lemma A.2. -/
def IsConsensus {n : ℕ} (Q : DenseInput (Taxon n)) (T : BlobTree n) : Prop :=
  ∀ A, A ∈ T.splits ↔ IsThick n A ∧ IsUnanimous Q A

/-- Step A2's output condition: the binary tree includes all consensus splits.
For `n+1` labels a fully resolved tree has `n-2` internal edges.

Source: Holtgrefe et al., <https://doi.org/10.1093/molbev/msaf067>, Step A2
and open UEA author manuscript,
<https://ueaeprints.uea.ac.uk/id/eprint/98904/1/Squirrel_manuscript_biorxiv2.pdf>,
Appendix A (proof of Theorem 1). -/
def IsBinaryRefinement {n : ℕ} (T U : BlobTree n) : Prop :=
  T.splits ⊆ U.splits ∧ U.splits.card = n - 2

/-- Step A3 sorts each internal edge exactly once by its weighted split support.

Source: Holtgrefe et al., <https://doi.org/10.1093/molbev/msaf067>, Step A3, Algorithm 2. -/
def IsSupportOrder {n : ℕ} (Q : WeightedInput (Taxon n)) (T : BlobTree n)
    (ranked : List (Finset (Taxon n))) : Prop :=
  ranked.Nodup ∧ ranked.toFinset = T.splits ∧
    ranked.Pairwise fun A B => splitSupport Q A ≤ splitSupport Q B

/-- Relabel a quarnet given one selected taxon per block, preserving cycle marks.

Source: Holtgrefe et al., <https://doi.org/10.1093/molbev/msaf067>, Step B1. -/
def Shape.relabel {X Y : Type*} [DecidableEq Y] (f : X → Y) : Shape X → Shape Y
  | .quartet s => .quartet (s.image (Finset.image f))
  | .cycle p r => .cycle (p.image (Finset.image f)) (f r)

/-- The original four-sets that take precisely one taxon from each of the selected blocks.

Derived here: the image and domain have the same cardinality four.

Source: Holtgrefe et al., <https://doi.org/10.1093/molbev/msaf067>, Step B1. -/
noncomputable def preimages {X Y : Type*} [DecidableEq Y] [Finite X]
    (f : X → Y) (D : FourSet Y) : Finset (FourSet X) := by
  classical
  let _ := Fintype.ofFinite X
  exact Finset.univ.filter fun L : FourSet X => L.val.image f = D.val

/-- Step B1 picks an observed skeleton of maximal total input weight, assigns it
its fraction of the total weight, and, for a cycle, marks a most frequent below
leaf among the votes for that skeleton. The latter counts occurrences, not weights.
A zero total weight uses the same totalized division convention as the scores.

Source: Holtgrefe et al., <https://doi.org/10.1093/molbev/msaf067>, Step B1, Fig. 11. -/
def IsRepresentative {X Y : Type*} [DecidableEq X] [DecidableEq Y] [Finite X]
    (Q : WeightedInput X) (f : X → Y) (R : WeightedInput Y) : Prop := by
  classical
  exact ∀ D : FourSet Y,
    let votes := preimages f D
    let q := R.shape D
    let relabelled := fun L => (Q.shape L).relabel f
    let mass := fun s => ∑ L ∈ votes.filter (fun L => (relabelled L).skeleton = s), Q.weight L
    let hits := fun y => (votes.filter fun L =>
      (relabelled L).skeleton = q.skeleton ∧ (relabelled L).mark = some y).card
    (∃ L ∈ votes, (relabelled L).skeleton = q.skeleton) ∧
    (∀ L ∈ votes, mass (relabelled L).skeleton ≤ mass q.skeleton) ∧
    R.weight D = mass q.skeleton / (∑ L ∈ votes, Q.weight L) ∧
    ∀ y, q.mark = some y → ∀ z ∈ D.val, hits z ≤ hits y

/-- A Hamiltonian tour lists each block once and minimizes the closed tour sum
for the representative distances among all such lists.

Source: Holtgrefe et al., <https://doi.org/10.1093/molbev/msaf067>, Step B2;
open UEA author manuscript,
<https://ueaeprints.uea.ac.uk/id/eprint/98904/1/Squirrel_manuscript_biorxiv2.pdf>, Lemma A.5. -/
def IsExactTour {Y : Type*} [DecidableEq Y] [Fintype Y]
    (R : WeightedInput Y) (order : List Y) : Prop :=
  order.Nodup ∧ order.toFinset = Finset.univ ∧
    ∀ other : List Y, other.Nodup → other.toFinset = Finset.univ →
      tourCost (representativeDistance R) order ≤ tourCost (representativeDistance R) other

/-- Number of representative four-cycles in which a block appears, regardless of
whether that block is marked in the quarnet.

Source: Holtgrefe et al., <https://doi.org/10.1093/molbev/msaf067>, Step B3. -/
noncomputable def cycleFrequency {Y : Type*} [DecidableEq Y] [Finite Y]
    (R : DenseInput Y) (y : Y) : ℕ := by
  classical
  let _ := Fintype.ofFinite Y
  exact (Finset.univ.filter fun D : FourSet Y => y ∈ D.val ∧ (R.shape D).mark.isSome).card

/-- The B3 reticulation ranking covers all blocks. For five or more it is ordered
by decreasing cycle frequency. For four it puts the sole quarnet's marked leaf
first if that quarnet is a cycle, and otherwise imposes no order.

Source: Holtgrefe et al., <https://doi.org/10.1093/molbev/msaf067>, Step B3, Algorithm 3. -/
def IsReticulationOrder {Y : Type*} [DecidableEq Y] [Fintype Y]
    (R : DenseInput Y) (ranked : List Y) : Prop :=
  ranked.Nodup ∧ ranked.toFinset = Finset.univ ∧
    (5 ≤ Fintype.card Y → ranked.Pairwise fun a b => cycleFrequency R b ≤ cycleFrequency R a) ∧
    (Fintype.card Y = 4 → ∀ D : FourSet Y, ∀ y, (R.shape D).mark = some y → ranked.head? = some y)

/-- A single B1–B3 expansion picks representatives and an optimal tour for the
incident blocks. It installs the first ranked reticulation for which the partial
network remains rootable. Targets are vertices not yet expanded in the run.

Source: Holtgrefe et al., <https://doi.org/10.1093/molbev/msaf067>, Algorithm 3. -/
def IsExpansionStep {n : ℕ} (Q : WeightedInput (Taxon n)) (T : BlobTree n)
    (C : Finset (Taxon n)) (old new : Finset (Taxon n) → Option (Decoration n)) : Prop :=
  let Y := ↥(blocksAt T C)
  ∃ (f : Taxon n → Y) (R : WeightedInput Y) (order ranked : List Y),
    (∀ x, x ∈ (f x).val) ∧ IsRepresentative Q f R ∧
    IsExactTour R order ∧ IsReticulationOrder R.toDenseInput ranked ∧
    ∃ (before after : List Y) (chosen : Y),
      ranked = before ++ chosen :: after ∧
      let atBlock := fun b : Y => Function.update old C
        (some (⟨cyclicPairs (order.map Subtype.val), b.val⟩ : Decoration n))
      new = atBlock chosen ∧ IsRootable T new ∧ ∀ b ∈ before, ¬ IsRootable T (atBlock b)

/-- Run the cycle insertion procedure from the current partial decoration along
an ordered list of not-yet-expanded vertices.

Source: Holtgrefe et al., <https://doi.org/10.1093/molbev/msaf067>, Algorithm 3. -/
inductive ExpansionRun {n : ℕ} (Q : WeightedInput (Taxon n)) (T : BlobTree n) :
    List (Finset (Taxon n)) → (Finset (Taxon n) → Option (Decoration n)) →
    (Finset (Taxon n) → Option (Decoration n)) → Prop where
  | nil (D) : ExpansionRun Q T [] D D
  | cons {C vertices D E F} (step : IsExpansionStep Q T C D E)
      (tail : ExpansionRun Q T vertices E F) : ExpansionRun Q T (C :: vertices) D F

/-- The B-stage algorithm starts undecorated and expands every high-degree vertex once.

Source: Holtgrefe et al., <https://doi.org/10.1093/molbev/msaf067>, Algorithm 3. -/
def IsExpansion {n : ℕ} (Q : WeightedInput (Taxon n)) (T : BlobTree n) (N : Network n) : Prop :=
  N.tree = T ∧ ∃ vertices : List (Finset (Taxon n)),
    vertices.Nodup ∧ vertices.toFinset = highVertices T ∧
      ExpansionRun Q T vertices (fun _ => none) N.decoration

/-- The corrected Squirrel reconstruction relation: form the consensus and a
binary refinement, use every support-ordered contraction prefix, expand each
candidate by exact TSP, and select a maximum agreement score. A score uses the
candidate's own induced quarnets, not an arbitrary choice of dense input.

Derived here using all prefixes (including the star) and the output contract of
Step A2, which is the only property of Quartetjoining used in the consistency proof.

Source: Holtgrefe et al., <https://doi.org/10.1093/molbev/msaf067>, Algorithms 1–3
and open UEA author manuscript,
<https://ueaeprints.uea.ac.uk/id/eprint/98904/1/Squirrel_manuscript_biorxiv2.pdf>,
Appendix A (proof of Theorem 1). -/
def IsSquirrelResult {n : ℕ} (Q : WeightedInput (Taxon n)) (N : Network n) : Prop :=
  ∃ (T₀ T₁ : BlobTree n) (ordered : List (Finset (Taxon n)))
      (candidates : List (Network n × DenseInput (Taxon n))),
    IsConsensus Q.toDenseInput T₀ ∧ IsBinaryRefinement T₀ T₁ ∧ IsSupportOrder Q T₁ ordered ∧
    List.Forall₂ (fun T (R : Network n × DenseInput (Taxon n)) =>
      IsExpansion Q T R.1 ∧ R.1.HasProfile R.2) (candidateTrees T₁ ordered) candidates ∧
    ∃ profile : DenseInput (Taxon n), (N, profile) ∈ candidates ∧
      ∀ R ∈ candidates, agreementScore Q R.2 ≤ agreementScore Q profile

end Domains.Biology.Phylogenetics.QuarnetPuzzling
