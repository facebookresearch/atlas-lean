/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.MachineLearning.Sequence.HiddenMarkov
public import Mathlib.Combinatorics.Quiver.Path
public import Mathlib.Data.Multiset.Count
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Probability.Independence.Conditional

/-! # Localized haplotype clusters and their induced haplotype HMM -/

@[expose] public section

namespace WantedExt.Biology.LocalizedHaplotypeClusterWanted

open scoped ENNReal BigOperators
open Cslib.MachineLearning.Sequence.HiddenMarkov

/-- An edge of the multigraph `V`: a parent vertex `v`, a child vertex `w` and an arrow `v ⟶ w`.
Parallel arrows (same parent and child) are distinct edges. -/
abbrev Edge (V : Type*) [Quiver V] := Σ v w : V, v ⟶ w

def parent {V : Type*} [Quiver V] (e : Edge V) : V := e.1

def child {V : Type*} [Quiver V] (e : Edge V) : V := e.2.1

/-- A cluster graph for `M` markers with allele types `A i` on the multigraph `V`: a root vertex, a
terminal vertex, a level in `{0, …, M}` for each vertex, a marker index in `{0, …, M - 1}` for each
edge (markers are zero-based), and for each edge a label, an allele of its marker. No condition
links these data; `IsModel` states the model's conditions. -/
structure ClusterGraph (M : ℕ) (A : Fin M → Type*) (V : Type*) [Quiver V] where
  root : V
  terminal : V
  level : V → Fin (M + 1)
  marker : Edge V → Fin M
  label : (e : Edge V) → A (marker e)

def allele {M : ℕ} {A : Fin M → Type*} {V : Type*} [Quiver V]
    (G : ClusterGraph M A V) (e : Edge V) : Σ i : Fin M, A i :=
  ⟨G.marker e, G.label e⟩

/-- An edge path `p` with one edge `p i` for each marker index `i < M` is complete when its first
edge leaves the root, the child of each edge is the parent of the next, and its last edge enters the
terminal node. For `M = 0` the only path is the empty one, and it is complete exactly when the root
and the terminal node coincide. -/
def CompletePath {M : ℕ} {A : Fin M → Type*} {V : Type*} [Quiver V]
    (G : ClusterGraph M A V) (p : Fin M → Edge V) : Prop :=
  (M = 0 → G.root = G.terminal) ∧
  (∀ i : Fin M, i.val = 0 → parent (p i) = G.root) ∧
  (∀ i j : Fin M, i.val + 1 = j.val → child (p i) = parent (p j)) ∧
  (∀ i : Fin M, i.val + 1 = M → child (p i) = G.terminal)

def Spells {M : ℕ} {A : Fin M → Type*} {V : Type*} [Quiver V]
    (G : ClusterGraph M A V) (h : (i : Fin M) → A i)
    (p : Fin M → Edge V) : Prop :=
  CompletePath G p ∧ ∀ i, allele G (p i) = ⟨i, h i⟩

/-- `G` is a localized haplotype-cluster model for the multiset `H` of haplotypes when: (1) the root
is the only vertex with no incoming edge and the terminal node the only vertex with no outgoing
edge; (2) the root has level `0`, the terminal node level `M`, and each edge goes from a vertex at
level `i` to a vertex at level `i + 1`, where `i` is its marker index; (3) two edges with the same
parent and the same allele (marker and label) are equal; (4) every haplotype in `H` is spelled by a
complete path (its edge at marker index `i` is labeled with the haplotype's allele at `i`), and
every edge lies on a spelling path of some haplotype in `H`. No probability properties are assumed.
-/
def IsModel {M : ℕ} {A : Fin M → Type*} {V : Type*} [Quiver V]
    (G : ClusterGraph M A V) (H : Multiset ((i : Fin M) → A i)) : Prop :=
  (∀ v, (¬ ∃ e : Edge V, child e = v) ↔ v = G.root) ∧
  (∀ v, (¬ ∃ e : Edge V, parent e = v) ↔ v = G.terminal) ∧
  G.level G.root = 0 ∧ G.level G.terminal = Fin.last M ∧
  (∀ e, (G.level (parent e)).val = (G.marker e).val ∧
    (G.level (child e)).val = (G.marker e).val + 1) ∧
  (∀ e f, parent e = parent f → allele G e = allele G f → e = f) ∧
  (∀ h ∈ H, ∃ p, Spells G h p) ∧
  (∀ e, ∃ h ∈ H, ∃ p, Spells G h p ∧ ∃ i, p i = e)

/-- The cluster of an edge `e`: the haplotypes of `H` that have a spelling path (a complete path
whose edge at each marker index `i` is labeled with the haplotype's allele at `i`) through `e`, as a
set (multiplicities are not kept). -/
def cluster {M : ℕ} {A : Fin M → Type*} {V : Type*} [Quiver V]
    (G : ClusterGraph M A V) (H : Multiset ((i : Fin M) → A i))
    (e : Edge V) : Set ((i : Fin M) → A i) :=
  {h | h ∈ H ∧ ∃ p, Spells G h p ∧ ∃ i, p i = e}

noncomputable def edgeCount {M : ℕ} {A : Fin M → Type*} {V : Type*} [Quiver V]
    (G : ClusterGraph M A V) (H : Multiset ((i : Fin M) → A i))
    (e : Edge V) : ℕ := by
  classical
  exact Multiset.countP (fun h => h ∈ cluster G H e) H

noncomputable def nodeCount {M : ℕ} {A : Fin M → Type*} {V : Type*} [Quiver V]
    (G : ClusterGraph M A V) (H : Multiset ((i : Fin M) → A i)) (v : V) : ℕ := by
  classical
  exact Multiset.countP
    (fun h => ∃ p, Spells G h p ∧ (v = G.root ∨ ∃ i, child (p i) = v)) H

noncomputable def parentCount {M : ℕ} {A : Fin M → Type*} {V : Type*} [Quiver V]
    (G : ClusterGraph M A V) (H : Multiset ((i : Fin M) → A i))
    (e : Edge V) : ℕ :=
  nodeCount G H (parent e)

/-- The layer `L_m`: the edges whose child vertex is at level `m`, indexed by `i` with `m = i + 1`,
so `m` runs from `1` to `M`. -/
def layer {M : ℕ} {A : Fin M → Type*} {V : Type*} [Quiver V]
    (G : ClusterGraph M A V) (i : Fin M) : Set (Edge V) :=
  {e | (G.level (child e)).val = i.val + 1}

/-- The weight of a hidden state path `p = (p_0, …, p_{M-1})` under the HMM `K`: the initial weight
of `p_0` times the transition weights from `p_{i-1}` to `p_i` for `1 ≤ i < M`. Emission weights are
not included, no transition is taken after the last marker, and the empty path (`M = 0`) has weight
`1`. -/
noncomputable def hiddenPathWeight {M : ℕ} {S O : Type*}
    (K : HMM S O ℝ≥0∞) (p : Fin M → S) : ℝ≥0∞ :=
  ∏ i : Fin M, if i.val = 0 then K.init (p i)
    else K.trans (p ⟨i.val - 1, by omega⟩) (p i)

def pastAlleles {M : ℕ} {A : Fin M → Type*} {V : Type*} [Quiver V]
    (G : ClusterGraph M A V) (m : Fin M) (p : Fin M → Edge V) :
    {i : Fin M // i.val ≤ m.val} → (Σ i : Fin M, A i) :=
  fun i => allele G (p i.val)

def futureAlleles {M : ℕ} {A : Fin M → Type*} {V : Type*} [Quiver V]
    (G : ClusterGraph M A V) (m : Fin M) (p : Fin M → Edge V) :
    {i : Fin M // m.val < i.val} → (Σ i : Fin M, A i) :=
  fun i => allele G (p i.val)

/-- For a cluster graph with finitely many edges and a probability law `μ` on edge paths `p` (one
edge per marker index, all σ-algebras discrete), `ClusterMarkov G μ` holds when, for every marker
index `m`, the alleles of the path at marker indices `i ≤ m` and those at indices `i > m` are
conditionally independent under `μ` given the edge `p m`. -/
def ClusterMarkov {M : ℕ} {A : Fin M → Type*} {V : Type*} [Quiver V]
    [Finite (Edge V)] (G : ClusterGraph M A V) (μ : PMF (Fin M → Edge V)) : Prop :=
  letI : MeasurableSpace (Edge V) := ⊤
  letI : MeasurableSpace (Σ i : Fin M, A i) := ⊤
  letI : MeasurableSpace (Fin M → Edge V) := ⊤
  ∀ m : Fin M,
    ProbabilityTheory.CondIndepFun
      (MeasurableSpace.comap (fun p : Fin M → Edge V => p m) ⊤) le_top
      (pastAlleles G m) (futureAlleles G m) μ.toMeasure

open Classical in
/-- A localized haplotype-cluster multigraph has unique spelling paths and induces a
finite-horizon haplotype HMM with multiplicity-based initial and transition probabilities,
deterministic allele emissions, and the cluster Markov property. Edges entering a common node
have identical transition rows and conditional laws of the entire future allele block.

No finiteness of the vertex or allele types is assumed: edge finiteness follows from sample
coverage. Count conservation and transition normalization concern nonterminal nodes; terminal
rows are zero because no further marker is emitted. Initial normalization concerns `M > 0`.
For `M = 0`, the induced law is the unit mass on the empty path, even for an empty sample.
Independence is asserted under the induced path law, rather than the empirical sample law.

Source: S. R. Browning and B. L. Browning, "Rapid and Accurate Haplotype Phasing and Missing-Data
Inference for Whole-Genome Association Studies By Use of Localized Haplotype Clustering",
The American Journal of Human Genetics 81 (2007), 1084–1097,
https://doi.org/10.1086/521987 (PMC2265661), Methods sections "The Localized Haplotype-Cluster
Model" and "The Induced HMM". -/
public theorem_wanted localizedHaplotypeCluster_inducedHMM
    (M : ℕ) (A : Fin M → Type*) (V : Type*) [Quiver V]
    (H : Multiset ((i : Fin M) → A i)) (G : ClusterGraph M A V)
    (hmodel : IsModel G H) :
    (∀ v : V, ∀ p : Quiver.Path v v, p.length = 0) ∧
    (∀ h ∈ H, ∃! p, Spells G h p) ∧
    (∀ e, 0 < edgeCount G H e ∧ 0 < parentCount G H e) ∧
    nodeCount G H G.root = H.card ∧
    (∀ v, v ≠ G.terminal →
      (∑' e : Edge V, if parent e = v then (edgeCount G H e : ℝ≥0∞) else 0) =
        (nodeCount G H v : ℝ≥0∞)) ∧
    ∃ hedge : Finite (Edge V),
      letI := hedge
      ∃ K : HMM (Edge V) (Σ i : Fin M, A i) ℝ≥0∞,
        (∀ e, K.init e = if parent e = G.root then
          (edgeCount G H e : ℝ≥0∞) / (parentCount G H e : ℝ≥0∞) else 0) ∧
        (∀ e₂ e₁, K.trans e₂ e₁ = if parent e₁ = child e₂ then
          (edgeCount G H e₁ : ℝ≥0∞) / (parentCount G H e₁ : ℝ≥0∞) else 0) ∧
        (∀ e a, K.emit e a = if a = allele G e then 1 else 0) ∧
        (0 < M → (∑' e, K.init e) = 1) ∧
        (∀ e, child e ≠ G.terminal → (∑' f, K.trans e f) = 1) ∧
        (∀ e, child e = G.terminal → ∀ f, K.trans e f = 0) ∧
        (∀ e, (∑' a, K.emit e a) = 1) ∧
        (∀ e f, child e = child f → K.trans e = K.trans f) ∧
        ∃ μ : PMF (Fin M → Edge V),
          (∀ p, μ p = hiddenPathWeight K p) ∧
          (∀ p ∈ μ.support, CompletePath G p ∧ ∀ i, p i ∈ layer G i) ∧
          (M = 0 → ∀ p, μ p = 1) ∧
          ClusterMarkov G μ ∧
          (∀ (m : Fin M) (e f : Edge V), child e = child f →
            ∀ B : Set ({i : Fin M // m.val < i.val} → (Σ i : Fin M, A i)),
              μ.toOuterMeasure {p | p m = e ∧ futureAlleles G m p ∈ B} *
                μ.toOuterMeasure {p | p m = f} =
              μ.toOuterMeasure {p | p m = f ∧ futureAlleles G m p ∈ B} *
                μ.toOuterMeasure {p | p m = e})

end WantedExt.Biology.LocalizedHaplotypeClusterWanted
