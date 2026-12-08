/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Bioinformatics.Phylogenetics.Splits

/-! # Greedy reconstruction of zero-root perfect phylogenies -/

@[expose] public section

set_option autoImplicit false

namespace WantedExt.Biology.GreedyPerfectPhylogenyWanted

open Cslib.Bioinformatics.Phylogenetics.Splits

/-- The cells in `A` carrying the character-state pair `q`. -/
def carriers {C S : Type} [DecidableEq S] {k : ℕ}
    (M : C → Fin k → S) (A : Finset C) (q : Fin k × S) : Finset C :=
  A.filter fun c => M c q.1 = q.2

/-- An edited state carried by some but not all cells of the current subset. -/
def IsEligible {C S : Type} [DecidableEq S] {k : ℕ}
    (M : C → Fin k → S) (s₀ : S) (A : Finset C) (q : Fin k × S) : Prop :=
  q.2 ≠ s₀ ∧ (carriers M A q).Nonempty ∧ carriers M A q ≠ A

/-- A complete greedy run, represented by its clusters. Identical rows give a star, which is
a single leaf on a singleton; otherwise a most frequent eligible mutation splits the cells,
and both recursive outputs are joined under a new root. Maximizing ties are unrestricted. -/
inductive GreedyRun {C S : Type} [DecidableEq C] [DecidableEq S] {k : ℕ}
    (M : C → Fin k → S) (s₀ : S) : Finset C → Finset (Finset C) → Prop
  | star (A : Finset C) (hne : A.Nonempty)
      (hsame : ∀ c ∈ A, ∀ d ∈ A, M c = M d) :
      GreedyRun M s₀ A (insert A (A.image fun c => {c}))
  | split (A : Finset C) (q : Fin k × S) (H₁ H₂ : Finset (Finset C))
      (hq : IsEligible M s₀ A q)
      (hmax : ∀ q', IsEligible M s₀ A q' →
        (carriers M A q').card ≤ (carriers M A q).card)
      (h₁ : GreedyRun M s₀ (carriers M A q) H₁)
      (h₂ : GreedyRun M s₀ (A \ carriers M A q) H₂) :
      GreedyRun M s₀ A (insert A (H₁ ∪ H₂))

/-- The directed edge from the parent cluster `P` to its immediate child `D`. -/
def IsEdge {C : Type} (H : Finset (Finset C)) (P D : Finset C) : Prop :=
  P ∈ H ∧ D ∈ H ∧ D ⊂ P ∧ ∀ E ∈ H, D ⊂ E → P ⊆ E

/-- `D` is the most recent common ancestor of the nonempty leaf set `A`. -/
def IsMrca {C : Type} (H : Finset (Finset C)) (A D : Finset C) : Prop :=
  A.Nonempty ∧ D ∈ H ∧ A ⊆ D ∧ ∀ E ∈ H, A ⊆ E → D ⊆ E

/-- States on the cluster vertices: the root is unedited, leaves have the matrix rows, an
edited character keeps its state at every descendant, and each mutation arises on at most
one directed edge. Multiple mutations may label the same edge. -/
def ValidStates {C S : Type} [Fintype C] {k : ℕ}
    (M : C → Fin k → S) (s₀ : S) (H : Finset (Finset C))
    (σ : Finset C → Fin k → S) : Prop :=
  (∀ i, σ Finset.univ i = s₀) ∧
    (∀ c i, σ {c} i = M c i) ∧
    (∀ P ∈ H, ∀ D ∈ H, D ⊆ P → ∀ i, σ P i ≠ s₀ → σ D i = σ P i) ∧
    ∀ (q : Fin k × S), q.2 ≠ s₀ → ∀ P D P' D',
      IsEdge H P D → σ P q.1 = s₀ → σ D q.1 = q.2 →
      IsEdge H P' D' → σ P' q.1 = s₀ → σ D' q.1 = q.2 → P = P' ∧ D = D'

/-- A zero-root perfect phylogeny for the matrix `M` with unedited state `s₀`: `H` is a
hierarchy on the cells (`IsHierarchy Finset.univ H`), and some assignment `σ` of states to its
clusters satisfies `ValidStates M s₀ H σ` (the root unedited, the leaves the rows of `M`, an
edited character keeping its state at every descendant, each mutation arising on at most one
edge). The nodes are clusters, leaves are singletons, and edges are immediate strict
inclusions, so internal nodes have at least two children and there is no edge above the root. -/
def IsZeroRootPerfectPhylogeny {C S : Type} [Fintype C] [DecidableEq C] {k : ℕ}
    (M : C → Fin k → S) (s₀ : S) (H : Finset (Finset C)) : Prop :=
  IsHierarchy Finset.univ H ∧ ∃ σ, ValidStates M s₀ H σ

/-- Each observed mutation is placed on the edge above its carriers' MRCA. -/
def MrcaPlacement {C S : Type} [Fintype C] [DecidableEq S] {k : ℕ}
    (M : C → Fin k → S) (s₀ : S) (H : Finset (Finset C))
    (σ : Finset C → Fin k → S) : Prop :=
  ∀ (q : Fin k × S), q.2 ≠ s₀ → (carriers M Finset.univ q).Nonempty →
    ∃ P D, IsEdge H P D ∧ IsMrca H (carriers M Finset.univ q) D ∧
      σ P q.1 = s₀ ∧ σ D q.1 = q.2

/-- If a finite, nonempty set of cells with a complete multistate character matrix admits a
zero-root perfect phylogeny, greedy most-frequent-mutation splitting completes, and every
completed run is a zero-root perfect phylogeny when observed mutations are placed immediately
above the MRCA of their carriers. In particular, every observed mutation of
maximum whole-matrix frequency labels an edge out of the root of some perfect phylogeny.

The hierarchy representation retains nonbinary stars and distinct cells with identical rows.
The root has no stem edge; consequently a universally carried edited state is excluded by
the hypothesis that a zero-root perfect phylogeny exists. Unobserved states need no placement.

Source: M. G. Jones et al., "Inference of single-cell phylogenies from lineage tracing data
using Cassiopeia", Genome Biology 21 (2020), 92, Methods, Definition 1, Lemma 1 and Theorem 1,
https://doi.org/10.1186/s13059-020-02000-8. -/
public theorem_wanted greedy_isZeroRootPerfectPhylogeny {C S : Type}
    [Fintype C] [Nonempty C] [DecidableEq C] [DecidableEq S] (k : ℕ)
    (M : C → Fin k → S) (s₀ : S)
    (hphy : ∃ H, IsZeroRootPerfectPhylogeny M s₀ H) :
    (∃ H, GreedyRun M s₀ Finset.univ H) ∧
      (∀ H, GreedyRun M s₀ Finset.univ H →
        IsHierarchy Finset.univ H ∧
          ∃ σ, ValidStates M s₀ H σ ∧ MrcaPlacement M s₀ H σ) ∧
      ∀ (q : Fin k × S), q.2 ≠ s₀ → (carriers M Finset.univ q).Nonempty →
        (∀ (q' : Fin k × S), q'.2 ≠ s₀ →
          (carriers M Finset.univ q').card ≤ (carriers M Finset.univ q).card) →
        ∃ H σ D, IsHierarchy Finset.univ H ∧ ValidStates M s₀ H σ ∧
          IsEdge H Finset.univ D ∧ IsMrca H (carriers M Finset.univ q) D ∧
            σ Finset.univ q.1 = s₀ ∧ σ D q.1 = q.2

end WantedExt.Biology.GreedyPerfectPhylogenyWanted
