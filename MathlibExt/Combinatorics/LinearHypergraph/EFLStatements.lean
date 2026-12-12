/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.LinearHypergraph.EFLStatements.Tools
public import MathlibExt.Combinatorics.LinearHypergraph.EFLStatements.LargeEdges
public import MathlibExt.Combinatorics.LinearHypergraph.EFLStatements.Absorption
public import MathlibExt.Combinatorics.LinearHypergraph.EFLStatements.Nibble
public import MathlibExt.Combinatorics.LinearHypergraph.EFLStatements.ClassOne
public import MathlibExt.Combinatorics.LinearHypergraph.EFLStatements.Reservoir
public import MathlibExt.Combinatorics.LinearHypergraph.WantedBridge

/-!
# Statements of the results in the proof of the Erdős–Faber–Lovász theorem

This file collects the `Prop`-valued statements of the results used by the proof of
Theorem 1.1 of D. Y. Kang, T. Kelly, D. Kühn, A. Methuku and D. Osthus, *A proof of the
Erdős–Faber–Lovász conjecture*, Ann. of Math. 198 (2023), 537–618 (arXiv:2101.04698), split by
section into the files it imports, and states the finite form of Theorem 1.1. A module that
uses a result takes its statement as a hypothesis; the result is proved separately.

## Main definitions

* `EFLNoSingletonStatement`: Theorem 1.1 for linear hypergraphs on any finite vertex type
  whose edges have at least two vertices.
* `EFLFiniteStatement`: the same on `Fin n`, the hypothesis of
  `eventually_sInf_le_of_eventually_edgeColorable`.

## Main results

* `eflFinite_of_noSingleton`: `EFLNoSingletonStatement → EFLFiniteStatement`.
* `eventually_sInf_le_of_eflFinite`: `EFLFiniteStatement` gives the chromatic index bound for
  linear set hypergraphs on `Fin n`.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.LinearHypergraph.ErdosFaberLovasz

open Filter Finset

/-- **Theorem 1.1, no singleton edges.** For every sufficiently large $n$, every linear
hypergraph on $n$ vertices all of whose edges have at least two vertices has a proper edge
colouring with $n$ colours. -/
def EFLNoSingletonStatement : Prop :=
  ∀ᶠ n in atTop, ∀ (V : Type) [Fintype V] [DecidableEq V], Fintype.card V = n →
    ∀ H : Finset (Finset V), IsLinear H → (∀ e ∈ H, 2 ≤ e.card) → EdgeColorable H n

/-- **Theorem 1.1, finite form.** For every sufficiently large $n$, every linear hypergraph
`H : Finset (Finset (Fin n))` all of whose edges have at least two vertices has a proper edge
colouring with $n$ colours (Kang–Kelly–Kühn–Methuku–Osthus, Theorem 1.1, after removing
edges with fewer than two vertices). -/
def EFLFiniteStatement : Prop :=
  ∀ᶠ n in atTop, ∀ H : Finset (Finset (Fin n)), IsLinear H → (∀ e ∈ H, 2 ≤ e.card) →
    EdgeColorable H n

/-- **The finite form on `Fin n` follows from the form on finite types.** -/
theorem eflFinite_of_noSingleton (h : EFLNoSingletonStatement) : EFLFiniteStatement := by
  filter_upwards [h] with n hn H hH h2
  exact hn (Fin n) (Fintype.card_fin n) H hH h2

/-- **Chromatic index from the finite form.** If `EFLFiniteStatement` holds, then for every
sufficiently large $n$, every set $\mathcal H$ of subsets of `Fin n` in which distinct edges
meet in at most one vertex has $\inf\{k : \exists c : \mathcal H \to$ `Fin k` proper$\} \le n$,
which is the chromatic index bound of Theorem 1.1. -/
theorem eventually_sInf_le_of_eflFinite (h : EFLFiniteStatement) :
    ∀ᶠ n in atTop, ∀ 𝓗 : Set (Set (Fin n)), 𝓗.Pairwise (fun e₁ e₂ => (e₁ ∩ e₂).Subsingleton) →
      sInf {k : ℕ | ∃ c : 𝓗 → Fin k, ∀ e₁ e₂ : 𝓗, e₁ ≠ e₂ →
        ((e₁ : Set (Fin n)) ∩ e₂).Nonempty → c e₁ ≠ c e₂} ≤ n :=
  eventually_sInf_le_of_eventually_edgeColorable h

end MathlibExt.Combinatorics.LinearHypergraph.ErdosFaberLovasz
