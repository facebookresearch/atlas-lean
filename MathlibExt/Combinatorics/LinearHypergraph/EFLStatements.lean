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

/-- **Erdős–Faber–Lovász theorem without singleton edges** (Kang–Kelly–Kühn–Methuku–Osthus,
Theorem 1.1). There is $n_0$ such that for every $n \ge n_0$ the following holds. Let $V$ be a
finite vertex set with $|V| = n$ and let $H$ be a linear hypergraph on $V$ (a set of subsets
$e \subseteq V$, any two distinct edges sharing at most one vertex) in which every edge has at
least two vertices. Then $H$ has a proper edge colouring $c$ with colours in
$[n] = \{0, \dots, n-1\}$: $c(e) \ne c(f)$ for all distinct edges $e, f \in H$ with
$e \cap f \ne \emptyset$.

Theorem 1.1 of the paper bounds the chromatic index of every linear hypergraph on $n$ vertices;
this form assumes that every edge has at least two vertices.

Source: [D. Y. Kang, T. Kelly, D. Kühn, A. Methuku and D. Osthus, *A proof of the Erdős–Faber–Lovász
conjecture* (Theorem 1.1)][kang2023efl]. -/
def EFLNoSingletonStatement : Prop :=
  ∀ᶠ n in atTop, ∀ (V : Type) [Fintype V] [DecidableEq V], Fintype.card V = n →
    ∀ H : Finset (Finset V), IsLinear H → (∀ e ∈ H, 2 ≤ e.card) → EdgeColorable H n

/-- **Erdős–Faber–Lovász theorem on $[n]$ without singleton edges**
(Kang–Kelly–Kühn–Methuku–Osthus, Theorem 1.1). There is $n_0$ such that for every $n \ge n_0$,
every linear hypergraph $H$ on the vertex set $[n] = \{0, \dots, n-1\}$ (any two distinct edges
share at most one vertex) in which every edge has at least two vertices has a proper edge
colouring $c$ with colours in $[n]$: $c(e) \ne c(f)$ for all distinct edges $e, f \in H$ with
$e \cap f \ne \emptyset$.

This is the paper's Theorem 1.1 on the vertex set $[n]$, for hypergraphs whose edges have at
least two vertices.

Source: [D. Y. Kang, T. Kelly, D. Kühn, A. Methuku and D. Osthus, *A proof of the Erdős–Faber–Lovász
conjecture* (Theorem 1.1)][kang2023efl]. -/
def EFLFiniteStatement : Prop :=
  ∀ᶠ n in atTop, ∀ H : Finset (Finset (Fin n)), IsLinear H → (∀ e ∈ H, 2 ≤ e.card) →
    EdgeColorable H n

-- **The finite form on `Fin n` follows from the form on finite types.**
theorem eflFinite_of_noSingleton (h : EFLNoSingletonStatement) : EFLFiniteStatement := by
  filter_upwards [h] with n hn H hH h2
  exact hn (Fin n) (Fintype.card_fin n) H hH h2

/-- **Chromatic index at most $n$ from the finite form** (Kang–Kelly–Kühn–Methuku–Osthus,
Theorem 1.1). Suppose that there is $n_1$ such that for every $n \ge n_1$, every linear
hypergraph on $[n] = \{0, \dots, n-1\}$ whose edges have at least two vertices admits a proper
edge colouring with colours in $[n]$. Then there is $n_0$ such that for every $n \ge n_0$ and
every family $\mathcal H$ of subsets of $[n]$ in which any two distinct members share at most one
element,

$$\inf\{k \in \mathbb N : \text{there is } c : \mathcal H \to [k] \text{ with }
c(e_1) \ne c(e_2) \text{ whenever } e_1 \ne e_2 \text{ and } e_1 \cap e_2 \ne \emptyset\} \le n,$$

where $\inf \emptyset = 0$. Members of $\mathcal H$ may be empty or have one element. The
left-hand side is the chromatic index $\chi'(\mathcal H)$, so this is the bound
$\chi'(\mathcal H) \le n$ of Theorem 1.1.

Source: [D. Y. Kang, T. Kelly, D. Kühn, A. Methuku and D. Osthus, *A proof of the Erdős–Faber–Lovász
conjecture* (Theorem 1.1)][kang2023efl]. -/
theorem eventually_sInf_le_of_eflFinite (h : EFLFiniteStatement) :
    ∀ᶠ n in atTop, ∀ 𝓗 : Set (Set (Fin n)), 𝓗.Pairwise (fun e₁ e₂ => (e₁ ∩ e₂).Subsingleton) →
      sInf {k : ℕ | ∃ c : 𝓗 → Fin k, ∀ e₁ e₂ : 𝓗, e₁ ≠ e₂ →
        ((e₁ : Set (Fin n)) ∩ e₂).Nonempty → c e₁ ≠ c e₂} ≤ n :=
  eventually_sInf_le_of_eventually_edgeColorable h

end MathlibExt.Combinatorics.LinearHypergraph.ErdosFaberLovasz
