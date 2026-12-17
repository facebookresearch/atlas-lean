/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.LinearHypergraph.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Data.Set.Card
import MathlibExt.Combinatorics.LinearHypergraph.Reduction

/-!
# From finite edge colourings to colourings of set hypergraphs

The Erdős–Faber–Lovász theorem (D. Y. Kang, T. Kelly, D. Kühn, A. Methuku and D. Osthus,
*A proof of the Erdős–Faber–Lovász conjecture*, Ann. of Math. 198 (2023), 537–618) is stated
for hypergraphs given as sets of sets of vertices, possibly with empty or one-vertex edges, and
with linearity phrased as "any two distinct edges meet in a subsingleton". This file derives
that form from the finite form, for linear `Finset` hypergraphs all of whose edges have at
least two vertices.

## Main results

* `eventually_exists_coloring_of_eventually_edgeColorable`: if for all large $n$ every linear
  hypergraph on `Fin n` with edges of size at least two is $n$-edge-colourable, then for all
  large $n$ every linear set hypergraph on `Fin n` has an $n$-colouring of its edges.
* `eventually_sInf_le_of_eventually_edgeColorable`: the same conclusion phrased with the least
  number of colours, i.e. chromatic index at most $n$.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.LinearHypergraph

open Filter Finset

/-- **Colourings of set hypergraphs from colourings of finite hypergraphs.** Suppose that there is
$n_1$ such that for every $n \ge n_1$, every linear hypergraph on the vertex set $[n] = \{0, \dots,
n-1\}$ (any two distinct edges share at most one vertex) whose edges have at least two vertices
admits a proper edge colouring with colours in $[n]$. Then there is $n_0$ such that for every $n \ge
n_0$, every family $\mathcal H$ of subsets of $[n]$ in which any two distinct members share at most
one element has a map $c : \mathcal H \to [n]$ with $c(e_1) \ne c(e_2)$ for all distinct $e_1, e_2
\in \mathcal H$ with $e_1 \cap e_2 \ne \emptyset$. Members of $\mathcal H$ may be empty or have one
element.

This step is derived here. -/
theorem eventually_exists_coloring_of_eventually_edgeColorable
    (h : ∀ᶠ n in atTop, ∀ H : Finset (Finset (Fin n)), IsLinear H → (∀ e ∈ H, 2 ≤ #e) →
      EdgeColorable H n) :
    ∀ᶠ n in atTop, ∀ 𝓗 : Set (Set (Fin n)), 𝓗.Pairwise (fun e₁ e₂ => (e₁ ∩ e₂).Subsingleton) →
      ∃ c : 𝓗 → Fin n, ∀ e₁ e₂ : 𝓗, e₁ ≠ e₂ → ((e₁ : Set (Fin n)) ∩ e₂).Nonempty →
        c e₁ ≠ c e₂ := by
  filter_upwards [h] with n hn 𝓗 h𝓗
  classical
  let H : Finset (Finset (Fin n)) := Finset.univ.filter fun s => (s : Set (Fin n)) ∈ 𝓗
  have hlin : IsLinear H := by
    intro s hs t ht hst
    rw [Finset.mem_filter] at hs ht
    have hsub := h𝓗 hs.2 ht.2 fun h => hst (Finset.coe_injective h)
    rw [Finset.card_le_one]
    intro a ha b hb
    exact hsub (by simpa using ha) (by simpa using hb)
  have hcol := edgeColorable_of_forall_two_le_card (V := Fin n) (by simpa using hn) hlin
  rw [Fintype.card_fin] at hcol
  obtain ⟨c, hc⟩ := hcol
  refine ⟨fun e => c (Set.toFinite e.1).toFinset, fun e₁ e₂ hne hint => ?_⟩
  refine hc _ (by simp [H, e₁.2]) _ (by simp [H, e₂.2]) (fun heq => hne ?_) ?_
  · apply Subtype.ext
    simpa using congrArg (fun s : Finset (Fin n) => (s : Set (Fin n))) heq
  · obtain ⟨x, hx⟩ := hint
    exact ⟨x, by simpa using hx⟩

/-- **Chromatic index of set hypergraphs from colourings of finite hypergraphs.** Suppose that there
is $n_1$ such that for every $n \ge n_1$, every linear hypergraph on the vertex set $[n] = \{0,
\dots, n-1\}$ (any two distinct edges share at most one vertex) whose edges have at least two
vertices admits a proper edge colouring with colours in $[n]$. Then there is $n_0$ such that for
every $n \ge n_0$ and every family $\mathcal H$ of subsets of $[n]$ in which any two distinct
members share at most one element,

$$\inf\{k \in \mathbb N : \text{there is } c : \mathcal H \to [k] \text{ with }
c(e_1) \ne c(e_2) \text{ whenever } e_1 \ne e_2 \text{ and } e_1 \cap e_2 \ne \emptyset\} \le n,$$

where $\inf \emptyset = 0$; that is, the chromatic index of $\mathcal H$ is at most $n$. Members
of $\mathcal H$ may be empty or have one element.

This step is derived here. -/
theorem eventually_sInf_le_of_eventually_edgeColorable
    (h : ∀ᶠ n in atTop, ∀ H : Finset (Finset (Fin n)), IsLinear H → (∀ e ∈ H, 2 ≤ #e) →
      EdgeColorable H n) :
    ∀ᶠ n in atTop, ∀ 𝓗 : Set (Set (Fin n)), 𝓗.Pairwise (fun e₁ e₂ => (e₁ ∩ e₂).Subsingleton) →
      sInf {k : ℕ | ∃ c : 𝓗 → Fin k, ∀ e₁ e₂ : 𝓗, e₁ ≠ e₂ →
        ((e₁ : Set (Fin n)) ∩ e₂).Nonempty → c e₁ ≠ c e₂} ≤ n := by
  filter_upwards [eventually_exists_coloring_of_eventually_edgeColorable h] with n hn 𝓗 h𝓗
  exact Nat.sInf_le (hn 𝓗 h𝓗)

end MathlibExt.Combinatorics.LinearHypergraph
