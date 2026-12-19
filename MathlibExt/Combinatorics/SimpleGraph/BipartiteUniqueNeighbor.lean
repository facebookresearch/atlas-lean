/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Bipartite

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

/-!
# Unique neighbours in bipartite vertex expanders

For a finite simple graph with decidable adjacency and disjoint bipartition parts `L` and `R`,
write `N(S)` and `U(S)` for the vertices in `R` adjacent to at least one and exactly one vertex
of `S ⊆ L`, respectively. If each left degree is at most `c`, counting the edges out of `S`
gives `2 * |N(S)| ≤ |U(S)| + c * |S|`, so an expansion bound `α * |S| ≤ |N(S)|` gives
`(2 * α - c) * |S| ≤ |U(S)|` over the reals. In the `c`-left-regular case, if `γ ≥ 0`,
`ε < 1/2`, and `c * (1 - ε) * |S| ≤ |N(S)|` whenever `|S| ≤ γ * |L|`, then
`c * (1 - 2 * ε) * |S| ≤ |U(S)|` for every such `S`.

## References

* Venkatesan Guruswami, Atri Rudra, and Madhu Sudan,
  [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
  draft of 26 August 2025, Definitions 11.2.1–11.2.2 (p. 204), Definition 11.3.3 (p. 212),
  and Lemma 11.3.4 (pp. 212–213). The bounded-degree form uses the same incidence count.
* Michael Sipser and Daniel A. Spielman, *Expander Codes*, IEEE Transactions on Information
  Theory 42(6) (1996), pp. 1710–1722, proof of Theorem 10 (p. 1714), for the related count
  in the parity-check decoding argument.
-/

public section

open Finset

/-- **Counting positive and unit weights.** For a finite set $s$ and a natural-number weight
$g$ on its elements, twice the number of elements of $s$ with positive weight is at most the
number of elements of $s$ with weight exactly one plus the total weight $\sum_{i\in s} g(i)$. -/
theorem Finset.two_mul_card_filter_pos_le {ι : Type*} (s : Finset ι) (g : ι → ℕ) :
    2 * (s.filter fun i => 0 < g i).card ≤ (s.filter fun i => g i = 1).card + ∑ i ∈ s, g i := by
  -- An element contributes one if its weight is one, and at least two if it is larger.
  have hweight (i : ι) :
      2 * (if 0 < g i then 1 else 0) ≤ (if g i = 1 then 1 else 0) + g i := by
    split_ifs <;> omega
  simpa only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_boole, Nat.cast_id]
    using (Finset.sum_le_sum (s := s) fun i _ => hweight i)

namespace SimpleGraph

/-- **Unique-neighbour lemma for bipartite vertex expanders.** Let `G` be a finite simple graph
with decidable adjacency, bipartite with parts `L` and `R`. For `S ⊆ L`, `N(S)` consists of the
vertices of `R` adjacent to at least one vertex of `S`, and `U(S)` consists of those adjacent to
exactly one. Both are empty for `S = ∅`; any vertices outside `L ∪ R` are isolated and not counted.

* If every vertex in `L` has degree at most `c`, then `2 * |N(S)| ≤ |U(S)| + c * |S|` in `ℕ`.
  For every real `α`, `α * |S| ≤ |N(S)|` then implies `(2 * α - c) * |S| ≤ |U(S)|` in `ℝ`.
* If every vertex in `L` has degree `c`, `γ ≥ 0`, `ε < 1/2`, and every `S ⊆ L` with
  `|S| ≤ γ * |L|` satisfies `c * (1 - ε) * |S| ≤ |N(S)|`, then every such `S` satisfies
  `c * (1 - 2 * ε) * |S| ≤ |U(S)|`. The size cutoff and both bounds in this clause are real.

Source for the regular case: Venkatesan Guruswami, Atri Rudra, and Madhu Sudan,
*Essential Coding Theory*, 26 August 2025 draft, §11.3.1, Lemma 11.3.4 (pp. 212–213). -/
theorem unique_neighbor_expansion {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {L R : Finset V} (hb : G.IsBipartiteWith (L : Set V) (R : Set V))
    (c : ℕ) :
    let d (S : Finset V) (v : V) := (S.bipartiteBelow G.Adj v).card
    let N (S : Finset V) := R.filter (fun v => 0 < d S v)
    let U (S : Finset V) := R.filter (fun v => d S v = 1)
    ((∀ v ∈ L, G.degree v ≤ c) → ∀ S ⊆ L,
      2 * (N S).card ≤ (U S).card + c * S.card ∧
        ∀ α : ℝ, α * S.card ≤ (N S).card → (2 * α - c) * S.card ≤ (U S).card) ∧
    ((∀ v ∈ L, G.degree v = c) → ∀ γ ε : ℝ, 0 ≤ γ → ε < 1 / 2 →
      (∀ S ⊆ L, (S.card : ℝ) ≤ γ * L.card → (c : ℝ) * (1 - ε) * S.card ≤ (N S).card) →
      ∀ S ⊆ L, (S.card : ℝ) ≤ γ * L.card → (c : ℝ) * (1 - 2 * ε) * S.card ≤ (U S).card) := by
  intro d N U
  have hbounded (hdeg : ∀ v ∈ L, G.degree v ≤ c) (S : Finset V) (hSL : S ⊆ L) :
      2 * (N S).card ≤ (U S).card + c * S.card := by
    have hcount : ∑ v ∈ R, d S v ≤ c * S.card := calc
      _ = ∑ v ∈ S, (R.bipartiteAbove G.Adj v).card :=
        (Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow G.Adj).symm
      _ ≤ ∑ _v ∈ S, c := Finset.sum_le_sum fun v hv => by
        rw [← isBipartiteWith_bipartiteAbove hb (hSL hv), card_neighborFinset_eq_degree]
        exact hdeg v (hSL hv)
      _ = _ := by simp [Nat.mul_comm]
    have hsum : 2 * (N S).card ≤ (U S).card + ∑ v ∈ R, d S v :=
      Finset.two_mul_card_filter_pos_le R (d S)
    exact hsum.trans (Nat.add_le_add_left hcount _)
  have hexp (hdeg : ∀ v ∈ L, G.degree v ≤ c) (S : Finset V) (hSL : S ⊆ L) (α : ℝ)
      (hN : α * S.card ≤ (N S).card) : (2 * α - c) * S.card ≤ (U S).card := by
    have h : 2 * ((N S).card : ℝ) ≤ (U S).card + (c : ℝ) * S.card := by
      exact_mod_cast hbounded hdeg S hSL
    nlinarith only [h, hN]
  refine ⟨fun hdeg S hSL => ⟨hbounded hdeg S hSL, hexp hdeg S hSL⟩, ?_⟩
  intro hreg γ ε _hγ _hε hN S hSL hS
  calc
    (c : ℝ) * (1 - 2 * ε) * S.card = (2 * ((c : ℝ) * (1 - ε)) - c) * S.card := by ring
    _ ≤ (U S).card := hexp (fun v hv => (hreg v hv).le) S hSL _ (hN S hSL hS)

end SimpleGraph
