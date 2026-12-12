/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.SimpleGraph.ChromaticDirectedPath
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Order.PiLex

/-!
# Monochromatic directed paths in arc-colored tournaments

If color $i$ has no path with $k_i$ edges, its underlying graph is $k_i$-colorable by the
Gallai–Hasse–Roy–Vitaver theorem. The tuple of vertex colors distinguishes the vertices of a
tournament, giving the product bound. Conversely, order a box of color tuples lexicographically
and label each arc by the first increasing coordinate at which its endpoints differ. On a path
of color $i$ that coordinate strictly increases. Restricting the box to any prescribed smaller
order keeps the same obstruction.
-/

namespace Digraph

variable {V ι : Type*}

/-- **One color class of an arc-colored digraph.** Given a color for each arc of a digraph $D$,
the subgraph of color $i$ keeps the vertex set and retains just the arcs assigned $i$.

Source: A. Gyárfás and J. Lehel, *A Ramsey-type problem in directed and bipartite graphs*,
[proof of Theorem 1, pp. 299–300](https://users.renyi.hu/~gyarfas/Cikkek/04_GyarfasLehel_ARamseyTypeProblemInDirectedAndBipartiteGraphs.pdf#page=1),
uses the single-color subgraph of a tournament; the definition here permits any digraph. -/
@[expose] public def arcColorClass (D : Digraph V) (c : ∀ u v, D.Adj u v → ι) (i : ι) :
    Digraph V := ⟨fun u v => ∃ h : D.Adj u v, c u v h = i⟩

/-- **Tournament forcing for color-specific directed paths.** For positive target lengths $k_i$,
an order $n$ is forcing if every tournament on $n$ labelled vertices under every arc coloring
with the given palette has a directed path of some color $i$ with exactly $k_i$ edges. The
vertices of a path are distinct; the palette need not be used surjectively.

Source: A. Gyárfás and J. Lehel, *A Ramsey-type problem in directed and bipartite graphs*,
[Theorem 1, p. 299](https://users.renyi.hu/~gyarfas/Cikkek/04_GyarfasLehel_ARamseyTypeProblemInDirectedAndBipartiteGraphs.pdf#page=1). -/
@[expose] public def TournamentForcesPaths {r : ℕ} (k : Fin (r + 1) → ℕ+) (n : ℕ) : Prop :=
  ∀ (T : Digraph (Fin n)), (⊤ : SimpleGraph (Fin n)).IsOrientation T.Adj →
    ∀ c : ∀ u v, T.Adj u v → Fin (r + 1),
      ∃ i, ∃ p ∈ (T.arcColorClass c i).paths, p.length = (k i : ℕ) + 1

private lemma colorable_of_no_path [Finite V] (D : Digraph V) (k : ℕ)
    (h : ∀ p ∈ D.paths, p.length ≠ k + 1) : D.toSimpleGraphInclusive.Colorable k := by
  obtain ⟨p, hp, hχ⟩ := D.exists_path_ge_chromaticNumber
  apply SimpleGraph.chromaticNumber_le_iff_colorable.mp
  refine hχ.trans (Nat.cast_le.mpr ?_)
  by_contra! hlt
  have htake : p.take (k + 1) ∈ D.paths :=
    ⟨hp.1.take _, hp.2.sublist (List.take_sublist ..)⟩
  exact h _ htake (by simp [List.length_take, Nat.min_eq_left hlt])

private lemma force_above {r n : ℕ} (k : Fin (r + 1) → ℕ+)
    (hn : (∏ i, (k i : ℕ)) < n) : TournamentForcesPaths k n := by
  classical
  intro T hT c
  by_contra! avoid
  let color (i) := (colorable_of_no_path (T.arcColorClass c i) (k i) (avoid i)).some
  let code (v : Fin n) (i : Fin (r + 1)) := color i v
  have sep {u v : Fin n} (h : T.Adj u v) : code u ≠ code v := by
    intro e
    let i := c u v h
    have adj : (T.arcColorClass c i).toSimpleGraphInclusive.Adj u v :=
      ⟨(hT.1 _ _ h).ne, Or.inl ⟨h, rfl⟩⟩
    exact (color i).valid adj (congrFun e i)
  have inj : Function.Injective code := by
    intro u v e
    by_contra hne
    rcases hT.2 u v hne with h | h
    · exact sep h.1 e
    · exact sep h.1 e.symm
  have hcard := Fintype.card_le_of_injective code inj
  simp only [Fintype.card_fin, Fintype.card_pi] at hcard
  omega

/-- **A transitive tournament avoiding prescribed monochromatic paths.** Given a nonempty palette
with positive integers $k_i$, for each $n\le\prod_i k_i$ there is a transitively oriented
$n$-vertex tournament and an arc coloring such that every path of color $i$ has at most $k_i$
vertices, hence fewer than $k_i$ edges.

Source: A. Gyárfás and J. Lehel, *A Ramsey-type problem in directed and bipartite graphs*,
[remark after Theorem 1, p. 299](https://users.renyi.hu/~gyarfas/Cikkek/04_GyarfasLehel_ARamseyTypeProblemInDirectedAndBipartiteGraphs.pdf#page=1),
constructs the full product; the smaller orders are restrictions of that tournament. -/
public theorem exists_transitive_tournament_path_bounds {r n : ℕ} (k : Fin (r + 1) → ℕ+)
    (hn : n ≤ ∏ i, (k i : ℕ)) :
    ∃ T : Digraph (Fin n), (⊤ : SimpleGraph (Fin n)).IsOrientation T.Adj ∧
      IsTrans (Fin n) T.Adj ∧ ∃ c : ∀ u v, T.Adj u v → Fin (r + 1),
        ∀ i, ∀ p ∈ (T.arcColorClass c i).paths, p.length ≤ k i := by
  classical
  obtain ⟨e⟩ : Nonempty (Fin n ↪ (∀ i, Fin (k i : ℕ))) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hn)
  let T : Digraph (Fin n) := ⟨fun u v => toLex (e u) < toLex (e v)⟩
  have orient : (⊤ : SimpleGraph (Fin n)).IsOrientation T.Adj := by
    refine ⟨fun u v h eq => (lt_irrefl (toLex (e u))) (eq ▸ h), fun u v huv => ?_⟩
    have ne : toLex (e u) ≠ toLex (e v) := fun he => huv (e.injective (toLex.injective he))
    rcases lt_or_gt_of_ne ne with h | h
    · exact Or.inl ⟨h, h.asymm⟩
    · exact Or.inr ⟨h, h.asymm⟩
  have diff {u v} (h : T.Adj u v) :
      ∃ i, (∀ j < i, e u j = e v j) ∧ e u i < e v i := h
  let c (u v) (h : T.Adj u v) := (diff h).choose
  refine ⟨T, orient, ⟨fun _ _ _ h₁ h₂ => lt_trans h₁ h₂⟩, c, ?_⟩
  intro i p hp
  let coord (v : Fin n) := e v i
  have inc {u v} (h : (T.arcColorClass c i).Adj u v) : coord u < coord v := by
    obtain ⟨h, rfl⟩ := h
    exact (diff h).choose_spec.2
  have hc : (p.map coord).IsChain (· < ·) :=
    (List.isChain_map coord).2 (hp.1.imp fun _ _ huv => inc huv)
  simpa using List.Nodup.length_le_card ((List.isChain_iff_pairwise.mp hc).imp ne_of_lt)

/-- **Sharp multicolor path Ramsey bound for tournaments.** Fix a nonempty finite palette with
positive edge lengths $k_i$. Every arc coloring of every $n$-vertex tournament contains a
directed path of color $i$ with $k_i$ edges for some $i$ if and only if $n>\prod_i k_i$.

Source: A. Gyárfás and J. Lehel, *A Ramsey-type problem in directed and bipartite graphs*,
[Theorem 1 and sharpness remark, pp. 299–300](https://users.renyi.hu/~gyarfas/Cikkek/04_GyarfasLehel_ARamseyTypeProblemInDirectedAndBipartiteGraphs.pdf#page=1).
The all-orders equivalence includes restrictions of the example below the threshold. -/
public theorem tournamentForcesPaths_iff {r n : ℕ} (k : Fin (r + 1) → ℕ+) :
    TournamentForcesPaths k n ↔ (∏ i, (k i : ℕ)) < n := by
  refine ⟨fun h => ?_, force_above k⟩
  by_contra! hn
  obtain ⟨T, hT, _, c, bound⟩ := exists_transitive_tournament_path_bounds k hn
  obtain ⟨i, p, hp, len⟩ := h T hT c
  have := bound i p hp
  omega

end Digraph
