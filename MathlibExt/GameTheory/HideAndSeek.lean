/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.KonigMatchingCover
public import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Positivity

/-! # The line–edge Hide and Seek game of a finite bipartite graph

Vertices index the rows and columns of a zero-one matrix, and edges its marked cells. The payoff
is one if the chosen vertex belongs to the chosen edge and zero otherwise.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft of 13 December 2016, §3.2, pp. 59–62, describes the line-versus-marked-cell
game and the cover and matching strategies. The finite bipartite vertex–edge incidence model
is used here.
-/

public section

namespace MathlibExt.GameTheory.HideAndSeek

open SimpleGraph Convexity Finset
open MathlibExt.Combinatorics.SimpleGraph.KonigMatchingCoverWanted (konig_matching_cover_general)

variable {V : Type*} {G : SimpleGraph V}

private theorem endpoint {C : Set V} (hC : G.IsVertexCover C) {e : Sym2 V} (he : e ∈ G.edgeSet) :
    ∃ v ∈ C, v ∈ e := by
  obtain ⟨x, y⟩ := e
  rcases hC (G.mem_edgeSet.mp he) with hx | hy
  · exact ⟨x, hx, Sym2.mem_iff.mpr (.inl rfl)⟩
  · exact ⟨y, hy, Sym2.mem_iff.mpr (.inr rfl)⟩

private theorem same_edge {M : G.Subgraph} (hm : M.IsMatching) {e f : Sym2 V}
    (he : e ∈ M.edgeSet) (hf : f ∈ M.edgeSet) {v : V} (hve : v ∈ e) (hvf : v ∈ f) : e = f := by
  have ha : M.Adj v hve.other := Subgraph.mem_edgeSet.mp ((Sym2.other_spec hve).symm ▸ he)
  have hb : M.Adj v hvf.other := Subgraph.mem_edgeSet.mp ((Sym2.other_spec hvf).symm ▸ hf)
  calc e = s(v, hve.other) := (Sym2.other_spec hve).symm
       _ = s(v, hvf.other) := congrArg _ (hm.eq_of_adj_left ha hb)
       _ = f := Sym2.other_spec hvf

private theorem weak_duality [Finite V] {M : G.Subgraph} {C : Set V} (hm : M.IsMatching)
    (hc : G.IsVertexCover C) : M.edgeSet.ncard ≤ C.ncard := by
  classical
  have pick (e : M.edgeSet) := endpoint hc (M.edgeSet_subset e.property)
  let f (e : M.edgeSet) : C := ⟨(pick e).choose, (pick e).choose_spec.1⟩
  have touches (e : M.edgeSet) : (f e).val ∈ e.val := (pick e).choose_spec.2
  have inj : Function.Injective f := by
    intro a b hab
    exact Subtype.ext (same_edge hm a.property b.property (touches a) (hab ▸ touches b))
  simpa only [← Nat.card_coe_set_eq] using Nat.card_le_card_of_injective f inj

/-- **Minimum line-cover size equals maximum matching size.** In a finite bipartite graph
representing the marked entries of a zero-one matrix, any minimum vertex cover has as many
vertices as any maximum matching has edges. This also holds for a matrix without marked cells.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft of 13 December 2016, Lemma 3.2.5, p. 62, states the matching–cover equality
for a finite zero-one matrix. The finite bipartite graph formulation with specified
extremizers, including edgeless graphs, is proved here. -/
theorem cover_card_eq_matching_card [Finite V] (hb : G.IsBipartite)
    (C : Set V) (hc : G.IsVertexCover C) (hmin : ∀ D, G.IsVertexCover D → C.ncard ≤ D.ncard)
    (M : G.Subgraph) (hm : M.IsMatching) (hmax : ∀ N : G.Subgraph, N.IsMatching →
      N.edgeSet.ncard ≤ M.edgeSet.ncard) : C.ncard = M.edgeSet.ncard := by
  obtain ⟨N, D, hN, hD, eq⟩ := konig_matching_cover_general G hb
  exact ((hmin D hD).trans (eq ▸ hmax N hN)).antisymm (weak_duality hm hc)

variable [Fintype V]

/-- **Uniform optimal strategies for Hide and Seek.** On a finite bipartite board with at least
one marked cell, a seeker chooses one row or column and a hider chooses one marked cell. The
seeker scores one on an incidence and zero otherwise. Uniform play on any minimum line cover
$C$ guarantees at least $1/|C|$ against any mixed hiding strategy. Uniform play on any maximum
matching $M$ concedes at most $1/|M|$ against any mixed seeking strategy. Moreover $|C|=|M|$, so
the two guarantees meet.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft of 13 December 2016, §3.2, p. 59, gives the reciprocal cover and matching
guarantees; Lemma 3.2.5 and Corollary 3.2.6, p. 62, give equality of the sizes and
optimality of uniform play. The graph-incidence sums against arbitrary mixed opponents, for
a nonempty edge set, are verified here. -/
theorem uniform_optimal [Fintype G.edgeSet] (hb : G.IsBipartite) (hne : G.edgeSet.Nonempty)
    (C : Set V) (hc : G.IsVertexCover C) (hmin : ∀ D, G.IsVertexCover D → C.ncard ≤ D.ncard)
    (M : G.Subgraph) (hm : M.IsMatching) (hmax : ∀ N : G.Subgraph, N.IsMatching →
      N.edgeSet.ncard ≤ M.edgeSet.ncard) :
    C.ncard = M.edgeSet.ncard ∧
    (∀ q : StdSimplex ℝ G.edgeSet, 1 / (C.ncard : ℝ) ≤ ∑ e, q.weights e *
      ({v ∈ C | v ∈ e.val}.ncard / (C.ncard : ℝ))) ∧
    ∀ p : StdSimplex ℝ V, (∑ v, p.weights v *
      ({e ∈ M.edgeSet | v ∈ e}.ncard / (M.edgeSet.ncard : ℝ))) ≤ 1 / (M.edgeSet.ncard : ℝ) := by
  classical
  have same := cover_card_eq_matching_card hb C hc hmin M hm hmax
  obtain ⟨e₀, he₀⟩ := hne
  obtain ⟨v₀, hv₀, _⟩ := endpoint hc he₀
  have pos : 0 < (C.ncard : ℝ) := by exact_mod_cast (Set.ncard_pos (Set.toFinite _)).mpr ⟨v₀, hv₀⟩
  have pos' : 0 < (M.edgeSet.ncard : ℝ) := same ▸ pos
  refine ⟨same, fun q => ?_, fun p => ?_⟩
  · calc
      _ = ∑ e, q.weights e * (1 / (C.ncard : ℝ)) := by rw [← sum_mul, q.total_of_fintype, one_mul]
      _ ≤ _ := sum_le_sum fun e _ => by
        obtain ⟨v, hv, he⟩ := endpoint hc e.property
        have hone : 1 ≤ {x ∈ C | x ∈ e.val}.ncard :=
          (Set.ncard_pos (Set.toFinite _)).mpr ⟨v, hv, he⟩
        exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by exact_mod_cast hone) pos.le)
          (q.weights_nonneg e)
  · calc
      _ ≤ ∑ v, p.weights v * (1 / (M.edgeSet.ncard : ℝ)) := sum_le_sum fun v _ => by
        have hone : {e ∈ M.edgeSet | v ∈ e}.ncard ≤ 1 := (Set.ncard_le_one (Set.toFinite _)).mpr
          fun e he f hf => same_edge hm he.1 hf.1 he.2 hf.2
        exact mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right (by exact_mod_cast hone) pos'.le) (p.weights_nonneg v)
      _ = _ := by rw [← sum_mul, p.total_of_fintype, one_mul]

end MathlibExt.GameTheory.HideAndSeek
