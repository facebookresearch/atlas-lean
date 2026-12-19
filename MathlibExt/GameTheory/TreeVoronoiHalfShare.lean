/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The one-round Voronoi game on a tree

Each player claims a distinct vertex. Every vertex, including both claimed ones, is worth
one point; the players share it equally when the two graph distances agree.
-/

@[expose] public noncomputable section

namespace MathlibExt.GameTheory.TreeVoronoi

open SimpleGraph Finset

variable {V : Type*} (G : SimpleGraph V)

private def point (a b x : V) : ℚ :=
  if G.dist x a < G.dist x b then 1 else if G.dist x a = G.dist x b then 1 / 2 else 0

/-- **Score for a one-round Voronoi placement.**
On a finite connected unweighted simple graph, put the two facilities at distinct vertices
$a,b$. The rational score of $a$ sums one point for each vertex strictly nearer $a$, half a
point for each vertex equally near both sites, and zero otherwise. Distances count edges.

Source: Gerbner, Mészáros, Pálvölgyi, Pokrovskiy and Rote,
[*Advantage in the discrete Voronoi game*](https://arxiv.org/pdf/1303.0523v1), 3 March 2013,
§1, scoring rule, specialized to one round. -/
def score [Fintype V] (a b : V) : ℚ := ∑ x, (if G.dist x a < G.dist x b then 1
  else if G.dist x a = G.dist x b then 1 / 2 else 0 : ℚ)

private lemma total [Fintype V] (a b : V) : score G a b + score G b a = Fintype.card V := by
  unfold score; rw [← sum_add_distrib]
  calc
    _ = ∑ _ : V, (1 : ℚ) := by
      apply sum_congr rfl; intro x _
      rcases lt_trichotomy (G.dist x a) (G.dist x b) with h | h | h
      · simp [h, h.not_gt, h.ne']
      · norm_num [h]
      · simp [h, h.not_gt, h.ne']
    _ = _ := by simp

/-- **Branch across a tree edge.**
In a finite tree with adjacent vertices $a,b$, the branch from $a$ toward $b$ consists of all
vertices still reachable from $b$ after deleting the edge $ab$. Its size counts vertices, not
edges. In particular the branch contains $b$ but not $a$.

Source: Gerbner, Mészáros, Pálvölgyi, Pokrovskiy and Rote,
[*Advantage in the discrete Voronoi game*](https://arxiv.org/pdf/1303.0523v1), 3 March 2013,
§4, proof of Proposition 5, the two sides of an edge. -/
def branch [Fintype V] (a b : V) : Finset V := by
  classical exact univ.filter fun x => (G.deleteEdges {s(a, b)}).Reachable b x

private lemma mem_branch [Fintype V] {a b x : V} :
    x ∈ branch G a b ↔ (G.deleteEdges {s(a, b)}).Reachable b x := by classical simp [branch]

variable {G}

private lemma cut_distance (T : G.IsTree) {a b x y : V}
    (h : ¬ (G.deleteEdges {s(a, b)}).Reachable x y) :
    G.dist x y = G.dist x a + G.dist a y := by
  classical
  obtain ⟨p, hp⟩ := T.connected.exists_walk_length_eq_dist x y
  have hm := p.fst_mem_support_of_mem_edges (p.mem_edges_of_not_reachable_deleteEdges h)
  have he := congrArg Walk.length (p.take_spec hm)
  rw [Walk.length_append, hp] at he
  have h₁ := dist_le (p.takeUntil a hm)
  have h₂ := dist_le (p.dropUntil a hm)
  exact le_antisymm T.connected.dist_triangle (by omega)

private lemma inside_outside [Fintype V] (T : G.IsTree) {a b : V} (hab : G.Adj a b) (x : V) :
    (x ∈ branch G a b → G.dist x a = G.dist x b + 1) ∧
    (x ∉ branch G a b → G.dist x b = G.dist x a + 1) := by
  have hbridge := isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp T.isAcyclic hab)
  constructor
  · intro hx
    have hno : ¬ (G.deleteEdges {s(b, a)}).Reachable x a := by
      rw [Sym2.eq_swap (a := b) (b := a)]
      exact fun h => hbridge (h.symm.trans ((mem_branch G).mp hx).symm)
    rw [cut_distance T hno, dist_eq_one_iff_adj.mpr hab.symm]
  · intro hx
    have hno : ¬ (G.deleteEdges {s(a, b)}).Reachable x b :=
      fun h => hx ((mem_branch G).mpr h.symm)
    rw [cut_distance T hno, dist_eq_one_iff_adj.mpr hab]

-- Every legal reply lies in one of the branches. Take the first edge of a shortest walk.
private lemma entry [Fintype V] (T : G.IsTree) {a r : V} (hr : a ≠ r) :
    ∃ b, G.Adj a b ∧ r ∈ branch G a b := by
  obtain ⟨p, hp⟩ := T.connected.exists_walk_length_eq_dist a r
  cases p with
  | nil => exact (hr rfl).elim
  | @cons a b r hab p =>
    refine ⟨b, hab, ?_⟩
    by_contra hout
    have he := (inside_outside T hab r).2 hout
    rw [dist_comm (u := r) (v := b), dist_comm (u := r) (v := a)] at he
    have := dist_le p
    simp only [Walk.length_cons] at hp
    omega

/-- **Adjacent facilities split the tree along their edge.**
In a finite unweighted tree, let the two players occupy the endpoints $a,b$ of an edge. The
score of $b$, awarding half a point to each player at a distance tie, is exactly the number
of vertices in the component of $b$ after deleting $ab$.

Source: Gerbner, Mészáros, Pálvölgyi, Pokrovskiy and Rote,
[*Advantage in the discrete Voronoi game*](https://arxiv.org/pdf/1303.0523v1), 3 March 2013,
§4, proof of Proposition 5, adjacent-site case. -/
theorem edge_score [Fintype V] (T : G.IsTree) {a b : V} (hab : G.Adj a b) :
    score G b a = (branch G a b).card := by
  classical
  change (∑ x, point G b a x) = _
  calc
    _ = ∑ x, if x ∈ branch G a b then (1 : ℚ) else 0 := by
      apply sum_congr rfl; intro x _
      by_cases hx : x ∈ branch G a b
      · simp [point, (inside_outside T hab x).1 hx, hx]
      · simp [point, (inside_outside T hab x).2 hx, hx]
    _ = _ := by rw [sum_boole]; simp

-- If the reply is in this branch, every vertex outside it strictly prefers the opening.
private lemma bound [Fintype V] (T : G.IsTree) {a b r : V} (hab : G.Adj a b)
    (hr : r ∈ branch G a b) : score G r a ≤ (branch G a b).card := by
  classical
  have hne : a ≠ r := by
    intro he; subst r
    have := (inside_outside T hab a).1 hr; simp at this
  have hd := T.connected.pos_dist_of_ne hne
  change (∑ x, point G r a x) ≤ _
  calc
    _ ≤ ∑ x, if x ∈ branch G a b then (1 : ℚ) else 0 := by
      apply sum_le_sum; intro x _
      by_cases hx : x ∈ branch G a b
      · simp only [ite_eq_left hx, point]; split_ifs <;> norm_num
      · have hn : ¬ (G.deleteEdges {s(a, b)}).Reachable x r := fun h =>
          hx ((mem_branch G).mpr (((mem_branch G).mp hr).trans h.symm))
        have he := cut_distance T hn
        have hlt : G.dist x a < G.dist x r := by omega
        simp [point, hx, hlt.not_gt, hlt.ne']
    _ = _ := by rw [sum_boole]; simp

/-- **Best reply takes a largest branch.**
Given a finite unweighted tree with at least two vertices and any opening vertex $a$, there
is a neighbor $b$ whose branch after cutting $ab$ is largest among the branches at $a$.
Playing $b$ scores exactly that many points and no distinct reply scores more, with a tied
vertex worth half a point to each player.

Source: Gerbner, Mészáros, Pálvölgyi, Pokrovskiy and Rote,
[*Advantage in the discrete Voronoi game*](https://arxiv.org/pdf/1303.0523v1), 3 March 2013,
§4, proof of Proposition 5; exact best-reply formulation proved here. -/
theorem exists_best_neighbor [Fintype V] [Nontrivial V] (T : G.IsTree) (a : V) :
    ∃ b, G.Adj a b ∧ (∀ u, G.Adj a u → (branch G a u).card ≤ (branch G a b).card) ∧
      score G b a = (branch G a b).card ∧ ∀ r ≠ a, score G r a ≤ score G b a := by
  classical
  obtain ⟨r, hr⟩ := exists_ne a
  obtain ⟨v, hv, _⟩ := entry T hr.symm
  let N := univ.filter (G.Adj a)
  have hv' : v ∈ N := by simpa [N] using hv
  obtain ⟨b, hb, hm⟩ := N.exists_max_image (fun u => (branch G a u).card) ⟨v, hv'⟩
  have hb' : G.Adj a b := by simpa [N] using hb
  have hmax (u) (h : G.Adj a u) := hm u (show u ∈ N by simpa [N] using h)
  refine ⟨b, hb', hmax, edge_score T hb', fun r hr => ?_⟩
  obtain ⟨u, hu, hru⟩ := entry T hr.symm
  rw [edge_score T hb']; exact (bound T hu hru).trans (by exact_mod_cast hmax u hu)

private def potential [Fintype V] (G : SimpleGraph V) (a : V) : ℚ := ∑ x, (G.dist x a : ℚ)

private lemma change_potential [Fintype V] (T : G.IsTree) {a b : V} (hab : G.Adj a b) :
    potential G b - potential G a = Fintype.card V - 2 * score G b a := by
  classical
  have hv (x : V) : (G.dist x b : ℚ) - G.dist x a = 1 - 2 * point G b a x := by
    by_cases hx : x ∈ branch G a b
    · rw [(inside_outside T hab x).1 hx]; simp [point, (inside_outside T hab x).1 hx]; ring
    · rw [(inside_outside T hab x).2 hx]; simp [point, (inside_outside T hab x).2 hx]
  change (∑ x, (G.dist x b : ℚ)) - ∑ x, (G.dist x a : ℚ) = _
  rw [← sum_sub_distrib, sum_congr rfl (fun x _ => hv x), sum_sub_distrib, ← mul_sum]
  simp [score, point]

private lemma reverse_branch [Fintype V] (T : G.IsTree) {a b x : V} (hab : G.Adj a b)
    (hx : x ∉ branch G a b) : x ∈ branch G b a := by
  by_contra hn
  have := (inside_outside T hab x).2 hx
  have := (inside_outside T hab.symm x).2 hn
  omega

-- Across any edge, an opponent can guarantee at least the smaller of the two sides.
private lemma counter [Fintype V] (T : G.IsTree) {a b : V} (hab : G.Adj a b) (u : V) :
    ∃ v ≠ u, score G u v ≤ max (score G a b) (score G b a) := by
  by_cases hu : u ∈ branch G a b
  · refine ⟨a, ?_, (bound T hab hu).trans (by rw [← edge_score T hab]; exact le_max_right ..)⟩
    rintro rfl; have := (inside_outside T hab a).1 hu; simp at this
  · have hu' := reverse_branch T hab hu
    refine ⟨b, ?_, (bound T hab.symm hu').trans ?_⟩
    · rintro rfl; have := (inside_outside T hab.symm b).1 hu'; simp at this
    · rw [← edge_score T hab.symm]; exact le_max_left ..

/-- **An optimal opening at a distance-sum minimizer secures half the tree.**
On any finite unweighted tree with at least two vertices, the first player can choose a vertex
$c$ minimizing the sum of the graph distances to all vertices. Each branch at $c$ contains at
most half the vertices. Against every distinct reply
$r$, the first player scores at least half the vertex count, splitting distance ties evenly.
Moreover every alternative opening $u$ admits a distinct reply $v$ that leaves $u$ no more
points than the worst reply to $c$ leaves $c$.

Source: Gerbner, Mészáros, Pálvölgyi, Pokrovskiy and Rote,
[*Advantage in the discrete Voronoi game*](https://arxiv.org/pdf/1303.0523v1), 3 March 2013,
§4, Proposition 5, one round only; Proposition 5 cites S. Teramoto, E. D. Demaine and
R. Uehara, *The Voronoi game on graphs and its complexity*, J. Graph Algorithms Appl. 15(4)
(2011), §6, for playing a median vertex (a minimizer of the distance sum) (not read;
unverified). -/
theorem exists_optimal_centroid [Fintype V] [Nontrivial V] (T : G.IsTree) :
    ∃ c : V, (∀ w, (∑ x, (G.dist x c : ℚ)) ≤ ∑ x, (G.dist x w : ℚ)) ∧
      (∀ b, G.Adj c b → 2 * (branch G c b).card ≤ Fintype.card V) ∧
      (∀ r ≠ c, (Fintype.card V : ℚ) / 2 ≤ score G c r) ∧
      ∀ u, ∃ v ≠ u, ∀ r ≠ c, score G u v ≤ score G c r := by
  classical
  obtain ⟨c, _, hm⟩ := univ.exists_min_image (potential G) univ_nonempty
  have half (b) (hb : G.Adj c b) : 2 * score G b c ≤ Fintype.card V := by
    have h := hm b (mem_univ _); linarith [change_potential T hb]
  obtain ⟨b, hb, _, _, hmax⟩ := exists_best_neighbor T c
  have worst (r) (hr : r ≠ c) : score G c b ≤ score G c r := by
    linarith [hmax r hr, total G c r, total G c b]
  have he := half b hb
  refine ⟨c, fun w => hm w (mem_univ w), fun v hv => ?_, fun r hr => ?_, fun u => ?_⟩
  · have := half v hv; rw [edge_score T hv] at this; exact_mod_cast this
  · linarith [worst r hr, total G c b]
  · obtain ⟨v, hv, h⟩ := counter T hb u
    have hle : score G b c ≤ score G c b := by linarith [total G c b]
    rw [max_eq_left hle] at h
    exact ⟨v, hv, fun r hr => h.trans (worst r hr)⟩

/-- **Sharpness at a balanced edge.**
Let a finite unweighted tree have an edge $ab$ whose deletion leaves half the vertices on
the side of $b$. For any first placement $u$, the second player has a distinct reply leaving
the opener with at most half the total vertex count. Together with the centroid guarantee
this makes the one-round value exactly half, when equidistant vertices are shared equally.

Source: Gerbner, Mészáros, Pálvölgyi, Pokrovskiy and Rote,
[*Advantage in the discrete Voronoi game*](https://arxiv.org/pdf/1303.0523v1), 3 March 2013,
§4, Proposition 5, balanced-edge tightness. -/
theorem balanced_edge_upper [Fintype V] (T : G.IsTree) {a b : V} (hab : G.Adj a b)
    (he : 2 * (branch G a b).card = Fintype.card V) (u : V) :
    ∃ v ≠ u, score G u v ≤ (Fintype.card V : ℚ) / 2 := by
  obtain ⟨v, hv, h⟩ := counter T hab u
  have h₁ : 2 * score G b a = Fintype.card V := by rw [edge_score T hab]; exact_mod_cast he
  have h₂ := total G a b
  exact ⟨v, hv, h.trans (max_le (by linarith) (by linarith))⟩

end MathlibExt.GameTheory.TreeVoronoi
