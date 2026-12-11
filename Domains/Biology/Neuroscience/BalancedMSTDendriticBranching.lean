/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Convex.StrictConvexBetween
public import Mathlib.Combinatorics.SimpleGraph.Star
public import Mathlib.Data.Finset.Max
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Convex
import all CSLibExt.Algorithms.Lean.Graph.Prim.Exchange
import Mathlib.Tactic.Linarith

/-!
# Balanced minimum spanning trees for dendritic branching

A carrier and its parent are selected *together*. The wiring charge is for the new edge alone;
its conduction charge includes both that edge and the parent's entire route to the soma.
Theorems about the resulting tree below hold for every choice among tied minima.
-/

@[expose] public section

namespace DendriticBranching

open SimpleGraph

/-- **Attachment cost.**
Let `b` be a real balancing factor, `w` the proposed edge length, and `l` the parent's path length.
The new path length is `l + w`, so the score is `w + b * (l + w)`. The formula is defined for
all real inputs; the growth model uses nonnegative ones.

Sources:
Cuntz, Forstner, Borst & Häusser (2010), doi:10.1371/journal.pcbi.1000877,
Results, “Optimized graphs for implementing Cajal's laws”, Fig. 2A. -/
def attachmentCost (b w l : ℝ) : ℝ := w + b * (l + w)

/-- **Root-path length.**
Let `x` assign positions in a pseudometric space to labels, with root `r` and endpoint `p`.
List the intermediate labels in order from `p` back toward `r`. Sum the edge distances along
that route; an empty list denotes a direct connection of length `dist (x r) (x p)`.

Sources:
Cuntz et al. (2010), doi:10.1371/journal.pcbi.1000877, Fig. 2A (path length cost). -/
noncomputable def pathLength {ι E : Type*} [PseudoMetricSpace E] (x : ι → E) (r : ι) :
    List ι → ι → ℝ
  | [], p => dist (x r) (x p)
  | v :: vs, p => pathLength x r vs v + dist (x v) (x p)

/-- **Straight root path.**
Let `x` assign positions in a real normed space to labels, with root `r` and endpoint `p`.
List the intermediate labels from `p` back toward `r`. The direct route is straight. A longer
route is straight if its last parent lies on the closed root-to-endpoint segment and the route
to that parent is itself straight. Coincident positions are allowed, but backtracking is not.

Sources:
Geometric characterization derived here for the path length of Cuntz et al. (2010),
doi:10.1371/journal.pcbi.1000877, Fig. 2A. -/
def Straight {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (x : ι → E) (r : ι) :
    List ι → ι → Prop
  | [], _ => True
  | v :: vs, p => x v ∈ segment ℝ (x r) (x p) ∧ Straight x r vs v

/-- **Growth by balanced attachment.**
Number the root and carriers by `Fin n` and give their positions `x` in a pseudometric space.
Fix a root `r` and a nonnegative real factor `b`.
Start with only `r` visited, no edges, and empty routes. At each step choose a visited `v` and an
unvisited `p` minimizing the attachment cost among *all* such pairs. Add `p` and edge `{v,p}`;
store `v` followed by its old route as the parent list of `p`. Unvisited lists are never scored.
A state with every label visited is a completed run; ties are unrestricted.

Sources:
Cuntz et al. (2010), doi:10.1371/journal.pcbi.1000877, Results, Fig. 2A and Methods,
“Extended minimum spanning tree”. -/
inductive Growth {n : ℕ} {E : Type*} [PseudoMetricSpace E] (x : Fin n → E) (r : Fin n) (b : ℝ) :
    Finset (Fin n) → SimpleGraph (Fin n) → (Fin n → List (Fin n)) → Prop
  | start (hb : 0 ≤ b) : Growth x r b {r} ⊥ (fun _ => [])
  | attach {S G routes v p} (prev : Growth x r b S G routes) (hv : v ∈ S) (hp : p ∉ S)
      (least : ∀ a ∈ S, ∀ q ∉ S,
        attachmentCost b (dist (x v) (x p)) (pathLength x r (routes v) v) ≤
          attachmentCost b (dist (x a) (x q)) (pathLength x r (routes a) a)) :
      Growth x r b (insert p S) (G ⊔ edge v p) (Function.update routes p (v :: routes v))

section Metric

variable {n : ℕ} {E : Type*} [PseudoMetricSpace E] {x : Fin n → E} {r : Fin n} {b : ℝ}
    {S : Finset (Fin n)} {G : SimpleGraph (Fin n)} {routes : Fin n → List (Fin n)}

/-- **Distance bounds conduction length.**
Give labeled points positions in a pseudometric space and choose a root and an endpoint.
For every finite list of intermediate labels, root-to-endpoint distance is at most the sum of
distances on the route, including the direct and zero-length cases.

Sources:
Derived here by the triangle inequality for Cuntz et al. (2010),
doi:10.1371/journal.pcbi.1000877, Fig. 2A. -/
theorem dist_le_pathLength {ι : Type*} (y : ι → E) (root : ι) (vs : List ι) (p : ι) :
    dist (y root) (y p) ≤ pathLength y root vs p := by
  induction vs generalizing p with
  | nil => exact le_rfl
  | cons v vs ih => exact (dist_triangle _ (y v) _).trans (add_le_add_left (ih v) _)

private theorem root_state (h : Growth x r b S G routes) : r ∈ S ∧ routes r = [] := by
  induction h with
  | start => simp
  | @attach S G routes v p _ _ hp _ ih =>
    exact ⟨Finset.mem_insert_of_mem ih.1, (Function.update_of_ne (ne_of_mem_of_not_mem ih.1 hp)
      _ _).trans ih.2⟩

private theorem boundaries (h : Growth x r b S G routes) : ∀ u v, G.Adj u v → u ∈ S ∧ v ∈ S := by
  induction h with
  | start => simp
  | @attach S G routes v p _ hv _ _ ih =>
    intro a c hac
    rcases (sup_adj ..).mp hac with hold | hnew
    · exact ⟨Finset.mem_insert_of_mem (ih _ _ hold).1, Finset.mem_insert_of_mem (ih _ _ hold).2⟩
    · rcases ((edge_adj ..).mp hnew).1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [hv]

private theorem topology (h : Growth x r b S G routes) :
    G.IsAcyclic ∧ ∀ u ∈ S, G.Reachable r u := by
  induction h with
  | start => exact ⟨isAcyclic_bot, fun u hu => (Finset.mem_singleton.mp hu) ▸ .refl _⟩
  | @attach S G routes v p prev hv hp _ ih =>
    have hne : v ≠ p := ne_of_mem_of_not_mem hv hp
    have isolated : G.neighborSet p = ∅ := Set.eq_empty_iff_forall_notMem.mpr
      fun a ha => hp ((boundaries prev p a ha).1)
    refine ⟨ih.1.sup_edge_of_not_reachable (not_reachable_of_neighborSet_right_eq_empty hne
      isolated), ?_⟩
    intro u hu
    rcases Finset.mem_insert.mp hu with rfl | hu
    · have h : (edge v u).Adj v u := (edge_adj ..).mpr ⟨Or.inl ⟨rfl, rfl⟩, hne⟩
      exact ((ih.2 v hv).mono le_sup_left).trans ((sup_adj ..).mpr (Or.inr h)).reachable
    · exact (ih.2 u hu).mono le_sup_left

/-- **The completed arbor is a tree.**
Give a finite labeled point cloud in a pseudometric space and choose a root `r`.
Suppose a balanced growth run at its nonnegative factor has visited all labels.
Its graph is connected and acyclic, including the one-vertex case and arbitrary ties.

Sources:
Derived here for Cuntz et al. (2010), doi:10.1371/journal.pcbi.1000877, Fig. 2A. -/
theorem Growth.isTree (h : Growth x r b Finset.univ G routes) : G.IsTree := by
  let : Nonempty (Fin n) := ⟨r⟩
  obtain ⟨ha, hc⟩ := topology h
  exact ⟨⟨fun u v => ((hc u (Finset.mem_univ _)).symm).trans (hc v (Finset.mem_univ _))⟩, ha⟩

/-- **A completed run exists.**
Give finitely many labeled positions in a pseudometric space and choose a root label.
Assume the real balancing factor is nonnegative.
Some sequence of greedy attachments visits all labels.

Sources:
Finite minimization argument derived here for Cuntz et al. (2010),
doi:10.1371/journal.pcbi.1000877, Fig. 2A. -/
theorem exists_completedGrowth (x : Fin n → E) (r : Fin n) {b : ℝ} (hb : 0 ≤ b) :
    ∃ G routes, Growth x r b Finset.univ G routes := by
  classical
  suffices extend : ∀ k S G routes, n - S.card = k → Growth x r b S G routes →
      ∃ H paths, Growth x r b Finset.univ H paths from
    extend _ _ _ _ rfl (.start hb)
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro S G routes hk prev
    by_cases hfull : S = Finset.univ
    · exact ⟨G, routes, hfull ▸ prev⟩
    obtain ⟨q, hq⟩ : ∃ q, q ∉ S := by simpa [Finset.eq_univ_iff_forall] using hfull
    let pairs := S ×ˢ (Finset.univ \ S)
    let cost := fun e : Fin n × Fin n => attachmentCost b (dist (x e.1) (x e.2))
      (pathLength x r (routes e.1) e.1)
    have hmem (a p : Fin n) : (a, p) ∈ pairs ↔ a ∈ S ∧ p ∉ S := by simp [pairs]
    obtain ⟨⟨v, p⟩, hvp, hm⟩ := pairs.exists_min_image cost
      ⟨(r, q), (hmem r q).2 ⟨(root_state prev).1, hq⟩⟩
    obtain ⟨hv, hp⟩ := (hmem v p).1 hvp
    have hlt : S.card < n := by simpa using Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hfull)
    apply ih (n - (insert p S).card) _ _ _ _ rfl (.attach prev hv hp (fun a ha z hz =>
      hm (a, z) ((hmem a z).2 ⟨ha, hz⟩)))
    rw [Finset.card_insert_of_notMem hp]
    omega

/-- **Cable weight of an edge.**
Give `n` labeled points positions in a pseudometric space.
The cable weight of an unordered pair is the distance between its endpoints. A repeated endpoint
has weight zero. The sum of these weights over a tree's edges is its total cable length.

Sources:
Cuntz et al. (2010), doi:10.1371/journal.pcbi.1000877, Fig. 2A (wiring cost). -/
noncomputable def cableWeight (x : Fin n → E) : Sym2 (Fin n) → ℝ :=
  Sym2.lift ⟨fun u v => dist (x u) (x v), fun _ _ => dist_comm ..⟩

private theorem extendAtZero (h : Growth x r 0 S G routes) (H : SimpleGraph (Fin n))
    (ht : H.IsTree) : ∃ K : SimpleGraph (Fin n), K.IsTree ∧ G ≤ K ∧
      SimpleGraph.totalEdgeWeight (cableWeight x) K ≤
        SimpleGraph.totalEdgeWeight (cableWeight x) H := by
  induction h with
  | start => exact ⟨H, ht, bot_le, le_rfl⟩
  | @attach S G routes v p prev hv hp hm ih =>
    obtain ⟨T, hT, hGT, hc⟩ := ih
    obtain ⟨K, -, hK, hGK, hcost⟩ := SimpleGraph.respectedCut_exchange ⊤ T G (cableWeight x)
      (↑S) v p le_top hT hGT (by
        intro u w hadj
        exact ⟨fun _ => (boundaries prev u w hadj).2, fun _ => (boundaries prev u w hadj).1⟩)
      ⟨hv, hp, (top_adj ..).mpr (ne_of_mem_of_not_mem hv hp), by
        intro a q _ ha hq
        simpa [cableWeight, attachmentCost] using hm a ha q hq⟩
    exact ⟨K, hK, hGK, hcost.trans hc⟩

open Classical in
/-- **Zero balancing factor minimizes cable.**
Give finitely many labeled positions in a pseudometric space and choose a root `r`.
Suppose growth from `r` at factor zero has visited all labels, with arbitrary tie breaking.
Let `H` be any spanning tree on the same labels.
The resulting graph is a tree and its sum of edge distances is at most that of `H`.

Sources:
Cuntz et al. (2010), doi:10.1371/journal.pcbi.1000877, Fig. 2; R. C. Prim (1957),
“Shortest connection networks and some generalizations”, doi:10.1002/j.1538-7305.1957.tb01515.x.
The zero-factor score is exactly the light-edge rule; minimality follows by cut exchange. -/
theorem Growth.minimumCable (h : Growth x r 0 Finset.univ G routes) (H : SimpleGraph (Fin n))
    (hH : H.IsTree) : G.IsTree ∧ ∑ e ∈ G.edgeFinset, cableWeight x e ≤
      ∑ e ∈ H.edgeFinset, cableWeight x e := by
  obtain ⟨K, hK, hGK, hcost⟩ := extendAtZero h H hH
  have heq := (isTree_iff_minimal_connected.mp hK).eq_of_le h.isTree.connected hGK
  subst K
  exact ⟨h.isTree, hcost⟩

end Metric

section Geometry

variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [StrictConvexSpace ℝ E]

/-- **Equality characterizes straight paths.**
Give labeled points positions in a strictly convex real normed space and fix a root and endpoint.
For every list of intermediates, path length equals endpoint distance exactly when each parent
lies on the closed segment from the root to its child along the route. This includes Euclidean
spaces of every dimension.

Sources:
Derived here from equality in the triangle inequality for Cuntz et al. (2010),
doi:10.1371/journal.pcbi.1000877, Fig. 2A. -/
theorem pathLength_eq_iff_straight (x : ι → E) (r : ι) (vs : List ι) (p : ι) :
    pathLength x r vs p = dist (x r) (x p) ↔ Straight x r vs p := by
  induction vs generalizing p with
  | nil => simp [pathLength, Straight]
  | cons v vs ih =>
    change pathLength x r vs v + dist (x v) (x p) = _ ↔ _ ∧ _
    rw [mem_segment_iff_wbtw, ← dist_add_dist_eq_iff, ← ih v]
    have h₁ := dist_le_pathLength x r vs v
    have h₂ := dist_triangle (x r) (x v) (x p)
    exact ⟨fun h => ⟨by linarith, by linarith⟩, fun ⟨h, h'⟩ => by linarith⟩

private theorem starTrace {M : Type*} [PseudoMetricSpace M] {n : ℕ}
    {x : Fin n → M} {r : Fin n} {b : ℝ}
    (win : ∀ v p, v ≠ r → p ≠ r → v ≠ p → ∀ l, dist (x r) (x v) ≤ l →
      attachmentCost b (dist (x r) (x p)) 0 < attachmentCost b (dist (x v) (x p)) l)
    {S G routes} (h : Growth x r b S G routes) :
    G ≤ starGraph r ∧ ∀ u ∈ S, u ≠ r → routes u = [r] := by
  induction h with
  | start => exact ⟨bot_le, fun u hu hn => (hn (Finset.mem_singleton.mp hu)).elim⟩
  | @attach S G routes v p prev hv hp least ih =>
    obtain ⟨hr, hroutes⟩ := root_state prev
    have hpr : p ≠ r := fun he => hp (he ▸ hr)
    have hvr : v = r := by
      by_contra hn
      have hw := win v p hn hpr (ne_of_mem_of_not_mem hv hp) _
        (dist_le_pathLength x r (routes v) v)
      have hm := least r hr p hp
      rw [hroutes] at hm
      simp only [pathLength, _root_.dist_self] at hm
      exact (not_lt_of_ge hm) hw
    subst v
    refine ⟨sup_le ih.1 ((edge_le_iff _).mpr (Or.inr (starGraph_center_adj hpr.symm))), ?_⟩
    intro u hu hn
    rcases Finset.mem_insert.mp hu with rfl | hu
    · simp [hroutes]
    · rw [Function.update_of_ne (ne_of_mem_of_not_mem hu hp)]
      exact ih.2 u hu hn

/-- **Stellate limit and minimum conduction distance.**
Number a finite point cloud in a strictly convex real normed space and fix a root `r`.
Assume no nonroot label lies on the segment from `r` to another distinct nonroot label.
There is a nonnegative finite threshold such that every completed run above it gives the star;
its summed root-path lengths are at most those of any other choice of intermediate lists for
the same endpoints, in particular those of any competing tree.

Sources:
Cuntz et al. (2010), doi:10.1371/journal.pcbi.1000877, Fig. 2B describes increasingly
stellate examples; the uniform finite threshold, exact star and sum inequality are derived here. -/
theorem exists_star_threshold {n : ℕ} (x : Fin n → E) (r : Fin n)
    (hpos : ∀ v p, v ≠ r → p ≠ r → v ≠ p → x v ∉ segment ℝ (x r) (x p)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ b > B, ∀ G paths, Growth x r b Finset.univ G paths →
      G = starGraph r ∧ ∀ other : Fin n → List (Fin n),
        ∑ p, pathLength x r (paths p) p ≤ ∑ p, pathLength x r (other p) p := by
  classical
  let cutoff (e : Fin n × Fin n) := (dist (x r) (x e.2) - dist (x e.1) (x e.2)) /
    (dist (x r) (x e.1) + dist (x e.1) (x e.2) - dist (x r) (x e.2))
  obtain ⟨z, -, hz⟩ := Finset.univ.exists_max_image cutoff ⟨(r, r), Finset.mem_univ _⟩
  refine ⟨max 0 (cutoff z), le_max_left .., ?_⟩
  intro b hb G paths h
  have hb' : 0 ≤ b := (le_max_left ..).trans hb.le
  have win : ∀ v p, v ≠ r → p ≠ r → v ≠ p → ∀ l, dist (x r) (x v) ≤ l →
      attachmentCost b (dist (x r) (x p)) 0 < attachmentCost b (dist (x v) (x p)) l := by
    intro v p hv hp hvp l hl
    have gap : dist (x r) (x p) < dist (x r) (x v) + dist (x v) (x p) := by
      apply (dist_lt_dist_add_dist_iff (V := E)).2
      intro hbetween
      exact hpos v p hv hp hvp (mem_segment_iff_wbtw.mpr hbetween)
    have hcut := (hz (v, p) (Finset.mem_univ _)).trans_lt ((le_max_right ..).trans_lt hb)
    change (dist (x r) (x p) - dist (x v) (x p)) /
      (dist (x r) (x v) + dist (x v) (x p) - dist (x r) (x p)) < b at hcut
    have hc := (div_lt_iff₀ (sub_pos.mpr gap)).mp hcut
    unfold attachmentCost
    nlinarith [mul_nonneg hb' (sub_nonneg.mpr hl)]
  obtain ⟨hsub, hpaths⟩ := starTrace win h
  refine ⟨(isTree_iff_minimal_connected.mp (isTree_starGraph r)).eq_of_le h.isTree.connected hsub,
    fun other => Finset.sum_le_sum fun p _ => ?_⟩
  have hd := dist_le_pathLength x r (other p) p
  by_cases hp : p = r
  · subst p
    simpa only [(root_state h).2, pathLength] using hd
  · simpa only [hpaths p (Finset.mem_univ _) hp, pathLength, _root_.dist_self, zero_add] using hd

end Geometry

/-- **Fixed-frontier tradeoff.**
Let the two attachments have wire lengths `w₁,w₂` and parent path lengths `l₁,l₂`.
Assume the real factors satisfy `0 ≤ b₁ < b₂`.
Suppose the first attachment costs no more than the second at `b₁`.
Suppose the second costs no more than the first at `b₂`.
Then the second uses no less wire and has no greater new root-path length. This compares choices
on the same frontier, not two whole greedy trees.

Sources:
Derived here from Cuntz et al. (2010), doi:10.1371/journal.pcbi.1000877, Fig. 2A. -/
theorem fixedFrontier_tradeoff {b₁ b₂ w₁ w₂ l₁ l₂ : ℝ} (hb : 0 ≤ b₁) (hlt : b₁ < b₂)
    (h₁ : attachmentCost b₁ w₁ l₁ ≤ attachmentCost b₁ w₂ l₂)
    (h₂ : attachmentCost b₂ w₂ l₂ ≤ attachmentCost b₂ w₁ l₁) :
    w₁ ≤ w₂ ∧ l₂ + w₂ ≤ l₁ + w₁ := by
  unfold attachmentCost at h₁ h₂
  have hpath : l₂ + w₂ ≤ l₁ + w₁ := by
    by_contra! h
    nlinarith [mul_pos (sub_pos.mpr hlt) (sub_pos.mpr h)]
  exact ⟨by linarith [mul_le_mul_of_nonneg_left hpath hb], hpath⟩

/-- **Pareto comparison at one growth step.**
Fix a positive balancing factor and two attachments with real wire and parent-path lengths.
Suppose the first uses no more wire than the second.
Suppose its complete root path is no longer than the second's.
Assume at least one of those comparisons is strict.
Then the first costs strictly less; thus a cost-minimizing pair is undominated.

Sources:
Derived here from Cuntz et al. (2010), doi:10.1371/journal.pcbi.1000877, Fig. 2A. -/
theorem attachmentCost_lt_of_dominates {b w₁ w₂ l₁ l₂ : ℝ} (hb : 0 < b) (hw : w₁ ≤ w₂)
    (hl : l₁ + w₁ ≤ l₂ + w₂) (hs : w₁ < w₂ ∨ l₁ + w₁ < l₂ + w₂) :
    attachmentCost b w₁ l₁ < attachmentCost b w₂ l₂ := by
  rcases hs with h | h
  · exact add_lt_add_of_lt_of_le h (mul_le_mul_of_nonneg_left hl hb.le)
  · exact add_lt_add_of_le_of_lt hw (mul_lt_mul_of_pos_left h hb)

open Classical in
/-- **Balanced minimum spanning tree model of dendritic branching.**
Fix finitely many distinct points in Euclidean `d`-space, indexed by `Fin n`, and a soma `r`.
At factor zero, every completed run gives a spanning tree of least total Euclidean edge length.
For every endpoint and route, its length is at least the distance from the soma, with equality
exactly for a straight route (each parent lies between the soma and its child).
Suppose additionally that no carrier lies on the segment from the soma to a different carrier.
Then some finite nonnegative threshold makes every run at a larger factor a star; it minimizes
the sum of root-path lengths even among arbitrary choices of routes for the endpoints.

Sources:
- Cuntz, Forstner, Borst & Häusser, “One rule to grow them all”, PLoS Computational Biology 6
  (2010), e1000877, Fig. 2A–B and Methods, doi:10.1371/journal.pcbi.1000877 (growth rule).
- R. C. Prim, “Shortest connection networks and some generalizations”, Bell System Technical
  Journal 36 (1957), 1389–1401, doi:10.1002/j.1538-7305.1957.tb01515.x (minimum cable).
  The straightness criterion and the finite star threshold are derived here. -/
theorem balancedMinimumSpanningTreeModel {n d : ℕ} (x : Fin n ↪ EuclideanSpace ℝ (Fin d))
    (r : Fin n) :
    (∀ G paths, Growth x r 0 Finset.univ G paths → G.IsTree ∧
      ∀ H : SimpleGraph (Fin n), H.IsTree →
        ∑ e ∈ G.edgeFinset, cableWeight x e ≤ ∑ e ∈ H.edgeFinset, cableWeight x e) ∧
    (∀ (p : Fin n) vs, dist (x r) (x p) ≤ pathLength x r vs p ∧
      (pathLength x r vs p = dist (x r) (x p) ↔ Straight x r vs p)) ∧
    ((∀ v p, v ≠ r → p ≠ r → v ≠ p → x v ∉ segment ℝ (x r) (x p)) →
      ∃ B : ℝ, 0 ≤ B ∧ ∀ b > B, ∀ G paths, Growth x r b Finset.univ G paths →
        G = starGraph r ∧ ∀ other : Fin n → List (Fin n),
          ∑ p, pathLength x r (paths p) p ≤ ∑ p, pathLength x r (other p) p) := by
  exact ⟨fun _ _ h => ⟨h.isTree, fun H hH => (h.minimumCable H hH).2⟩,
    fun p vs => ⟨dist_le_pathLength x r vs p, pathLength_eq_iff_straight x r vs p⟩,
    exists_star_threshold x r⟩

end DendriticBranching
