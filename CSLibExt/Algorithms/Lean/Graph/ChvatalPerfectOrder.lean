/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.PerfectlyOrderableGraphDefs
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Data.Finset.Max

/-!
# Chvátal's perfect orders and hereditary first-fit coloring

On each induced vertex set, restart first-fit using the same order. The number of
colors is optimal for every such run exactly when the order has no obstructing induced
four-vertex path. The obstruction predicate is the one in the complexity library;
no complexity assumption or recognition theorem is needed.

The key clique extension picks the earliest lower-color neighbor of each clique
vertex, then takes the *latest* of these choices. If it missed another clique vertex,
that vertex's own earlier choice and the two adjacent clique vertices would form an
obstruction. Repeating the extension gives a clique matching the computed coloring.
Conversely on an obstructing path first-fit colors both ends zero and its two
adjacent internal vertices differently, so three colors are used instead of two.
-/
namespace SimpleGraph.ChvatalPerfectOrder
open Finset Function
open MetaMathlibExt.Complexity.NPComplete.PerfectlyOrderableGraph
variable {n : ℕ}
local notation "V" => Fin n

private theorem missing (B : Finset ℕ) : ((range (B.card + 1)) \ B).Nonempty :=
    sdiff_nonempty_of_card_lt_card (by simp)
/-- **First unused color.** The scan starts at zero; among `|B|+1` possibilities
at least one is not in the finite set of colors already seen.

Source: Ohsugi, Shibata and Tsuchiya, [*Perfectly contractile graphs and quadratic toric rings*, §3, p. 7](https://arxiv.org/pdf/1911.12345v2#page=7), greedy coloring. -/
@[expose] public def firstFree (B : Finset ℕ) := ((range (B.card + 1)) \ B).min'
    (sdiff_nonempty_of_card_lt_card (by simp))
private lemma fresh (B : Finset ℕ) : firstFree B ∉ B := (mem_sdiff.mp (min'_mem _ (missing B))).2
private lemma used_below {B : Finset ℕ} {c : ℕ} (lt : c < firstFree B) : c ∈ B := by
  by_contra no; have b := mem_range.mp (mem_sdiff.mp (min'_mem _ (missing B))).1
  have inside := mem_range.mpr (lt.trans b)
  exact lt.not_ge (min'_le _ _ (mem_sdiff.mpr ⟨inside, no⟩))
private lemma firstFree_eq {B : Finset ℕ} {c : ℕ} (unused : c ∉ B) (lower : ∀ i < c, i ∈ B) :
    firstFree B = c := by
  apply le_antisymm <;> apply le_of_not_gt
  · intro lt; exact unused (used_below lt)
  · intro lt; exact fresh B (lower _ lt)

/-- **Position within an induced subgraph.** Compress ranks by counting the
strictly earlier surviving vertices. Rank gaps and the numerical size of the largest
input rank do not increase the number of painting rounds.

Source: Ohsugi et al., [§3, p. 7](https://arxiv.org/pdf/1911.12345v2#page=7), restriction to induced orders. -/
@[expose] public def position (rank : V → ℕ) (S : Finset V) (v : V) :=
    (S.filter fun u => rank u < rank v).card
private lemma pos_lt {r : V → ℕ} {S : Finset V} {x y : V} (xm : x ∈ S) (lt : r x < r y) :
    position r S x < position r S y := by
  apply card_lt_card
  refine ssubset_of_subset_of_ne (fun u um => mem_filter.mpr ⟨(mem_filter.mp um).1,
    (mem_filter.mp um).2.trans lt⟩) ?_
  intro eq
  have m : x ∈ S.filter (fun u => r u < r y) := mem_filter.mpr ⟨xm, lt⟩
  rw [← eq] at m; exact (mem_filter.mp m).2.false
private lemma pos_bound {r : V → ℕ} {S : Finset V} {v : V} (m : v ∈ S) :
    position r S v < S.card := by
  apply card_lt_card; apply ssubset_of_subset_of_ne (filter_subset ..); intro eq
  have h := m; rw [← eq] at h; exact (mem_filter.mp h).2.false

/-- **Earlier neighbors in the current induced graph.** Vertices removed from
the carrier impose no color constraint. The comparison is by ranks, not vertex labels.

Source: Ohsugi et al., [§3, p. 7](https://arxiv.org/pdf/1911.12345v2#page=7). -/
@[expose] public def earlier (G : SimpleGraph V) [DecidableRel G.Adj] (r : V → ℕ) (S :
    Finset V) (v : V) := S.filter fun u => r u < r v ∧ G.Adj v u

/-- **First-fit painting in compressed rank order.** At position `k`, give the
vertex the first color missing from its already painted neighbors; retain all other
colors. With distinct ranks there is one surviving vertex per position.

Source: Ohsugi et al., [§3, p. 7](https://arxiv.org/pdf/1911.12345v2#page=7); explicit finite implementation. -/
@[expose] public def paint (G : SimpleGraph V) [DecidableRel G.Adj] (r : V → ℕ) (S : Finset V) :
    ℕ → V → ℕ
  | 0 => fun _ => 0
  | k + 1 => let p := paint G r S k
  fun v => if position r S v = k then firstFree ((earlier G r S v).image p) else p v

/-- **First-fit labels on an induced vertex set.** Read the labels on `S` after `|S|` rounds.
Injective ranks give a proper coloring; with ties, adjacent vertices can get the same label.
Values on omitted vertices are immaterial and are never counted.

Source: Ohsugi et al., [§3, p. 7](https://arxiv.org/pdf/1911.12345v2#page=7). -/
@[expose] public def greedy (G : SimpleGraph V) [DecidableRel G.Adj] (r : V → ℕ) (S : Finset V) :=
    paint G r S S.card
private lemma settled {G : SimpleGraph V} [DecidableRel G.Adj] {r : V → ℕ} {S : Finset V} {v :
    V} {k t : ℕ} (lt : position r S v < k) (le : k ≤ t) : paint G r S t v = paint G r S k v := by
  induction t, le using Nat.le_induction with
  | base => rfl
  | succ t bound ih => simpa [paint, (lt.trans_le bound).ne] using ih

/-- **First-fit recurrence on the final colors.** The color of a surviving vertex
is exactly the least number absent from its earlier neighbors, even when the given
ranks are not consecutive. This characterizes the algorithm, not just a proper output.

Source: Ohsugi et al., [§3, p. 7](https://arxiv.org/pdf/1911.12345v2#page=7). -/
public theorem greedy_eq {G : SimpleGraph V} [DecidableRel G.Adj] {r : V → ℕ} {S : Finset V} {v :
    V} (vm : v ∈ S) : greedy G r S v = firstFree ((earlier G r S v).image (greedy G r S)) := by
  let k := position r S v; have small : k < S.card := pos_bound vm
  unfold greedy
  rw [settled (Nat.lt_succ_self k) small]
  simp only [paint, show position r S v = k from rfl, ite_true]
  congr 1
  apply Finset.image_congr
  intro u um; obtain ⟨us, lt, _⟩ := mem_filter.mp um; exact (settled (pos_lt us lt) small.le).symm
private lemma previous {G : SimpleGraph V} [DecidableRel G.Adj] {r : V → ℕ} {S : Finset V} {x :
    V} (xm : x ∈ S) {c : ℕ} (lt : c < greedy G r S x) : ∃ u ∈ S, r u < r x ∧ G.Adj x u ∧
      greedy G r S u = c := by
  rw [greedy_eq xm] at lt
  obtain ⟨u, um, eq⟩ := mem_image.mp (used_below lt)
  obtain ⟨us, ru, edge⟩ := mem_filter.mp um; exact ⟨u, us, ru, edge, eq⟩
private lemma distinct {G : SimpleGraph V} [DecidableRel G.Adj] {r : V → ℕ} (inj : Injective r)
    {S : Finset V} {x y : V} (xm : x ∈ S) (ym : y ∈ S)
      (edge : G.Adj x y) : greedy G r S x ≠ greedy G r S y := by
  have one {a b : V} (am : a ∈ S) (bm : b ∈ S) (ab : G.Adj a b)
    (lt : r a < r b) : greedy G r S b ≠ greedy G r S a := by
    intro eq
    have m : greedy G r S a ∈ (earlier G r S b).image (greedy G r S) :=
      mem_image.mpr ⟨a, mem_filter.mpr ⟨am, lt, ab.symm⟩, rfl⟩
    rw [← eq, greedy_eq (G := G) (r := r) bm] at m; exact fresh _ m
  rcases lt_or_gt_of_ne (inj.ne edge.ne) with lt | lt
  · exact (one xm ym edge lt).symm
  · exact one ym xm edge.symm lt

/-- **Number of colors actually used.** This is the cardinality of the image on
the induced carrier, so the empty graph uses zero colors and unused color labels
are not counted.

Source: Ohsugi et al., [§3, p. 7](https://arxiv.org/pdf/1911.12345v2#page=7). -/
@[expose] public def colorCount (G : SimpleGraph V) [DecidableRel G.Adj] (r : V → ℕ) (S :
    Finset V) := (S.image (greedy G r S)).card
private lemma palette {G : SimpleGraph V} [DecidableRel G.Adj] {r : V → ℕ} {S : Finset V} :
    S.image (greedy G r S) = range (colorCount G r S) := by
  let B := S.image (greedy G r S); have down {a b : ℕ} (ab : a < b) (bm : b ∈ B) : a ∈ B := by
    obtain ⟨v, vm, rfl⟩ := mem_image.mp bm
    obtain ⟨u, um, _, _, eq⟩ := previous vm ab; exact mem_image.mpr ⟨u, um, eq⟩
  have cut : B = range (firstFree B) := by
    ext c; rw [mem_range]; constructor
    · intro m; rcases lt_trichotomy c (firstFree B) with lt | eq | lt
      · exact lt
      · exact (fresh _ (eq ▸ m)).elim
      · exact (fresh _ (down lt m)).elim
    · exact used_below
  have eq := congrArg Finset.card cut
  simp only [card_range] at eq; change B = range B.card; rw [eq]; exact cut

/-- **The genuine Mathlib coloring returned by first-fit.** With an injective
rank map, adjacent vertices receive different colors. The codomain has size exactly
the number of used colors, including on an empty carrier.

Source: Ohsugi et al., [§3, p. 7](https://arxiv.org/pdf/1911.12345v2#page=7). -/
public def coloring {G : SimpleGraph V} [DecidableRel G.Adj] {r : V → ℕ} (inj : Injective r) (S :
    Finset V) : (G.induce (S : Set V)).Coloring (Fin (colorCount G r S)) :=
  Coloring.mk (fun x => ⟨greedy G r S x.val, mem_range.mp (palette (G := G) (r := r) (S :=
    S) ▸ mem_image_of_mem (greedy G r S) x.prop)⟩) (fun {x y} e eq => distinct inj x.prop y.prop e
      (congrArg Fin.val eq))


/-- **Extending a clique by a prescribed lower color.** In an obstruction-free
order, any nonempty clique whose colors exceed `c` has a common neighbor of color
`c` in the same induced carrier. This need not be the first such neighbor of an
arbitrarily chosen clique vertex.

Source: Ohsugi et al., [§3, p. 7](https://arxiv.org/pdf/1911.12345v2#page=7), citing Chvátal's Theorems 1–2; the color-by-color extension argument is given here. -/
public theorem extend_clique {G : SimpleGraph V} [DecidableRel G.Adj] {r : V → ℕ} (inj :
    Injective r) (ord : IsPerfectOrder G r) {S K : Finset V} (sub : K ⊆ S) (kn : K.Nonempty)
      (cl : G.IsClique (K : Set V)) {c : ℕ} (below : ∀ x ∈ K, c < greedy G r S x) : ∃ u ∈ S,
        greedy G r S u = c ∧ ∀ x ∈ K, G.Adj u x := by
  classical
  let f := greedy G r S
  let B (x : V) := (earlier G r S x).filter (fun u => f u = c)
  have mem (x u : V) : u ∈ B x ↔ (u ∈ S ∧ r u < r x ∧ G.Adj x u) ∧ f u = c := by
    simp only [B, earlier, mem_filter]
  have enough (x : K) : (B x.val).Nonempty := by
    obtain ⟨u, um, lt, adj, eq⟩ := previous (sub x.prop) (below x x.prop)
    exact ⟨u, (mem _ _).mpr ⟨⟨um, lt, adj⟩, eq⟩⟩
  -- The earliest class-c predecessor exists at every higher-colored vertex.
  have pick (x : K) := (B x.val).exists_min_image r (enough x)
  let w (x : K) := (pick x).choose
  have data (x : K) := (mem x (w x)).mp (pick x).choose_spec.1
  obtain ⟨x, xm⟩ := kn
  obtain ⟨p, _, latest⟩ := (univ : Finset ↥K).exists_max_image (fun x => r (w x)) ⟨⟨x, xm⟩,
    mem_univ _⟩
  have u := data p
  refine ⟨w p, u.1.1, u.2, ?_⟩; intro y ym; by_contra miss
  let t : K := ⟨y, ym⟩; have a := data t
  have wp : w t ≠ w p := fun eq => miss (eq ▸ a.1.2.2.symm)
  have lt := lt_of_le_of_ne (latest t (mem_univ _)) (inj.ne wp)
  -- Its competitor has smaller rank and so cannot neighbor the pivot p.
  -- The two chosen vertices have the same color and hence are nonadjacent.
  have far : ¬G.Adj (w t) p := by
    intro ed
    have m := (mem _ _).mpr (show (w t ∈ S ∧ r (w t) < r p ∧ G.Adj p (w t)) ∧ f (w t) = c from
      ⟨⟨a.1.1, lt.trans u.1.2.1, ed.symm⟩, a.2⟩)
    exact lt.not_ge ((pick p).choose_spec.2 _ m)
  have indep : ¬G.Adj (w t) (w p) := fun ed => distinct inj a.1.1 u.1.1 ed (a.2.trans u.2.symm)
  have yp : y ≠ p.val := fun eq => miss (eq ▸ u.1.2.2.symm)
  exact ord (w t) y p (w p) a.1.2.2.symm (cl ym p.prop yp) u.1.2.2 far
    (fun ed => miss ed.symm) indep ⟨a.1.2.1, u.1.2.1⟩
private lemma insert_clique {G : SimpleGraph V} {K : Finset V} (cl : G.IsClique (K : Set V)) {u :
    V} (all : ∀ x ∈ K, G.Adj u x) : G.IsClique (↑(insert u K) : Set V) := by
  intro a am b bm ne
  by_cases au : a = u
  · subst a; exact all b ((mem_insert.mp bm).resolve_left ne.symm)
  · have ka := (mem_insert.mp am).resolve_left au
    rcases mem_insert.mp bm with bu | kb
    · subst b; exact (all a ka).symm
    · exact cl ka kb ne

/-- **Common lower-color neighbors of a clique.** Keep only vertices of the
prescribed color adjacent to every member of the current seed. On an empty seed
this enumerates the entire color class.

Source: Ohsugi et al., [§3, p. 7](https://arxiv.org/pdf/1911.12345v2#page=7), perfect orders and stable sets; this witness search implements the extension proved above. -/
@[expose] public def choices (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (f :
    V → ℕ) (c : ℕ) (K : Finset V) := S.filter fun v => f v = c ∧ ∀ x ∈ K, G.Adj v x

/-- **Build a rainbow clique downward through the colors.** At level `k+1` add
the least labeled available common neighbor of color `k`, then continue through
the lower levels. A missing choice is skipped. Starting from a clique in the carrier
preserves that property, even for arbitrary ranks; the routine does not fix a nonclique seed.

Source: Ohsugi et al., [§3, p. 7](https://arxiv.org/pdf/1911.12345v2#page=7); the executable clique recovery is derived here. -/
@[expose] public def climb (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (f : V → ℕ) :
    ℕ → Finset V → Finset V
  | 0, K => K
  | k + 1, K => let B := choices G S f k K
  if h : B.Nonempty then climb G S f k (insert (B.min' h) K) else climb G S f k K
private lemma climb_valid (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (f : V → ℕ)
    (k : ℕ) {K : Finset V} (ks : K ⊆ S) (cl : G.IsClique (K : Set V)) :
    K ⊆ climb G S f k K ∧ climb G S f k K ⊆ S ∧ G.IsClique (↑(climb G S f k K) : Set V) := by
  induction k generalizing K with
  | zero => exact ⟨Subset.rfl, ks, cl⟩
  | succ k ih =>
    simp only [climb]; split
    · rename_i h; obtain ⟨vm, _, adj⟩ := mem_filter.mp (min'_mem _ h)
      have old := ih (insert_subset_iff.mpr ⟨vm, ks⟩) (insert_clique cl adj)
      exact ⟨(subset_insert _ _).trans old.1, old.2⟩
    · exact ih ks cl
private lemma climb_full {G : SimpleGraph V} [DecidableRel G.Adj] {r : V → ℕ} (inj :
    Injective r) (ord : IsPerfectOrder G r) (S : Finset V) (k : ℕ) {K : Finset V} (sub : K ⊆ S)
      (cl : G.IsClique (K : Set V)) (floor : ∀ x ∈ K, k ≤ greedy G r S x) (bound : k ≤
        colorCount G r S) : (climb G S (greedy G r S) k K).card = K.card + k := by
  induction k generalizing K with
  | zero => rfl
  | succ k ih =>
    let f := greedy G r S; let B := choices G S f k K
    have rich : B.Nonempty := by
      by_cases non : K.Nonempty
      · obtain ⟨u, um, col, adj⟩ := extend_clique inj ord sub non cl floor
        exact ⟨u, mem_filter.mpr ⟨um, col, adj⟩⟩
      · obtain rfl := Finset.not_nonempty_iff_eq_empty.mp non
        have m : k ∈ S.image f := palette (G := G) (r := r) (S := S) ▸ mem_range.mpr bound
        obtain ⟨u, um, eq⟩ := mem_image.mp m; exact ⟨u, mem_filter.mpr ⟨um, eq, by simp⟩⟩
    let u := B.min' rich; obtain ⟨us, col, adj⟩ := mem_filter.mp (min'_mem _ rich)
    have out : u ∉ K := fun m => (adj u m).ne rfl
    have floor' : ∀ x ∈ insert u K, k ≤ greedy G r S x := by
      intro x xm; rcases mem_insert.mp xm with rfl | xm
      · exact col.ge
      · exact Nat.le_trans (Nat.le_succ _) (floor _ xm)
    have step :=  ih (insert_subset_iff.mpr ⟨us, sub⟩) (insert_clique cl adj) floor' (Nat.le_trans
      (Nat.le_succ _) bound)
    change (climb G S f (k + 1) K).card = _; rw [climb]; split
    · change (climb G S f k (insert u K)).card = _; rw [step, card_insert_of_notMem out]; omega
    · rename_i no; exact (no rich).elim

/-- **Computed clique certificate on the original labels.** Start from the empty
clique, trying one vertex of each greedy color from highest to lowest. Reaching
the greedy color count certifies optimality for injective ranks, even without assuming
a perfect order. With tied ranks the raw labels need not form a proper coloring.

Source: Ohsugi et al., [§3, p. 7](https://arxiv.org/pdf/1911.12345v2#page=7); the explicit certificate is derived here. -/
@[expose] public def witnessClique (G : SimpleGraph V) [DecidableRel G.Adj] (r : V → ℕ) (S :
    Finset V) := climb G S (greedy G r S) (colorCount G r S) ∅

/-- **A clique in every case, with one vertex per color under a perfect order.**
The lower witness is constructed on the supplied induced carrier. Its membership
and clique properties do not assume the order is perfect; only fullness does.

Source: Ohsugi et al., [§3, p. 7](https://arxiv.org/pdf/1911.12345v2#page=7), Chvátal's perfect-order theorem. -/
public theorem witness_spec {G : SimpleGraph V} [DecidableRel G.Adj] {r : V → ℕ} (inj :
    Injective r) (S : Finset V) :
    let K := witnessClique G r S
    K ⊆ S ∧ G.IsClique (K : Set V) ∧ (IsPerfectOrder G r → K.card = colorCount G r S) := by
  have empty : G.IsClique (↑(∅ : Finset V) : Set V) := by simp
  have h := climb_valid G S (greedy G r S) (colorCount G r S) (empty_subset _) empty
  refine ⟨h.2.1, h.2.2, ?_⟩
  intro ord
  simpa [witnessClique] using
    climb_full inj ord S (colorCount G r S) (empty_subset _) empty (by simp) le_rfl

/-- **A clique certifies the number of greedy colors for a perfect order.** Start from a vertex
of highest color and add one common neighbor from each lower class. For the empty
carrier the empty clique is the matching certificate.

Source: Ohsugi et al., [§3, p. 7](https://arxiv.org/pdf/1911.12345v2#page=7), Chvátal's perfect-order theorem and strong perfection. -/
public theorem clique_certificate {G : SimpleGraph V} [DecidableRel G.Adj] {r : V → ℕ} (inj :
    Injective r) (ord : IsPerfectOrder G r) (S : Finset V) :
    ∃ K ⊆ S, G.IsClique (K : Set V) ∧ K.card = colorCount G r S := by
  have cert := witness_spec (G := G) inj S
  exact ⟨_, cert.1, cert.2.1, cert.2.2 ord⟩
private lemma clique_lower {G : SimpleGraph V} {S K : Finset V} (ks : K ⊆ S) (cl : G.IsClique
    (K : Set V)) : (K.card : ℕ∞) ≤ (G.induce (S : Set V)).chromaticNumber := by
  let f (x : K) : ↥(S : Set V) := ⟨x.val, ks x.prop⟩
  apply le_chromaticNumber_of_pairwise_adj (ι := ↥K) (by simp) f
  intro x y ne; exact cl x.prop y.prop (fun eq => ne (Subtype.ext eq))

/-- **Matching witnesses prove optimality of one run.** A verified clique as
large as the number of colors certifies this carrier even if the order is not perfect
on other induced subgraphs. Smaller cliques do not by themselves certify a failure.

Source: Ohsugi et al., [§3, p. 7](https://arxiv.org/pdf/1911.12345v2#page=7); the certificate uses the standard clique lower bound for proper coloring. -/
public theorem optimal_of_certificate {G : SimpleGraph V} [DecidableRel G.Adj] {r : V → ℕ} (inj :
    Injective r) {S K : Finset V} (ks : K ⊆ S) (cl : G.IsClique (K : Set V)) (size : K.card =
      colorCount G r S) : (colorCount G r S : ℕ∞) = (G.induce (S : Set V)).chromaticNumber :=
  le_antisymm (size ▸ clique_lower ks cl) (Colorable.chromaticNumber_le ⟨coloring inj S⟩)

/-- **First-fit is optimal on every induced subgraph of a perfect order.**
The right-hand side is the library chromatic number of the actual induced graph,
not a minimum defined in terms of the greedy algorithm itself.

Source: V. Chvátal, *Perfectly ordered graphs* (not read; unverified); Ohsugi et al., [§3, p. 7, citing Chvátal, Thm. 1](https://arxiv.org/pdf/1911.12345v2#page=7). -/
public theorem optimal_of_no_obstruction {G : SimpleGraph V} [DecidableRel G.Adj] {r : V → ℕ}
    (inj : Injective r) (ord : IsPerfectOrder G r) (S : Finset V) :
    (colorCount G r S : ℕ∞) = (G.induce (S : Set V)).chromaticNumber := by
  obtain ⟨K, sub, cl, size⟩ := clique_certificate inj ord S
  exact optimal_of_certificate inj sub cl size

/-- **The first greedy stable set meets every inclusion-maximal clique.** This
is the strong-perfection consequence on every nonempty induced carrier. It concerns
all maximal cliques, not just those of maximum cardinality.

Source: Ohsugi et al., [§3, p. 7, citing Chvátal, Thm. 2](https://arxiv.org/pdf/1911.12345v2#page=7), strong perfection. -/
public theorem first_class_hits_maximal {G : SimpleGraph V} [DecidableRel G.Adj] {r : V → ℕ}
    (inj : Injective r) (ord : IsPerfectOrder G r) {S K : Finset V} (ks : K ⊆ S) (kn : K.Nonempty)
      (cl : G.IsClique (K : Set V)) (maxi : ∀ T ⊆ S, G.IsClique (T : Set V) → K ⊆ T → T = K) :
    ∃ v ∈ K, greedy G r S v = 0 := by
  by_contra! no
  obtain ⟨u, um, z, adj⟩ := extend_clique inj ord ks kn cl (fun x xm => Nat.pos_of_ne_zero
    (no x xm))
  have eq := maxi (insert u K) (insert_subset_iff.mpr ⟨um, ks⟩) (insert_clique cl adj)
    (subset_insert _ _)
  exact (adj u (eq ▸ mem_insert_self u K)).ne rfl


/-- **A checkable ordered four-path witness.** In path order `a–b–c–d`, all
three edges and all three nonedges are required; both endpoints precede their
respective internal neighbor. Nothing prescribes which internal vertex comes first.

Source: Ohsugi et al., [§3, p. 7, citing Chvátal, Thm. 1](https://arxiv.org/pdf/1911.12345v2#page=7); this packages one violation of the existing `IsPerfectOrder` predicate. -/
@[expose] public def Obstruction (G : SimpleGraph V) (r : V → ℕ) (a b c d : V) :=
  G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ ¬G.Adj a c ∧ ¬G.Adj b d ∧ ¬G.Adj a d ∧ r a < r b ∧ r d < r c
private lemma carrier {a b c d u : V} : u ∈ ({a, b, c, d} :
    Finset V) ↔ u = a ∨ u = b ∨ u = c ∨ u = d := by
  simp
private lemma zero_of_first {G : SimpleGraph V} [DecidableRel G.Adj] {r : V → ℕ} {S : Finset V}
    {v : V} (vm : v ∈ S) (no : ∀ u ∈ S, r u < r v → ¬G.Adj v u) : greedy G r S v = 0 := by
  by_contra nz
  obtain ⟨u, um, lt, ed, _⟩ := previous vm (Nat.pos_of_ne_zero nz); exact no u um lt ed
private lemma independent_pair {G : SimpleGraph V} {u v x y : V} (non : ¬G.Adj u v) (hx :
    x = u ∨ x = v) (hy : y = u ∨ y = v) : ¬G.Adj x y := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · exact fun ed => ed.ne rfl
  · exact non
  · exact fun ed => non ed.symm
  · exact fun ed => ed.ne rfl
private lemma bipath {G : SimpleGraph V} {a b c d : V} (ab : G.Adj a b) (ac : ¬G.Adj a c) (bd :
    ¬G.Adj b d) : (G.induce (↑({a, b, c, d} : Finset V) : Set V)).chromaticNumber = 2 := by
  let S : Finset V := {a, b, c, d}
  have split {x : V} (xm : x ∈ S) (no : ¬(x = a ∨ x = c)) : x = b ∨ x = d := by
    rcases carrier.mp xm with eq | eq | eq | eq <;> tauto
  let f (v : ↥(S : Set V)) : Fin 2 := if v.val = a ∨ v.val = c then 0 else 1
  have col : (G.induce (S : Set V)).Colorable 2 := ⟨Coloring.mk f (by
    intro x y edge; change G.Adj x.val y.val at edge
    by_cases hx : x.val = a ∨ x.val = c <;> by_cases hy : y.val = a ∨ y.val = c
    · exact (independent_pair ac hx hy edge).elim
    · simp [f, hx, hy]
    · simp [f, hx, hy]
    · exact (independent_pair bd (split x.prop hx) (split y.prop hy) edge).elim)⟩
  have sub : ({a, b} : Finset V) ⊆ S := by
    intro x xm; rcases mem_insert.mp xm with e | e <;> simp_all [S]
  have cl : G.IsClique (↑({a, b} : Finset V) : Set V) := by simp [ab, ab.ne]
  have low := clique_lower sub cl; rw [card_pair ab.ne] at low
  exact le_antisymm col.chromaticNumber_le low

/-- **Every obstruction is a strict greedy failure on its own four vertices.**
Both ends get color zero. The adjacent internal vertices must then receive two
different nonzero colors; exactly three colors appear, whereas the path requires
only two. This handles every interleaving of the four distinct ranks allowed by the
obstruction, not just one example order.

Source: Ohsugi et al., [§3, p. 7](https://arxiv.org/pdf/1911.12345v2#page=7), forbidden induced ordered path. -/
public theorem obstruction_gap {G : SimpleGraph V} [DecidableRel G.Adj] {r : V → ℕ} (inj :
    Injective r) {a b c d : V} (bad : Obstruction G r a b c d) :
    let S : Finset V := {a, b, c, d}
    colorCount G r S = 3 ∧ (G.induce (S : Set V)).chromaticNumber = 2 := by
  obtain ⟨ab, bc, cd, ac, bd, ad, ra, rd⟩ := bad
  let S : Finset V := {a, b, c, d}; let f := greedy G r S
  have ma : a ∈ S := by simp [S]
  have mb : b ∈ S := by simp [S]
  have mc : c ∈ S := by simp [S]
  have md : d ∈ S := by simp [S]
  have z : f a = 0 := zero_of_first ma (by
    intro u um ru ed; rcases carrier.mp um with h | h | h | h <;> subst u
    · exact ru.false
    · exact ra.not_gt ru
    · exact ac ed
    · exact ad ed)
  have w : f d = 0 := zero_of_first md (by
    intro u um ru ed; rcases carrier.mp um with h | h | h | h <;> subst u
    · exact ad ed.symm
    · exact bd ed.symm
    · exact rd.not_gt ru
    · exact ru.false)
  have one : f b ≠ 0 := z ▸ (distinct inj ma mb ab).symm
  have two : f c ≠ 0 := w ▸ distinct inj mc md cd
  have diff : f b ≠ f c := distinct inj mb mc bc
  have img : S.image f = {0, f b, f c} := by ext i; simp [S, z, w, or_comm, or_left_comm]
  refine ⟨?_, bipath ab ac bd⟩
  change (S.image f).card = 3
  rw [img, card_insert_of_notMem (by simp [Ne.symm one, Ne.symm two]), card_pair diff]

/-- **Chvátal's ordered-P₄ theorem.** For a supplied injective rank map, the
complexity library's `IsPerfectOrder` is equivalent to optimality of first-fit on
every induced subgraph in that same order. Checking only the color count on the
whole graph would not suffice.

Source: V. Chvátal, *Perfectly ordered graphs* (not read; unverified); Ohsugi et al., [§3, p. 7, stating the equivalence and citing Chvátal, Thm. 1](https://arxiv.org/pdf/1911.12345v2#page=7). -/
public theorem perfectOrder_iff {G : SimpleGraph V} [DecidableRel G.Adj] {r : V → ℕ} (inj :
    Injective r) :
    IsPerfectOrder G r ↔ ∀ S : Finset V, (colorCount G r S : ℕ∞) =
      (G.induce (S : Set V)).chromaticNumber := by
  refine ⟨fun h => optimal_of_no_obstruction inj h, ?_⟩
  intro all a b c d ab bc cd ac bd ad ranks
  have gap := obstruction_gap inj (show Obstruction G r a b c d from
    ⟨ab, bc, cd, ac, bd, ad, ranks⟩)
  have eq := all {a, b, c, d}; rw [gap.1, gap.2] at eq; exact (by decide : (3 : ℕ∞) ≠ 2) eq

/-- **Only four-vertex carriers need be searched for failure.** Equality of
greedy and optimal counts on all induced carriers of size at most four already
forces equality on every carrier. No assumption about the entire graph is needed.

Source: Ohsugi et al., [§3, p. 7](https://arxiv.org/pdf/1911.12345v2#page=7), Chvátal's four-vertex obstruction criterion. -/
public theorem four_vertex_test {G : SimpleGraph V} [DecidableRel G.Adj] {r : V → ℕ} (inj :
    Injective r) :
    IsPerfectOrder G r ↔ ∀ S : Finset V, S.card ≤ 4 → (colorCount G r S : ℕ∞) =
      (G.induce (S : Set V)).chromaticNumber := by
  refine ⟨fun h S _ => optimal_of_no_obstruction inj h S, ?_⟩
  intro all a b c d ab bc cd ac bd ad ranks; let S : Finset V := {a, b, c, d}
  have len : S.card ≤ 4 := by
    have x := card_insert_le a ({b, c, d} : Finset V)
    have y := card_insert_le b ({c, d} : Finset V)
    have z := card_insert_le c ({d} : Finset V)
    simp only [card_singleton] at z; change ({a, b, c, d} : Finset V).card ≤ 4; omega
  have eq := all S len
  have gap := obstruction_gap inj (show Obstruction G r a b c d from
    ⟨ab, bc, cd, ac, bd, ad, ranks⟩)
  rw [gap.1, gap.2] at eq; exact (by decide : (3 : ℕ∞) ≠ 2) eq


/-- **Local test for a claimed first-fit coloring.** A labeling is first-fit on
the carrier if it is proper there and each smaller color at a vertex is witnessed
by an earlier neighbor. Arbitrary values outside the carrier do not matter.

Source: Ohsugi et al., [§3, p. 7](https://arxiv.org/pdf/1911.12345v2#page=7), greedy coloring in the restricted order. -/
@[expose] public def LocalGreedy (G : SimpleGraph V) (r : V → ℕ) (S : Finset V) (f : V → ℕ) :=
    (∀ x ∈ S, ∀ y ∈ S, G.Adj x y → f x ≠ f y) ∧ ∀ x ∈ S, ∀ c < f x, ∃ y ∈ S, r y < r x ∧
      G.Adj x y ∧ f y = c

/-- **Uniqueness from the local witnesses.** An independently supplied labeling
passes the properness and predecessor tests exactly when it agrees with the computed
first-fit run at every vertex of the induced graph.

Source: Ohsugi et al., [§3, p. 7](https://arxiv.org/pdf/1911.12345v2#page=7); this certificate characterization follows directly from first-fit. -/
public theorem local_iff {G : SimpleGraph V} [DecidableRel G.Adj] {r : V → ℕ} (inj :
    Injective r) {S : Finset V} {f : V → ℕ} : LocalGreedy G r S f ↔ ∀ v ∈ S, f v =
      greedy G r S v := by
  constructor
  · intro h v vm
    have agree (k : ℕ) (v : V) (rank : r v = k) (vm : v ∈ S) : f v = greedy G r S v := by
      induction k using Nat.strong_induction_on generalizing v with
      | ind k ih =>
        rw [greedy_eq vm]; symm; apply firstFree_eq
        · intro m; obtain ⟨y, ym, eq⟩ := mem_image.mp m; obtain ⟨ys, lt, adj⟩ := mem_filter.mp ym
          exact h.1 v vm y ys adj ((ih _ (lt.trans_eq rank) y rfl ys).trans eq).symm
        · intro i lt; obtain ⟨y, ys, less, adj, eq⟩ := h.2 v vm i lt
          refine mem_image.mpr ⟨y, mem_filter.mpr ⟨ys, less, adj⟩, ?_⟩
          exact (ih _ (less.trans_eq rank) y rfl ys).symm.trans eq
    exact agree _ v rfl vm
  · intro eq; constructor
    · intro x xm y ym adj; rw [eq x xm, eq y ym]; exact distinct inj xm ym adj
    · intro x xm c lt; rw [eq x xm] at lt; obtain ⟨y, ys, less, adj, col⟩ := previous xm lt
      exact ⟨y, ys, less, adj, (eq y ys).trans col⟩

/-- **Only rank comparisons matter.** Strictly relabeling ranks, introducing
gaps, or changing ranks outside the surviving set leaves the coloring there
unchanged, provided the two orders agree on that set and both rank maps are injective.

Source: Ohsugi et al., [§3, p. 7](https://arxiv.org/pdf/1911.12345v2#page=7), induced ordering rather than absolute rank labels. -/
public theorem order_invariance {G : SimpleGraph V} [DecidableRel G.Adj] {r t : V → ℕ} (ri :
    Injective r) (ti : Injective t) {S : Finset V} (same : ∀ x ∈ S, ∀ y ∈ S, r x < r y ↔
      t x < t y) : ∀ x ∈ S, greedy G r S x = greedy G t S x := by
  apply (local_iff ti).mp; constructor
  · intro x xm y ym ed; exact distinct ri xm ym ed
  · intro x xm c lt
    obtain ⟨y, ym, less, adj, col⟩ := previous xm lt
    exact ⟨y, ym, (same y ym x xm).mp less, adj, col⟩

/-- **Ordered obstruction scan.** Each tuple is in path order; the reversed path
can be a second tuple for the same witness. The search is over quadruples, not over
all vertex subsets or all optimal colorings.

Source: Ohsugi et al., [§3, p. 7, citing Chvátal, Thm. 1](https://arxiv.org/pdf/1911.12345v2#page=7). -/
@[expose] public def badPaths (G : SimpleGraph V) [DecidableRel G.Adj] (r : V → ℕ) : Finset
    (V × V × V × V) := by
  letI (a b c d : V) : Decidable (Obstruction G r a b c d) := by unfold Obstruction; infer_instance
  exact univ.filter fun (a, b, c, d) => decide (Obstruction G r a b c d)

/-- **Exactness of each reported path.** A positive tuple witnesses all the edge,
nonedge and rank tests and can be checked without computing a chromatic number.

Source: Ohsugi et al., [§3, p. 7](https://arxiv.org/pdf/1911.12345v2#page=7), obstructing four-path. -/
public theorem mem_badPaths {G : SimpleGraph V} [DecidableRel G.Adj] {r : V → ℕ} {a b c d : V} :
    (a, b, c, d) ∈ badPaths G r ↔ Obstruction G r a b c d := by
  simp [badPaths]

/-- **Checking the exact rank predicate of the recognition problem.** The
scan is empty exactly for the existing `IsPerfectOrder`, even for tied ranks. To
interpret ranks as a linear order one must additionally check injectivity.

Source: Ohsugi et al., [§3, p. 7](https://arxiv.org/pdf/1911.12345v2#page=7); comparison with the rank definition used by the recognition instance. -/
public theorem badPaths_empty {G : SimpleGraph V} [DecidableRel G.Adj] {r : V → ℕ} :
    badPaths G r = ∅ ↔ IsPerfectOrder G r := by
  constructor
  · intro empty a b c d ab bc cd ac bd ad ranks
    have m := mem_badPaths.mpr (show Obstruction G r a b c d from ⟨ab, bc, cd, ac, bd, ad, ranks⟩)
    rw [empty] at m; exact notMem_empty _ m
  · intro perfect; apply eq_empty_of_forall_notMem; rintro ⟨a, b, c, d⟩ m
    obtain ⟨ab, bc, cd, ac, bd, ad, ranks⟩ := mem_badPaths.mp m
    exact perfect a b c d ab bc cd ac bd ad ranks

/-- **Validate a supplied rank assignment.** Check for rank ties as well as
ordered-path obstructions. This verifies one order; it does not find an order or
solve the complexity classification of perfectly orderable graph recognition.

Source: Ohsugi et al., [§3, p. 7](https://arxiv.org/pdf/1911.12345v2#page=7); the finite checker implements the distinct-rank criterion. -/
@[expose] public def checkOrder (G : SimpleGraph V) [DecidableRel G.Adj] (r : V → ℕ) := decide
    ((∀ x y, r x = r y → x = y) ∧ badPaths G r = ∅)

/-- **Semantic validity of an accepted rank map.** The boolean check accepts
precisely injective ranks whose greedy coloring is optimal on every induced carrier.

Source: Ohsugi et al., [§3, p. 7](https://arxiv.org/pdf/1911.12345v2#page=7), Chvátal's Theorem 1. -/
public theorem checkOrder_iff {G : SimpleGraph V} [DecidableRel G.Adj] (r : V → ℕ) :
    checkOrder G r = true ↔ Injective r ∧ ∀ S : Finset V, (colorCount G r S : ℕ∞) =
      (G.induce (S : Set V)).chromaticNumber := by
  rw [checkOrder, decide_eq_true_eq, badPaths_empty]; constructor
  · rintro ⟨ri, h⟩; exact ⟨fun _ _ => ri _ _, (perfectOrder_iff (fun _ _ => ri _ _)).mp h⟩
  · rintro ⟨ri, h⟩; exact ⟨fun _ _ => @ri _ _, (perfectOrder_iff ri).mpr h⟩

/-- **Semantic interpretation of feasibility for the encoded graph.** The rank
maps admitted by the existing feasibility definition are exactly the linear orders
for which every induced first-fit coloring is optimal. This is not a reduction,
NP-hardness proof, or retirement of the recognition wanted.

Source: Ohsugi et al., [§3, p. 7](https://arxiv.org/pdf/1911.12345v2#page=7); applies the theorem to the existing graph-of-instance encoding. -/
public theorem feasible_iff (i : PerfectlyOrderableGraphInstance) [DecidableRel (Graph i).Adj] :
    PerfectlyOrderableGraphFeasible i ↔ ∃ r : Fin i.1 → ℕ, Injective r ∧
      ∀ S : Finset (Fin i.1), (colorCount (Graph i) r S : ℕ∞) =
        ((Graph i).induce (S : Set (Fin i.1))).chromaticNumber := by
  constructor
  · rintro ⟨r, ri, ok⟩; exact ⟨r, ri, (perfectOrder_iff ri).mp ok⟩
  · rintro ⟨r, ri, opt⟩; exact ⟨r, ri, (perfectOrder_iff ri).mpr opt⟩


/-- **The recovered clique is maximum.** On each induced subgraph of a perfect
order both the greedy count and the cardinality of the constructed clique are the
library's clique number. This is equality on the induced graph, not merely an
independent postulate identifying clique and chromatic numbers.

Source: Ohsugi et al., [§3, p. 7](https://arxiv.org/pdf/1911.12345v2#page=7), perfect order and strong perfection. -/
public theorem maximum_clique {G : SimpleGraph V} [DecidableRel G.Adj] {r : V → ℕ} (inj :
    Injective r) (ord : IsPerfectOrder G r) (S : Finset V) :
    (witnessClique G r S).card = (G.induce (S : Set V)).cliqueNum ∧
      (G.induce (S : Set V)).cliqueNum = colorCount G r S := by
  let K := witnessClique G r S; have cert := witness_spec (G := G) inj S
  let lift (v : K) : ↥(S : Set V) := ⟨v.val, cert.1 v.prop⟩
  have fi : Injective lift := fun _ _ eq => Subtype.ext (congrArg
    (fun z : ↥(S : Set V) => z.val) eq)
  let T := (univ : Finset ↥K).image lift
  have sz : T.card = K.card := by simp [T, card_image_of_injective _ fi]
  have cl : (G.induce (S : Set V)).IsClique (T : Set ↥(S : Set V)) := by
    intro a am b bm ne; obtain ⟨u, _, rfl⟩ := mem_image.mp am; obtain ⟨v, _, rfl⟩ := mem_image.mp bm
    exact cert.2.1 u.prop v.prop (fun eq => ne (congrArg lift (Subtype.ext eq)))
  have le := cl.card_le_cliqueNum; rw [sz] at le
  have upper := (G.induce (S : Set V)).cliqueNum_le_chromaticNumber
  rw [← optimal_of_no_obstruction inj ord S] at upper
  have back : (G.induce (S : Set V)).cliqueNum ≤ colorCount G r S := by exact_mod_cast upper
  have size := cert.2.2 ord; exact ⟨le_antisymm le (size ▸ back), le_antisymm back (size ▸ le)⟩

end SimpleGraph.ChvatalPerfectOrder
