/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.SimpleGraph.FishburnIntervalOrders.Endpoints
public import MathlibExt.Combinatorics.SimpleGraph.TransitiveOrientation
public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Fishburn's interval orders and the Gilmore–Hoffman interval graph criterion

For a finite strict partial order, incomparable predecessor sets reveal two independent
two-chains. If the predecessor sets form a chain, their distinct levels give a closed
integer interval for each vertex. Strict separation represents the order; intersection
represents incomparability. Thus an ordinary interval graph is exactly a graph with
no induced four-cycle whose complement admits a transitive orientation.
-/
namespace SimpleGraph.FishburnIntervalOrders
open Finset Function
variable {V : Type*} {r : V → V → Prop}

/-- **Closed interval intersections represent an ordinary simple graph.** Only
distinct labels are tested for adjacency. Neither lengths nor containments are
restricted, and sharing a single endpoint gives an edge.

Source: Fiori-Carones–Marcone, [§1, p. 1](https://arxiv.org/pdf/2101.09111v2#page=1), for intersections. Their Def. 4.1 (p. 8) requires positive-length closed models; here singleton
intervals are allowed and self-loops excluded. -/
@[expose] public def GraphModel {T : Type*} [LinearOrder T] (G : SimpleGraph V) (l h : V → T) :=
    (∀ v, l v ≤ h v) ∧ ∀ x y, x ≠ y → (G.Adj x y ↔ (Set.Icc (l x) (h x) ∩ Set.Icc (l y)
      (h y)).Nonempty)

/-- **Ordinary interval graph on its original labels.** Real closed intervals
may have unequal lengths and strictly contain each other.

Source: Fiori-Carones–Marcone, [§1, p. 1](https://arxiv.org/pdf/2101.09111v2#page=1). -/
@[expose] public def IsInterval (G : SimpleGraph V) := ∃ l h : V → ℝ, GraphModel G l h
private lemma hit {T : Type*} [LinearOrder T] {a b c d : T} (ab : a ≤ b) (cd : c ≤ d) :
    (Set.Icc a b ∩ Set.Icc c d).Nonempty ↔ ¬(b < c ∨ d < a) := by
  constructor
  · rintro ⟨v, ⟨av, vb⟩, cv, vd⟩ (bc | da)
    · exact bc.not_ge (cv.trans vb)
    · exact da.not_ge (av.trans vd)
  · intro no
    exact ⟨max a c, ⟨le_max_left .., max_le ab (le_of_not_gt (fun e => no (.inl e)))⟩,
      le_max_right .., max_le (le_of_not_gt (fun e => no (.inr e))) cd⟩
private lemma support {G : SimpleGraph V} (ori : Gᶜ.IsTransitiveOrientation r) (x y : V) :
    Gᶜ.Adj x y ↔ r x y ∨ r y x := ((isTransitiveOrientation_iff _ _).mp ori).1 x y
private lemma strict_of_orientation {G : SimpleGraph V} (ori : Gᶜ.IsTransitiveOrientation r) :
    IsStrictOrder V r := by
  refine {irrefl := fun x h => (Gᶜ.loopless.irrefl x) ((support ori x x).mpr (.inl h)), trans := ?_}
  intro x y z a b; exact ((isTransitiveOrientation_iff _ _).mp ori).2 a b
private lemma graph_apart {G : SimpleGraph V} (ori : Gᶜ.IsTransitiveOrientation r) {x y : V} :
    G.Adj x y ↔ Apart r x y := by
  constructor
  · intro ed
    have no : ¬(r x y ∨ r y x) := fun h => ((G.compl_adj ..).mp ((support ori _ _).mpr h)).2 ed
    exact ⟨ed.ne, fun h => no (.inl h), fun h => no (.inr h)⟩
  · rintro ⟨ne, xy, yx⟩
    by_contra no; exact ((support ori _ _).mp ((G.compl_adj ..).mpr ⟨ne, no⟩)).elim xy yx
private lemma model_from_orientation {T : Type*} [LinearOrder T] {G : SimpleGraph V} (ori :
    Gᶜ.IsTransitiveOrientation r) {l h : V → T} (rep : Represents r l h) : GraphModel G l h := by
  refine ⟨rep.1, ?_⟩
  intro x y ne; rw [hit (rep.1 _) (rep.1 _), ← rep.2, ← rep.2, graph_apart ori]; simp [Apart, ne]
private lemma orientation_from_model {T : Type*} [LinearOrder T] {G : SimpleGraph V} {l h :
    V → T} (model : GraphModel G l h) : Gᶜ.IsTransitiveOrientation (fun x y => h x < l y) := by
  classical
  apply (isTransitiveOrientation_iff _ _).mpr; constructor
  · intro x y; by_cases ne : x = y
    · subst y; simp [(model.1 _).not_gt]
    · rw [compl_adj, model.2 x y ne, hit (model.1 _) (model.1 _)]
      simp only [not_not]; exact and_iff_right ne
  · intro x y z xy yz; exact (xy.trans_le (model.1 y)).trans yz

/-- **Induced four-cycle in a specified cyclic listing.** Consecutive pairs are
edges and both diagonals are genuine nonedges between distinct vertices. No square
with a chord is reported as a forbidden cycle.

Source: Fiori-Carones–Marcone, [Thm. 4.5, p. 9](https://arxiv.org/pdf/2101.09111v2#page=9). -/
@[expose] public def Square (G : SimpleGraph V) (a b c d : V) :=
    G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a ∧ a ≠ c ∧ b ≠ d ∧ ¬G.Adj a c ∧ ¬G.Adj b d
private lemma square_embedding {G : SimpleGraph V} {a b c d : V} (sq : Square G a b c d) :
    (cycleGraph 4).IsIndContained G := by
  obtain ⟨ab, bc, cd, da, ac, bd, nac, nbd⟩ := sq; let f : Fin 4 → V := ![a, b, c, d]
  have fi : Injective f := by
    intro i j eq; fin_cases i <;> fin_cases j <;> simp [f, Fin.isValue] at eq ⊢ <;> grind
  refine ⟨⟨⟨f, fi⟩, ?_⟩⟩; intro i j
  have ba := ab.symm; have cb := bc.symm; have dc := cd.symm; have ad := da.symm
  have nca : ¬G.Adj c a := fun e => nac e.symm; have ndb : ¬G.Adj d b := fun e => nbd e.symm
  change G.Adj (f i) (f j) ↔ (cycleGraph 4).Adj i j
  fin_cases i <;> fin_cases j <;> first
    | exact iff_of_true (by assumption) (by decide)
    | exact iff_of_false (by first | assumption | exact G.loopless.irrefl _) (by decide)
private lemma embedding_square {G : SimpleGraph V} (emb : (cycleGraph 4).IsIndContained G) :
    ∃ a b c d, Square G a b c d := by
  obtain ⟨f⟩ := emb
  exact ⟨f 0, f 1, f 2, f 3, f.map_adj_iff.mpr (by decide), f.map_adj_iff.mpr (by decide),
    f.map_adj_iff.mpr (by decide), f.map_adj_iff.mpr (by decide), f.injective.ne (by decide),
      f.injective.ne (by decide), mt f.map_adj_iff.mp (by decide), mt f.map_adj_iff.mp (by decide)⟩
private lemma square_of_two {G : SimpleGraph V} (ori : Gᶜ.IsTransitiveOrientation r) {a b c d :
    V} (two : TwoTwo r a b c d) : Square G a c b d := by
  obtain ⟨ab, cd, ac, ad, bc, bd⟩ := two
  have u := (support ori a b).mpr (.inl ab); have v := (support ori c d).mpr (.inl cd)
  exact ⟨(graph_apart ori).mpr ac, ((graph_apart ori).mpr bc).symm, (graph_apart ori).mpr bd,
    ((graph_apart ori).mpr ad).symm, u.ne, v.ne, ((G.compl_adj ..).mp u).2,
      ((G.compl_adj ..).mp v).2⟩
private lemma two_of_square {G : SimpleGraph V} (ori : Gᶜ.IsTransitiveOrientation r) {a b c d :
    V} (sq : Square G a b c d) : ¬Free r := by
  obtain ⟨ab, bc, cd, da, ac, bd, nac, nbd⟩ := sq
  have p := (support ori _ _).mp ((G.compl_adj ..).mpr ⟨ac, nac⟩)
  have q := (support ori _ _).mp ((G.compl_adj ..).mpr ⟨bd, nbd⟩)
  have apart {x y : V} (e : G.Adj x y) : Apart r x y := (graph_apart ori).mp e
  -- The two missing diagonals can independently point either way.
  intro free; apply free; rcases p with ac'|ca' <;> rcases q with bd'|db'
  · exact ⟨a, c, b, d, ac', bd', apart ab, apart da.symm, apart bc.symm, apart cd⟩
  · exact ⟨a, c, d, b, ac', db', apart da.symm, apart ab, apart cd, apart bc.symm⟩
  · exact ⟨c, a, b, d, ca', bd', apart bc.symm, apart cd, apart ab, apart da.symm⟩
  · exact ⟨c, a, d, b, ca', db', apart cd, apart bc.symm, apart da.symm, apart ab⟩

/-- **The obstruction is independent of the transitive orientation chosen.**
For every transitive orientation of the complement, an induced 2+2 is equivalent
to an induced copy of Mathlib's four-cycle in the original graph. Its two chains
are the two oriented diagonals, not consecutive edges of the four-cycle.

Source: Fiori-Carones–Marcone, [§2, Def. 2.1, p. 3 and Thm. 4.5, p. 9](https://arxiv.org/pdf/2101.09111v2#page=9). -/
public theorem free_iff_no_square {G : SimpleGraph V} (ori : Gᶜ.IsTransitiveOrientation r) :
    Free r ↔ ¬(cycleGraph 4).IsIndContained G := by
  constructor
  · intro free emb; obtain ⟨a, b, c, d, sq⟩ := embedding_square emb; exact two_of_square ori sq free
  · rintro no ⟨a, b, c, d, two⟩; exact no (square_embedding (square_of_two ori two))

/-- **Gilmore–Hoffman characterization of ordinary interval graphs.** A finite
graph has a closed real interval model exactly when it has no induced four-cycle
and its complement has a transitive orientation. Neither condition is replaced by
a claim that an arbitrary orientation of the complement suffices.

Source: P. C. Gilmore and A. J. Hoffman, *A characterization of comparability graphs and of interval graphs* (not read; unverified); Fiori-Carones–Marcone, [Thm. 4.5, p. 9](https://arxiv.org/pdf/2101.09111v2#page=9). -/
public theorem gilmore_hoffman [Finite V] (G : SimpleGraph V) : IsInterval G ↔
    (∃ r, Gᶜ.IsTransitiveOrientation r) ∧ ¬(cycleGraph 4).IsIndContained G := by
  constructor
  · rintro ⟨l, h, model⟩
    have ori := orientation_from_model model
    let _ := strict_of_orientation ori
    exact ⟨⟨_, ori⟩, (free_iff_no_square ori).mp ((fishburn _).mp
      ⟨l, h, model.1, fun _ _ => Iff.rfl⟩)⟩
  · rintro ⟨⟨r, ori⟩, no⟩; let _ := strict_of_orientation ori
    obtain ⟨l, h, rep⟩ := (fishburn r).mpr ((free_iff_no_square ori).mpr no)
    exact ⟨l, h, model_from_orientation ori rep⟩

/-- **Induced four-cycles of the original graph.** The order is cyclic; both
diagonals must be absent. The same square can occur in several cyclic listings.

Source: Fiori-Carones–Marcone, [Thm. 4.5, p. 9](https://arxiv.org/pdf/2101.09111v2#page=9); explicit witnesses in a loopless graph. -/
@[expose] public def squares [Fintype V] [DecidableEq V] (G :
    SimpleGraph V) [DecidableRel G.Adj] : Finset (V × V × V × V) := by
  letI (a b c d : V) : Decidable (Square G a b c d) := by unfold Square; infer_instance
  exact univ.filter fun (a, b, c, d) => decide (Square G a b c d)

/-- **Four-cycle scan versus induced containment.** The executable nonedge and
edge tests agree with induced embedding of the actual four-cycle graph.

Source: Fiori-Carones–Marcone, [Thm. 4.5, p. 9](https://arxiv.org/pdf/2101.09111v2#page=9). -/
public theorem squares_empty [Fintype V] [DecidableEq V] (G :
    SimpleGraph V) [DecidableRel G.Adj] : squares G = ∅ ↔ ¬(cycleGraph 4).IsIndContained G := by
  have mem (a b c d : V) : (a, b, c, d) ∈ squares G ↔ Square G a b c d := by simp [squares]
  constructor
  · intro eq emb
    obtain ⟨a, b, c, d, sq⟩ := embedding_square emb
    have m := (mem ..).mpr sq; rw [eq] at m; exact notMem_empty _ m
  · intro no
    apply eq_empty_of_forall_notMem
    rintro ⟨a, b, c, d⟩ m; exact no (square_embedding ((mem ..).mp m))

section Search
variable {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

/-- **Complement edges with one representative per unordered pair.** A mask
selects the pairs to orient from smaller to larger label. Each other complement
edge receives the reverse direction; original graph edges receive neither.

Source: Fiori-Carones–Marcone, [§2, Def. 2.1, p. 3](https://arxiv.org/pdf/2101.09111v2#page=3); finite orientation encoding derived here. -/
@[expose] public def pairs : Finset (Fin n × Fin n) := univ.filter fun (x, y) => x < y ∧ ¬G.Adj x y

/-- **Decode an orientation mask on original labels.** The comparison of labels
is used only to store the orientation bit. A transitive complement orientation
need not itself agree with the numerical order of the labels.

Source: Fiori-Carones–Marcone, [§2, Def. 2.1, p. 3](https://arxiv.org/pdf/2101.09111v2#page=3); finite orientation encoding derived here. -/
@[expose] public def direction (M : Finset (Fin n × Fin n)) (x y : Fin n) := ¬G.Adj x y ∧
    (x < y ∧ (x, y) ∈ M ∨ y < x ∧ (y, x) ∉ M)
/-- **Decidable direction in a stored orientation.** Both adjacency and the
selected comparison bit are inspected on the input labels.

Source: Fiori-Carones–Marcone, [§2, Def. 2.1, p. 3](https://arxiv.org/pdf/2101.09111v2#page=3); finite encoding derived here. -/
public instance directionDec (M : Finset (Fin n × Fin n)) : DecidableRel (direction G M) :=
  fun _ _ => by unfold direction; infer_instance
omit [DecidableRel G.Adj] in
private lemma covers (M : Finset (Fin n × Fin n)) (x y : Fin n) :
    Gᶜ.Adj x y ↔ direction G M x y ∨ direction G M y x := by
  rw [compl_adj]; rcases lt_trichotomy x y with lt | rfl | lt
  · simp [direction, lt, lt.ne, lt.not_gt, G.adj_comm y x]; tauto
  · simp [direction]
  · simp [direction, lt, lt.ne.symm, lt.not_gt, G.adj_comm y x]; tauto

/-- **All transitive orientations of the complement.** Try only masks of actual
complement pairs, then test transitivity. The finite search is exhaustive and is
not claimed to implement polynomial-time transitive orientation.

Source: Fiori-Carones–Marcone, [§2, p. 3 and Thm. 4.5, p. 9](https://arxiv.org/pdf/2101.09111v2#page=9); finite search derived here. -/
@[expose] public def masks := (pairs G).powerset.filter fun M => ∀ x y z, direction G M x y →
  direction G M y z → direction G M x z

/-- **Mask validity on the complement.** Membership means the support uses only
complement pairs and the decoded relation satisfies the existing transitive-orientation
predicate, including the orientation of every edge in the complement.

Source: Fiori-Carones–Marcone, [§2, Def. 2.1, p. 3](https://arxiv.org/pdf/2101.09111v2#page=3). -/
public theorem mem_masks (M : Finset (Fin n × Fin n)) :
    M ∈ masks G ↔ M ⊆ pairs G ∧ Gᶜ.IsTransitiveOrientation (direction G M) := by
  rw [masks, mem_filter, mem_powerset, isTransitiveOrientation_iff]; constructor
  · rintro ⟨sub, t⟩; exact ⟨sub, covers G M, fun {_ _ _} => t _ _ _⟩
  · rintro ⟨sub, _, tr⟩; exact ⟨sub, fun _ _ _ a b => tr a b⟩
/-- **Each transitive complement orientation has exactly one mask.** The enumeration
neither loses an orientation nor counts extra encodings differing only at graph edges
or diagonal pairs, even when multiple orientations realize the same interval graph.

Source: Fiori-Carones–Marcone, [§2, Def. 2.1, p. 3](https://arxiv.org/pdf/2101.09111v2#page=3); this finite coding bijection is derived here. -/
public theorem mask_unique {r : Fin n → Fin n → Prop} (ori : Gᶜ.IsTransitiveOrientation r) :
    ∃! M, M ∈ masks G ∧ ∀ x y, direction G M x y ↔ r x y := by
  classical
  -- Record just the upward-pointing complement pairs; all other bits are forced.
  let M := (pairs G).filter fun p => r p.1 p.2
  have sub : M ⊆ pairs G := filter_subset ..
  have same {x y : Fin n} : direction G M x y ↔ r x y := by
    have sw {u v : Fin n} (rv : r u v) := (G.compl_adj u v).mp ((support ori u v).mpr (.inl rv))
    have asym {u v : Fin n} (uv : r u v) : ¬r v u := by
      let h := strict_of_orientation ori; exact fun vu => h.irrefl u (h.trans u v u uv vu)
    rcases lt_trichotomy x y with lt | rfl | lt
    · simp only [direction, M, pairs, mem_filter, mem_univ, true_and, lt, lt.not_gt, or_false,
        false_and, not_false_eq_true]
      exact ⟨fun h => h.2.2, fun xy => ⟨(sw xy).2, (sw xy).2, xy⟩⟩
    · have irr := (strict_of_orientation ori).irrefl x; simp [direction, irr]
    · constructor
      · rintro ⟨no, h⟩; have notM := ((h.resolve_left (fun m => lt.not_gt m.1))).2
        have back : ¬r y x := fun yx => notM (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, lt,
          (sw yx).2⟩, yx⟩)
        exact ((support ori _ _).mp ((G.compl_adj ..).mpr ⟨lt.ne.symm, no⟩)).resolve_right back
      · intro xy; exact ⟨(sw xy).2, Or.inr ⟨lt, fun m => asym xy (mem_filter.mp m).2⟩⟩
  have trn := ((isTransitiveOrientation_iff _ _).mp ori).2
  have valid := (mem_masks G M).mpr ⟨sub, (isTransitiveOrientation_iff _ _).mpr ⟨covers G M, fun
    {_ _ _} a b => same.mpr (trn (same.mp a) (same.mp b))⟩⟩
  refine ⟨M, ⟨valid, fun _ _ => same⟩, ?_⟩; rintro B ⟨ok, decode⟩
  ext ⟨x, y⟩; by_cases pair : (x, y) ∈ pairs G
  · obtain ⟨_, lt, no⟩ := mem_filter.mp pair
    have eq := (decode x y).trans (same (x := x) (y := y)).symm
    simpa [direction, lt, lt.not_gt, no] using eq
  · exact ⟨fun b => (pair (((mem_masks G B).mp ok).1 b)).elim, fun m => (pair (sub m)).elim⟩

/-- **Complete graph recognizer, with two separate rejection reasons.** A graph
must have no induced four-cycle and at least one transitive orientation of its
complement. Failure of an individual orientation is not by itself a graph obstruction.

Source: Fiori-Carones–Marcone, [Thm. 4.5, p. 9](https://arxiv.org/pdf/2101.09111v2#page=9); exhaustive finite checker derived here. -/
@[expose] public def recognize := decide (squares G = ∅ ∧ (masks G).Nonempty)

/-- **Recognition correctness for arbitrary real interval models.** The boolean
is true exactly when some family of closed real intervals realizes the input graph.
It does not require that the graph be proper interval or have no induced claw.

Source: Fiori-Carones–Marcone, [Thm. 4.5, p. 9](https://arxiv.org/pdf/2101.09111v2#page=9). -/
public theorem recognize_iff : recognize G = true ↔ IsInterval G := by
  rw [recognize, decide_eq_true_eq, squares_empty, gilmore_hoffman]; constructor
  · rintro ⟨no, M, mm⟩; exact ⟨⟨_, ((mem_masks G M).mp mm).2⟩, no⟩
  · rintro ⟨⟨r, ori⟩, no⟩; obtain ⟨M, ok, _⟩ := mask_unique G ori; exact ⟨no, M, ok.1⟩
end Search

/-- **Integer interval model for any successful graph certificate.** A transitive
complement mask and the absence of an induced square determine a strict interval
order on the labels. Its canonical integer endpoints realize the original graph
by actual closed intersection, not just a graph with the same cardinality.

Source: Fiori-Carones–Marcone, [Thm. 4.5, p. 9](https://arxiv.org/pdf/2101.09111v2#page=9); Biró et al., [§2, p. 5](https://arxiv.org/pdf/2410.21468v1#page=5). -/
public theorem model_of_mask {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {M : Finset
    (Fin n × Fin n)} (valid : M ∈ masks G) (clear : squares G =
      ∅) : GraphModel G (left (direction G M)) (right (direction G M)) := by
  have ori := ((mem_masks G _).mp valid).2; let _ := strict_of_orientation ori
  exact model_from_orientation ori (canonical _ ((free_iff_no_square ori).mpr
    ((squares_empty G).mp clear)))

end SimpleGraph.FishburnIntervalOrders
