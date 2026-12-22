/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Combinatorics.Digraph.Orientation
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import MathlibExt.Combinatorics.SimpleGraph.Dichromatic
public import MathlibExt.Combinatorics.SimpleGraph.Bridgeless
import Mathlib.Data.Set.Card
import Mathlib.Data.Finset.Max

/-!
# Strong orientations extending prescribed directions

Use a loopless digraph as a mixed simple graph: a one-way link is prescribed, and the two
opposite arcs of a two-way link represent **one** undirected edge. Refinement removes arcs
but keeps the underlying simple graph. Thus it cannot reverse a prescribed direction.
-/

namespace Digraph

open Relation SimpleGraph Finset

variable {V : Type*} (D : Digraph V)

/-- **Removing a single allowed direction.** Delete only the arc from $a$ to $b$. If the
edge was two-way and its ends are distinct, the direction from $b$ to $a$ remains available.

Source: A. Aamand, N. Hjuler, J. Holm and E. Rotenberg, *One-Way Trail Orientations*,
[§1, p. 2](https://arxiv.org/pdf/1708.07389v1#page=2), for turning two-way links into one-way links. -/
@[expose] public def eraseArc (a b : V) : Digraph V := ⟨fun x y => D.Adj x y ∧ ¬(x = a ∧ y = b)⟩

/-- **Deleting a mixed link in both directions.** All allowed traversals of one underlying
edge are removed, while the status of every other edge is unchanged.

Source: A. Aamand et al., *One-Way Trail Orientations*,
[§4, Theorem 4 and footnote 4, p. 5](https://arxiv.org/pdf/1708.07389v1#page=5),
for testing an undirected edge by deleting it altogether. -/
@[expose] public def deleteLink (e : Sym2 V) : Digraph V := ⟨fun x y => D.Adj x y ∧ s(x, y) ≠ e⟩

public instance [DecidableEq V] [DecidableRel D.Adj] (a b : V) :
    DecidableRel (D.eraseArc a b).Adj :=
  fun x y => inferInstanceAs (Decidable (D.Adj x y ∧ ¬(x = a ∧ y = b)))

public instance [DecidableEq V] [DecidableRel D.Adj] (e : Sym2 V) :
    DecidableRel (D.deleteLink e).Adj :=
  fun x y => inferInstanceAs (Decidable (D.Adj x y ∧ s(x, y) ≠ e))

private abbrev off (e : Sym2 V) := (D.deleteLink e).Adj

private lemma erase_le (a b : V) : D.eraseArc a b ≤ D := fun _ _ h => h.1

private lemma off_to_erase {a b : V} : off D s(a, b) ≤ (D.eraseArc a b).Adj :=
  fun _ _ h => ⟨h.1, fun ⟨rfl, rfl⟩ => h.2 rfl⟩

-- After deleting a -> b, any remaining traversal of the undirected link returns to a.
-- Restart the walk there. In particular, no shortest-path or finiteness assumption is needed.
private lemma clean {a b z : V} (p : ReflTransGen (D.eraseArc a b).Adj a z) :
    ReflTransGen (off D s(a, b)) a z := by
  induction p with
  | refl => exact .refl
  | @tail x y _ h ih =>
    by_cases eq : s(x, y) = s(a, b)
    · obtain same | ⟨_, rfl⟩ := Sym2.eq_iff.mp eq
      · exact (h.2 same).elim
      · exact .refl
    · exact ih.tail ⟨h.1, eq⟩

private lemma simulate {a b : V} (alt : ReflTransGen (off D s(a, b)) a b) {x y : V}
    (p : ReflTransGen D.Adj x y) : ReflTransGen (D.eraseArc a b).Adj x y := by
  refine reflTransGen_closed ?_ _ _ p; intro u v h
  by_cases same : u = a ∧ v = b
  · obtain ⟨rfl, rfl⟩ := same; exact ReflTransGen.mono (off_to_erase D) _ _ alt
  · exact .single ⟨h, same⟩

private lemma under_erase {a b : V} (rev : D.Adj b a) :
    (D.eraseArc a b).toSimpleGraphInclusive = D.toSimpleGraphInclusive := by
  apply le_antisymm (toSimpleGraphInclusive_mono (erase_le D a b)); intro x y h
  change x ≠ y ∧ (_ ∨ _) at h ⊢
  refine ⟨h.1, ?_⟩
  rcases h.2 with fwd | back
  · by_cases eq : x = a ∧ y = b
    · obtain ⟨rfl, rfl⟩ := eq; exact Or.inr ⟨rev, fun bad => h.1 bad.1.symm⟩
    · exact Or.inl ⟨fwd, eq⟩
  · by_cases eq : y = a ∧ x = b
    · obtain ⟨rfl, rfl⟩ := eq; exact Or.inl ⟨rev, fun bad => h.1 bad.1⟩
    · exact Or.inr ⟨back, eq⟩

private lemma sources {a b z : V} (p : ReflTransGen D.Adj a z) :
    ReflTransGen (off D s(a, b)) a z ∨ ReflTransGen (off D s(a, b)) b z := by
  induction p with
  | refl => exact Or.inl .refl
  | @tail x y _ h ih =>
    by_cases eq : s(x, y) = s(a, b)
    · obtain ⟨_, rfl⟩ | ⟨_, rfl⟩ := Sym2.eq_iff.mp eq
      · exact Or.inr .refl
      · exact Or.inl .refl
    · exact ih.imp (fun q => q.tail ⟨h, eq⟩) (fun q => q.tail ⟨h, eq⟩)

private lemma sinks {a b z : V} (p : ReflTransGen D.Adj z a) :
    ReflTransGen (off D s(a, b)) z a ∨ ReflTransGen (off D s(a, b)) z b := by
  induction p using ReflTransGen.head_induction_on with
  | refl => exact Or.inl .refl
  | @head x y h _ ih =>
    by_cases eq : s(x, y) = s(a, b)
    · obtain ⟨rfl, _⟩ | ⟨rfl, _⟩ := Sym2.eq_iff.mp eq
      · exact Or.inl .refl
      · exact Or.inr .refl
    · exact ih.imp (.head ⟨h, eq⟩) (.head ⟨h, eq⟩)

/-- **Underlying edges internal to strong components.** Retain an undirected edge exactly
when its endpoints can reach each other in the mixed graph. Thus this spanning simple graph
is the disjoint union of the underlying graphs of the strong components.

Source: A. Aamand et al., *One-Way Trail Orientations*,
[§§1–2, pp. 2–3](https://arxiv.org/pdf/1708.07389v1#page=2), for mixed-graph reachability.
The restriction to mutually reachable endpoints is used here to treat arbitrary inputs. -/
@[expose] public def strongComponentEdges : SimpleGraph V where
  Adj x y := D.toSimpleGraphInclusive.Adj x y ∧ ReflTransGen D.Adj x y ∧ ReflTransGen D.Adj y x
  symm.symm _ _ h := ⟨h.1.symm, h.2.2, h.2.1⟩
  loopless.irrefl _ h := h.1.ne rfl

private lemma component_edges_of_strong (strong : ∀ x y, ReflTransGen D.Adj x y) :
    D.strongComponentEdges = D.toSimpleGraphInclusive := by
  ext x y; exact ⟨And.left, fun h => ⟨h, strong x y, strong y x⟩⟩

private lemma keep_core {e : Sym2 V} {a z : V} (p : ReflTransGen (off D e) a z)
    (ret : ReflTransGen D.Adj z a) : (D.strongComponentEdges.deleteEdges {e}).Reachable a z := by
  rw [reachable_iff_reflTransGen]
  induction p with
  | refl => exact .refl
  | @tail x y q h ih =>
    have retX := ReflTransGen.head h.1 ret
    have ax : ReflTransGen D.Adj a x := ReflTransGen.mono (fun _ _ h => h.1) _ _ q
    by_cases eq : x = y
    · exact eq ▸ ih retX
    · apply (ih retX).tail
      exact deleteEdges_adj.mpr ⟨⟨⟨eq, Or.inl h.1⟩, .single h.1, ret.trans ax⟩, h.2⟩

-- With the link removed, if neither endpoint reaches the other, the forward reach set
-- from a is closed even under *backwards* steps of the remaining graph. An undirected
-- detour would then put b in that set, a contradiction.
private lemma alternatives {a b : V}
    (noBridge : ¬D.strongComponentEdges.IsBridge s(a, b)) :
    ReflTransGen (off D s(a, b)) a b ∨ ReflTransGen (off D s(a, b)) b a := by
  classical
  by_contra! no
  obtain ⟨notAB, notBA⟩ := no
  have weak : (D.strongComponentEdges.deleteEdges {s(a, b)}).Reachable a b :=
    not_not.mp (isBridge_iff.mpr.mt noBridge)
  have propagate {z : V} (p : ReflTransGen (D.strongComponentEdges.deleteEdges {s(a, b)}).Adj a z) :
      ReflTransGen (off D s(a, b)) a z ∧ ReflTransGen D.Adj z a := by
    induction p with
    | refl => exact ⟨.refl, .refl⟩
    | @tail x y _ h ih =>
      obtain ⟨under, avoid⟩ := deleteEdges_adj.mp h
      refine ⟨?_, under.2.2.trans ih.2⟩
      obtain fwd | back := under.1.2
      · exact ih.1.tail ⟨fwd, avoid⟩
      · have ax : ReflTransGen D.Adj a x := ReflTransGen.mono (fun _ _ h => h.1) _ _ ih.1
        obtain ay | by' := sources D (b := b) (ax.trans under.2.1)
        · exact ay
        · have yx : ReflTransGen (off D s(a, b)) y x := .single ⟨back, by rwa [Sym2.eq_swap]⟩
          obtain xa | xb := sinks D (b := b) ih.2
          · exact (notBA (by'.trans (yx.trans xa))).elim
          · exact (notAB (ih.1.trans xb)).elim
  rw [reachable_iff_reflTransGen] at weak
  exact notAB (propagate weak).1

/-- **Which direction can a two-way edge lose?** In a strongly connected mixed graph,
removing the direction $a\to b$ preserves strong connectivity exactly when there is a
directed detour from $a$ to $b$ avoiding the whole link. Neither finiteness nor an initially
two-way link is required.

Source: A. Aamand et al., *One-Way Trail Orientations*,
[§4, footnote 4, p. 5](https://arxiv.org/pdf/1708.07389v1#page=5), for forced directions in
mixed graphs. The directional test in this generality is not stated there and is proved here. -/
public theorem eraseArc_strong_iff_detour (strong : ∀ x y, ReflTransGen D.Adj x y) (a b : V) :
    (∀ x y, ReflTransGen (D.eraseArc a b).Adj x y) ↔ ReflTransGen (D.deleteLink s(a, b)).Adj a b :=
  ⟨fun h => clean D (h a b), fun alt x y => simulate D alt (strong x y)⟩

private abbrev bridges (G : SimpleGraph V) := {e ∈ G.edgeSet | G.IsBridge e}

private lemma shrink {a b : V} (ne : a ≠ b) (fwd : D.Adj a b) (back : D.Adj b a) :
    (D.eraseArc a b).toSimpleGraphStrict.edgeSet ⊂ D.toSimpleGraphStrict.edgeSet := by
  apply Set.ssubset_iff_subset_ne.mpr
  refine ⟨edgeSet_mono (toSimpleGraphStrict_mono (erase_le D a b)), ?_⟩
  intro eq
  have present : s(a, b) ∈ D.toSimpleGraphStrict.edgeSet := ⟨ne, fwd, back⟩
  have lost : s(a, b) ∉ (D.eraseArc a b).toSimpleGraphStrict.edgeSet := fun h => h.2.1.2 ⟨rfl, rfl⟩
  exact lost (eq ▸ present)

private abbrev preserves (O : Digraph V) := ∀ x y, ReflTransGen D.Adj x y ↔ ReflTransGen O.Adj x y

private lemma same_core {O : Digraph V}
    (under : O.toSimpleGraphInclusive = D.toSimpleGraphInclusive)
    (same : preserves D O) : O.strongComponentEdges = D.strongComponentEdges := by
  ext x y; change (_ ∧ _ ∧ _) ↔ _ ∧ _ ∧ _; rw [under, same x y, same y x]

private lemma needs_both_core {O : Digraph V}
    (under : O.toSimpleGraphInclusive = D.toSimpleGraphInclusive)
    (same : preserves D O) : bridges D.strongComponentEdges ⊆ O.toSimpleGraphStrict.edgeSet := by
  rw [← same_core D under same]; intro e h; induction e using Sym2.ind with | _ a b => ?_
  obtain ⟨edge, bridge⟩ := h
  have direct {x y : V} (adj : O.strongComponentEdges.Adj x y)
      (br : O.strongComponentEdges.IsBridge s(x, y)) :
      O.Adj x y := by
    by_contra no
    have sub : O ≤ O.eraseArc x y := fun i j h => ⟨h, fun ⟨eq, eq'⟩ => no (eq ▸ eq' ▸ h)⟩
    have alt := clean O (ReflTransGen.mono (fun _ _ h => sub h) _ _ adj.2.1)
    exact br (keep_core O alt adj.2.2)
  exact ⟨edge.1.ne, direct edge bridge, direct edge.symm (Sym2.eq_swap ▸ bridge)⟩

private lemma unavoidable {O : Digraph V} (strong : ∀ x y, ReflTransGen O.Adj x y)
    (under : O.toSimpleGraphInclusive = D.toSimpleGraphInclusive) :
    bridges D.toSimpleGraphInclusive ⊆ O.toSimpleGraphStrict.edgeSet := by
  have inc := needs_both_core O (O := O) rfl (fun _ _ => Iff.rfl)
  rwa [component_edges_of_strong O strong, under] at inc

/-- **Fewest two-way links preserving all directed reachability.** In any finite mixed
simple graph, even one that is not strongly connected, some refinement preserves every
ordered reachability pair and leaves exactly the bridges *internal to strong components*
two-way. Every reachability-preserving refinement on the same underlying graph must retain
each of these two-way links. Self-loops do not count as links.

Source: A. Aamand et al., *One-Way Trail Orientations*,
[§1, p. 2](https://arxiv.org/pdf/1708.07389v1#page=2), for the bridgeless, strongly connected
orientation theorem of Boesch and Tindell. F. Boesch and R. Tindell, *Robbins's theorem for
mixed multigraphs*, Amer. Math. Monthly 87 (1980), 716–719 (not read; unverified): in a
strongly connected mixed graph any two-way link that is not a bridge can be oriented keeping
strong connectivity; applied inside each strong component this is the basis of the
componentwise formula. The extension to arbitrary inputs, as a least set under `≤` on the
same underlying graph, is derived here. -/
public theorem exists_refinement_preserving_reachability [Finite V] : ∃ O : Digraph V, O ≤ D ∧
    O.toSimpleGraphInclusive = D.toSimpleGraphInclusive ∧
    (∀ x y, ReflTransGen D.Adj x y ↔ ReflTransGen O.Adj x y) ∧ O.toSimpleGraphStrict.edgeSet =
      {e ∈ D.strongComponentEdges.edgeSet | D.strongComponentEdges.IsBridge e} ∧
    ∀ P : Digraph V, P ≤ D → P.toSimpleGraphInclusive = D.toSimpleGraphInclusive →
      (∀ x y, ReflTransGen D.Adj x y ↔ ReflTransGen P.Adj x y) →
      O.toSimpleGraphStrict.edgeSet ⊆ P.toSimpleGraphStrict.edgeSet := by
  classical
  let := Fintype.ofFinite V
  let candidates := univ.filter (fun O : Digraph V => O ≤ D ∧
    O.toSimpleGraphInclusive = D.toSimpleGraphInclusive ∧ preserves D O)
  have mem (O : Digraph V) : O ∈ candidates ↔ O ≤ D ∧
      O.toSimpleGraphInclusive = D.toSimpleGraphInclusive ∧ preserves D O := by simp [candidates]
  obtain ⟨O, hO, minimal⟩ := exists_min_image candidates
    (fun O => O.toSimpleGraphStrict.edgeSet.ncard)
    ⟨D, (mem _).mpr ⟨le_rfl, rfl, fun _ _ => Iff.rfl⟩⟩
  obtain ⟨sub, under, conn⟩ := (mem _).mp hO
  have eq : O.toSimpleGraphStrict.edgeSet = bridges D.strongComponentEdges := by
    apply Set.Subset.antisymm _ (needs_both_core D under conn)
    intro e he; induction e using Sym2.ind with | _ a b => ?_
    have ⟨ne, fwd, back⟩ := he
    rw [← same_core D under conn]
    refine ⟨⟨⟨ne, Or.inl fwd⟩, .single fwd, .single back⟩, ?_⟩; by_contra noBridge
    have exclude {u v : V} (uv : u ≠ v) (one : O.Adj u v) (two : O.Adj v u)
        (alt : ReflTransGen (off O s(u, v)) u v) : False := by
      have c := (mem _).mpr ⟨(erase_le O u v).trans sub, (under_erase O two).trans under,
        fun x y => (conn x y).trans ⟨simulate O alt, ReflTransGen.mono (fun _ _ h => h.1) _ _⟩⟩
      exact (Set.ncard_lt_ncard (shrink O uv one two)).not_ge (minimal _ c)
    obtain alt | alt := alternatives O noBridge
    · exact exclude ne fwd back alt
    · exact exclude ne.symm back fwd (by simpa only [Sym2.eq_swap (a := b) (b := a)] using alt)
  exact ⟨O, sub, under, conn, eq, fun _ _ u same => eq ▸ needs_both_core D u same⟩

/-- **Orient every nonbridge and retain exactly the bridges as two-way links.** Every
strongly connected finite mixed simple graph has a strongly connected refinement on the
same underlying graph in which the two-way edges are precisely its bridges. Every strong
refinement must retain all these edges as two-way links, so the set minimum is attained.

Source: A. Aamand et al., *One-Way Trail Orientations*,
[§1, p. 2](https://arxiv.org/pdf/1708.07389v1#page=2), for the generalized Robbins theorem
in the bridgeless case. F. Boesch and R. Tindell, *Robbins's theorem for mixed multigraphs*,
Amer. Math. Monthly 87 (1980), 716–719 (not read; unverified): in a strongly connected mixed
graph any two-way link that is not a bridge can be oriented keeping strong connectivity, so
every nonbridge two-way link can be oriented in turn. Stating the result as a least set
under `≤` on the same underlying graph is derived here. -/
public theorem exists_strong_refinement_twoWay_eq_bridges [Finite V]
    (strong : ∀ x y, ReflTransGen D.Adj x y) :
    ∃ O : Digraph V, O ≤ D ∧ O.toSimpleGraphInclusive = D.toSimpleGraphInclusive ∧
      (∀ x y, ReflTransGen O.Adj x y) ∧ O.toSimpleGraphStrict.edgeSet =
        {e ∈ D.toSimpleGraphInclusive.edgeSet | D.toSimpleGraphInclusive.IsBridge e} ∧
      ∀ P : Digraph V, P ≤ D → P.toSimpleGraphInclusive = D.toSimpleGraphInclusive →
        (∀ x y, ReflTransGen P.Adj x y) →
          O.toSimpleGraphStrict.edgeSet ⊆ P.toSimpleGraphStrict.edgeSet := by
  obtain ⟨O, sub, under, same, eq, _⟩ := exists_refinement_preserving_reachability D
  rw [component_edges_of_strong D strong] at eq
  exact ⟨O, sub, under, fun x y => (same x y).mp (strong x y), eq,
    fun _ _ u hp => eq ▸ unavoidable D hp u⟩

private lemma strong_mono {O : Digraph V} (le : O ≤ D) (h : ∀ x y, ReflTransGen O.Adj x y) :
    (∀ x y, ReflTransGen D.Adj x y) := fun x y => ReflTransGen.mono (fun _ _ h => le h) _ _ (h x y)

private lemma orient_under {G : SimpleGraph V} {O : Digraph V} (o : G.IsOrientation O.Adj) :
    O.toSimpleGraphInclusive = G := by
  ext a b; constructor
  · rintro ⟨_, h⟩; exact h.elim (o.1 _ _) (fun r => (o.1 _ _ r).symm)
  · intro adj; exact ⟨adj.ne, (o.2 _ _ adj).imp And.left And.left⟩

/-- **Boesch–Tindell strong orientation theorem for mixed simple graphs.** In a finite
loopless mixed simple graph the prescribed directions extend to a strong orientation exactly
when every vertex already reaches every other and the underlying simple graph has no bridge.
The extending orientation is a subdigraph of the allowed directions, so one-way edges
cannot be reversed.

Source: A. Aamand, N. Hjuler, J. Holm and E. Rotenberg, *One-Way Trail Orientations*,
[§1, p. 2](https://arxiv.org/pdf/1708.07389v1#page=2), attributing the mixed-multigraph
theorem to F. Boesch and R. Tindell (1980), reference [1]. Here the graph has no loops or
parallel links, and directions are prescribed edge by edge, not by trails. The empty-vertex
case is included here. -/
public theorem exists_strong_orientation_iff [Finite V] (loopless : ∀ v, ¬D.Adj v v) :
    (∃ O : Digraph V, O ≤ D ∧ D.toSimpleGraphInclusive.IsOrientation O.Adj ∧
      (∀ x y, ReflTransGen O.Adj x y)) ↔
    (∀ x y, ReflTransGen D.Adj x y) ∧ D.toSimpleGraphInclusive.IsBridgeless := by
  constructor
  · rintro ⟨O, le, orient, strong⟩; refine ⟨strong_mono D le strong, fun e he br => ?_⟩
    induction e using Sym2.ind with | _ a b => ?_
    have both := unavoidable D strong (orient_under orient) (show s(a, b) ∈ bridges _ from ⟨he, br⟩)
    exact (orient.2 _ _ he).elim (fun h => h.2 both.2.2) (fun h => h.2 both.2.1)
  · rintro ⟨strong, noBridge⟩
    obtain ⟨O, le, under, conn, both, _⟩ := exists_strong_refinement_twoWay_eq_bridges D strong
    refine ⟨O, le, ⟨fun a b h => under ▸ (show O.toSimpleGraphInclusive.Adj a b from
      ⟨fun eq => by subst b; exact loopless a (le h), Or.inl h⟩), ?_⟩, conn⟩
    intro a b adj
    have no (h : O.Adj a b ∧ O.Adj b a) : False := by
      have hit : s(a, b) ∈ O.toSimpleGraphStrict.edgeSet := ⟨adj.ne, h⟩
      rw [both] at hit; exact noBridge _ hit.1 hit.2
    obtain f | r := (show O.toSimpleGraphInclusive.Adj a b from under ▸ adj).2
    · exact Or.inl ⟨f, fun r => no ⟨f, r⟩⟩
    · exact Or.inr ⟨r, fun f => no ⟨f, r⟩⟩

private lemma no_step_cut {R : V → V → Prop} {a b : V} : ¬ReflTransGen R a b ↔
    ∃ S : Set V, a ∈ S ∧ b ∉ S ∧ ∀ x ∈ S, ∀ y ∉ S, ¬R x y := by
  classical
  constructor
  · intro no; exact ⟨{x | ReflTransGen R a x}, .refl, no, fun _ rx _ ny step => ny (rx.tail step)⟩
  · rintro ⟨S, ha, hb, closed⟩ p
    have stay {z} (q : ReflTransGen R a z) : z ∈ S := by
      induction q with
      | refl => exact ha
      | @tail x y _ step ih => by_contra out; exact closed x ih y out step
    exact hb (stay p)

/-- **Extending a prescribed direction on one edge.** In a finite strongly connected
bridgeless mixed simple graph, an allowed arc $a\to b$ belongs to some strong orientation if and
only if $b$ can reach $a$ with the whole link $ab$ deleted.

Source: A. Aamand et al., *One-Way Trail Orientations*,
[§4, Theorem 4 and footnote 4, p. 5](https://arxiv.org/pdf/1708.07389v1#page=5), for forced
edges. The stated directional criterion is proved here for a single link. -/
public theorem exists_strong_orientation_with_arc_iff [Finite V] (loopless : ∀ v, ¬D.Adj v v)
    (strong : ∀ x y, ReflTransGen D.Adj x y) (free : D.toSimpleGraphInclusive.IsBridgeless)
    {a b : V} (hit : D.Adj a b) :
    (∃ O : Digraph V, O ≤ D ∧ D.toSimpleGraphInclusive.IsOrientation O.Adj ∧
      (∀ x y, ReflTransGen O.Adj x y) ∧ O.Adj a b) ↔
        ReflTransGen (D.deleteLink s(a, b)).Adj b a := by
  have ne : a ≠ b := fun eq => by subst b; exact loopless a hit
  have adj : D.toSimpleGraphInclusive.Adj a b := ⟨ne, Or.inl hit⟩
  have same := under_erase D (a := b) (b := a) hit
  constructor
  · rintro ⟨O, le, orient, conn, fwd⟩
    have no : ¬O.Adj b a := fun rev => (orient.2 a b adj).elim (fun h => h.2 rev) (fun h => h.2 fwd)
    have sub : O ≤ D.eraseArc b a := fun i j h => ⟨le h, fun ⟨eq, eq'⟩ => no (eq ▸ eq' ▸ h)⟩
    have alt := (eraseArc_strong_iff_detour D strong b a).mp (strong_mono _ sub conn)
    rwa [Sym2.eq_swap (a := b) (b := a)] at alt
  · intro alt
    have conn := (eraseArc_strong_iff_detour D strong b a).mpr (Sym2.eq_swap ▸ alt)
    have noLoops v (h : (D.eraseArc b a).Adj v v) := loopless v h.1
    obtain ⟨O, sub, orient, connected⟩ := (exists_strong_orientation_iff _ noLoops).mpr
      ⟨conn, by rw [same]; exact free⟩
    rw [same] at orient
    refine ⟨O, sub.trans (erase_le D b a), orient, connected, ?_⟩
    obtain f | r := orient.2 _ _ adj
    · exact f.1
    · exact ((sub r.1).2 ⟨rfl, rfl⟩).elim

/-- **A cut certifies an impossible choice of direction.** In a finite strongly connected
bridgeless mixed simple graph, choosing the allowed direction $a\to b$ is impossible
exactly when some set containing $b$ but not $a$ has no allowed exit except along the link
$ab$. Existing one-way orientations must be respected throughout.

Source: A. Aamand et al., *One-Way Trail Orientations*,
[§4, footnote 4, p. 5](https://arxiv.org/pdf/1708.07389v1#page=5), for the directed-cut
obstruction forcing an undirected edge. -/
public theorem no_strong_orientation_with_arc_iff_cut [Finite V] (loopless : ∀ v, ¬D.Adj v v)
    (strong : ∀ x y, ReflTransGen D.Adj x y) (free : D.toSimpleGraphInclusive.IsBridgeless)
    {a b : V} (hit : D.Adj a b) :
    (¬∃ O : Digraph V, O ≤ D ∧ D.toSimpleGraphInclusive.IsOrientation O.Adj ∧
      (∀ x y, ReflTransGen O.Adj x y) ∧ O.Adj a b) ↔
    ∃ S : Set V, b ∈ S ∧ a ∉ S ∧ ∀ x ∈ S, ∀ y ∉ S, D.Adj x y → x = b ∧ y = a := by
  rw [exists_strong_orientation_with_arc_iff D loopless strong free hit, no_step_cut]
  constructor
  · rintro ⟨S, hb, ha, cut⟩; refine ⟨S, hb, ha, fun x hx y hy step => ?_⟩
    have eq : s(x, y) = s(a, b) := by by_contra ne; exact cut x hx y hy ⟨step, ne⟩
    exact (Sym2.eq_iff.mp eq).resolve_left (fun bad => ha (bad.1 ▸ hx))
  · rintro ⟨S, hb, ha, cut⟩; refine ⟨S, hb, ha, fun x hx y hy step => ?_⟩
    obtain ⟨rfl, rfl⟩ := cut x hx y hy step.1
    exact step.2 Sym2.eq_swap

end Digraph
