/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.List.Sublists
public import Mathlib.Data.Finset.Max
public import Mathlib.Logic.Equiv.Fintype

/-!
# Clique-separator atoms of a finite graph

At a split the children overlap along a clique and there is no edge between their
exclusive sides. A separator-free vertex set cannot cross both sides: intersecting
the two children with that set would give a split of its own induced graph. This
observation makes the maximal terminal bags canonical, even for arbitrary splits.
The shapes of the decomposition trees themselves need not be unique.

For pair-minimal splits each exclusive side has a full component: restoring a single
separator vertex reconnects the pair. Such a connected witness persists on a side
under further splits, since a walk outside that side can be shortened across its
clique boundary. This keeps an entire overlap from becoming an atom of a side and
removes the need for pruning in a complete minimal-separator decomposition.
-/
namespace SimpleGraph.CliqueSeparatorAtoms
open Finset Function
variable {V : Type*} [DecidableEq V] (G : SimpleGraph V)

/-- **A binary split over a clique.** The two children are proper subsets whose
union is the parent. Their intersection is complete and no edge joins the two
exclusive sides. The empty overlap is allowed, to separate disconnected components.

Source: Berry and Simonet, [*Computing the atom graph of a graph and the union join graph of a hypergraph*, §2, pp. 3–4](https://arxiv.org/pdf/1607.02911v1#page=4); Brandstädt and Giakoumakis, [§1, p. 1](https://arxiv.org/pdf/1105.2874v1#page=1). -/
@[expose] public def Split (S A B : Finset V) := A ⊂ S ∧ B ⊂ S ∧ A ∪ B = S ∧ G.IsClique
    (↑(A ∩ B) : Set V) ∧ ∀ x ∈ A, x ∉ B → ∀ y ∈ B, y ∉ A → ¬G.Adj x y

/-- **Terminal induced carrier.** There is no clique split into two strictly
smaller pieces. For nonempty carriers this includes connectedness: if disconnected,
the carrier admits a split over the empty clique.

Source: Berry–Simonet, [Characterization 2.3, p. 4](https://arxiv.org/pdf/1607.02911v1#page=4), connected induced subgraphs without clique separator. -/
@[expose] public def Terminal (S : Finset V) := ∀ A ∈ S.powerset, ∀ B ∈ S.powerset, ¬Split G S A B

/-- **Canonical atom inside a carrier.** A nonempty terminal induced vertex set
is an atom precisely when no strictly larger terminal set in the carrier contains it.
These are sets of original vertices, not isomorphism types or abstract tree nodes.

Source: Berry–Simonet, [Characterization 2.3, p. 4](https://arxiv.org/pdf/1607.02911v1#page=4), citing Leimer. -/
@[expose] public def Atom (S X : Finset V) :=
    X.Nonempty ∧ X ⊆ S ∧ Terminal G X ∧ ∀ Y ∈ S.powerset, Terminal G Y → X ⊆ Y → Y = X
private lemma no_split {S : Finset V} (t : Terminal G S) {A B : Finset V} (sp : Split G S A B) :
    False := t A (mem_powerset.mpr sp.1.subset) B (mem_powerset.mpr sp.2.1.subset) sp
private lemma exclusives {S A B : Finset V} (s : Split G S A B) : (A \ B).Nonempty ∧
    (B \ A).Nonempty := by
  have goal {T U : Finset V} (proper : U ⊂ S) (cover : T ∪ U = S) : (T \ U).Nonempty := by
    obtain ⟨x, xs, xu⟩ := not_subset.mp proper.not_ge
    rw [← cover] at xs; exact ⟨x, mem_sdiff.mpr ⟨(mem_union.mp xs).resolve_right xu, xu⟩⟩
  exact ⟨goal s.2.1 s.2.2.1, goal s.1 ((union_comm B A).trans s.2.2.1)⟩
private lemma covered {S A B X : Finset V} (s : Split G S A B) (xs : X ⊆ S) : (X ∩ A) ∪
    (X ∩ B) = X := by
  rw [← inter_union_distrib_left, s.2.2.1, inter_eq_left.mpr xs]

/-- **A terminal set cannot straddle a clique separator.** Any terminal induced
subgraph of the parent lies wholly in at least one child. The set need not already
be maximal; this applies inside the recursion as well as to the final atoms.

Source: Berry–Simonet, [§2, Characterization 2.3, p. 4](https://arxiv.org/pdf/1607.02911v1#page=4); restriction of a clique split to the test set. -/
public theorem one_side {S A B X : Finset V} (s : Split G S A B) (xs : X ⊆ S) (t :
    Terminal G X) : X ⊆ A ∨ X ⊆ B := by
  by_contra! no
  have strict {U : Finset V} (n : ¬X ⊆ U) : X ∩ U ⊂ X :=
    ssubset_of_subset_of_ne inter_subset_left (fun eq => n (eq ▸ inter_subset_right))
  apply no_split G t (A := X ∩ A) (B := X ∩ B)
  refine ⟨strict no.1, strict no.2, covered G s xs, ?_, ?_⟩
  · apply s.2.2.2.1.subset
    intro v vm
    obtain ⟨a, b⟩ := mem_inter.mp vm; exact mem_inter.mpr ⟨(mem_inter.mp a).2, (mem_inter.mp b).2⟩
  · intro x xa xb y yb ya; obtain ⟨xm, ax⟩ := mem_inter.mp xa; obtain ⟨ym, by'⟩ := mem_inter.mp yb
    exact s.2.2.2.2 x ax (fun h => xb (mem_inter.mpr ⟨xm, h⟩)) y by' (fun h => ya (mem_inter.mpr
      ⟨ym, h⟩))
private lemma clique_terminal {X : Finset V} (cl : G.IsClique (X : Set V)) : Terminal G X := by
  intro A _ B _ s
  obtain ⟨⟨a, am⟩, b, bm⟩ := exclusives G s
  obtain ⟨aa, ab⟩ := mem_sdiff.mp am; obtain ⟨bb, ba⟩ := mem_sdiff.mp bm
  exact s.2.2.2.2 a aa ab b bb ba (cl (s.1.subset aa) (s.2.1.subset bb) (fun eq => ab (eq ▸ bb)))
private lemma extend {S X : Finset V} (xs : X ⊆ S) (xn : X.Nonempty) (t : Terminal G X) :
    ∃ T, Atom G S T ∧ X ⊆ T := by
  classical
  let P := S.powerset.filter fun Y => Terminal G Y ∧ X ⊆ Y
  obtain ⟨T, tm, large⟩ := P.exists_max_image card ⟨X, mem_filter.mpr ⟨mem_powerset.mpr xs, t,
    Subset.rfl⟩⟩
  obtain ⟨ts, tt, xt⟩ := mem_filter.mp tm
  refine ⟨T, ⟨xn.mono xt, mem_powerset.mp ts, tt, ?_⟩, xt⟩; intro Y ys tty ty
  exact (eq_of_subset_of_card_le ty (large Y (mem_filter.mpr ⟨ys, tty, xt.trans ty⟩))).symm

/-- **Every nonempty clique lies in an atom.** This includes each vertex and
each edge, and gives a clique-number lower certificate on actual vertex labels.

Source: Berry–Simonet, [§2, Characterization 2.3 and Property 2.7, p. 4](https://arxiv.org/pdf/1607.02911v1#page=4); maximal extension inside the finite graph. -/
public theorem clique_in_atom {S X : Finset V} (xs : X ⊆ S) (xn : X.Nonempty) (cl : G.IsClique
    (X : Set V)) : ∃ T, Atom G S T ∧ X ⊆ T := extend G xs xn (clique_terminal G cl)

/-- **Recursive clique-separator derivation.** A terminal carrier is a leaf.
A branch records a legal split into two smaller overlapping induced carriers. The
index `L` collects distinct leaf bags, so duplicate copies are not distinguished.

Source: Brandstädt–Giakoumakis, [§1, p. 1](https://arxiv.org/pdf/1105.2874v1#page=1), clique separator decomposition tree; Berry–Simonet, [§2, p. 4](https://arxiv.org/pdf/1607.02911v1#page=4). -/
public inductive Decomposes (G : SimpleGraph V) : Finset V → Finset (Finset V) → Prop where
  /-- Stop exactly when the carrier has no split. -/
  | leaf {S} (terminal : Terminal G S) : Decomposes G S {S}
  /-- Recursively decompose both sides of the clique split. -/
  | branch {S A B L R} (split : Split G S A B) (left : Decomposes G A L)
    (right : Decomposes G B R) : Decomposes G S (L ∪ R)

/-- **Every finite carrier admits a complete decomposition.** Each nonterminal
step strictly decreases the side cardinalities. No preferred separator or chordality
assumption is needed for termination.

Source: Brandstädt–Giakoumakis, [§1, p. 1](https://arxiv.org/pdf/1105.2874v1#page=1); finite descent on the decomposition tree. -/
public theorem exists_decomposition (S : Finset V) : ∃ L, Decomposes G S L := by
  classical
  induction S using Finset.strongInduction with
  | _ S ih =>
    by_cases t : Terminal G S; · exact ⟨{S}, .leaf t⟩
    unfold Terminal at t; push Not at t; obtain ⟨A, _, B, _, s⟩ := t
    obtain ⟨L, l⟩ := ih A s.1; obtain ⟨R, r⟩ := ih B s.2.1; exact ⟨L ∪ R, .branch s l r⟩
private lemma leaves_inside {S L : Finset _} (tree : Decomposes G S L) {X} (xm : X ∈ L) :
    X ⊆ S ∧ Terminal G X := by
  induction tree with
  | leaf t => obtain rfl := mem_singleton.mp xm; exact ⟨Subset.rfl, t⟩
  | branch s _ _ l r =>
    rcases mem_union.mp xm with m | m
    · exact ⟨(l m).1.trans s.1.subset, (l m).2⟩
    · exact ⟨(r m).1.trans s.2.1.subset, (r m).2⟩
private lemma in_leaf {S : Finset V} {L : Finset (Finset V)} (tree : Decomposes G S L) {X} (xs :
    X ⊆ S) (t : Terminal G X) : ∃ Y ∈ L, X ⊆ Y := by
  induction tree with
  | leaf _ => exact ⟨_, mem_singleton_self _, xs⟩
  | branch s _ _ l r =>
    rcases one_side G s xs t with sub | sub
    · obtain ⟨Y, m, inc⟩ := l sub; exact ⟨Y, mem_union_left _ m, inc⟩
    · obtain ⟨Y, m, inc⟩ := r sub; exact ⟨Y, mem_union_right _ m, inc⟩

/-- **Canonical atom theorem for arbitrary split choices.** The inclusion-maximal
nonempty leaf bags of *any* complete clique-split derivation are precisely the atoms.
Pruning contained leaves is essential for arbitrary, nonminimal separators. This
does not claim uniqueness of the tree, its intermediate carriers, or its raw leaves.

Source: Berry–Simonet, [§2, Characterization 2.3, p. 4](https://arxiv.org/pdf/1607.02911v1#page=4), citing Leimer; the pruned arbitrary-split form is derived here. -/
public theorem atom_iff_maximal_leaf {S L X} (tree : Decomposes G S L) :
    Atom G S X ↔ X.Nonempty ∧ X ∈ L ∧ ∀ Y ∈ L, X ⊆ Y → Y = X := by
  constructor
  · rintro ⟨xn, xs, t, maxi⟩; obtain ⟨Y, ym, xy⟩ := in_leaf G tree xs t
    have eq := maxi Y (mem_powerset.mpr (leaves_inside G tree ym).1) (leaves_inside G tree ym).2 xy
    exact ⟨xn, eq ▸ ym, fun Z zm sub => maxi Z (mem_powerset.mpr (leaves_inside G tree zm).1)
      (leaves_inside G tree zm).2 sub⟩
  · rintro ⟨xn, m, maxi⟩; have leaf := leaves_inside G tree m
    refine ⟨xn, leaf.1, leaf.2, ?_⟩; intro Z zs zt xz
    obtain ⟨Y, ym, zy⟩ := in_leaf G tree (mem_powerset.mp zs) zt
    exact Subset.antisymm (maxi Y ym (xz.trans zy) ▸ zy) xz
private lemma leaf_overlap {S L} (tree : Decomposes G S L) {X Y : Finset V} (xm : X ∈ L) (ym :
    Y ∈ L) (ne : X ≠ Y) : G.IsClique (↑(X ∩ Y) : Set V) := by
  induction tree with
  | leaf t => exact (ne ((mem_singleton.mp xm).trans (mem_singleton.mp ym).symm)).elim
  | branch s lt rt li ri =>
    rcases mem_union.mp xm with x | x <;> rcases mem_union.mp ym with y | y
    · exact li x y
    · exact s.2.2.2.1.subset (fun v vm => mem_inter.mpr ⟨(leaves_inside G lt x).1
        (mem_inter.mp vm).1, (leaves_inside G rt y).1 (mem_inter.mp vm).2⟩)
    · exact s.2.2.2.1.subset (fun v vm => mem_inter.mpr ⟨(leaves_inside G lt y).1
        (mem_inter.mp vm).2, (leaves_inside G rt x).1 (mem_inter.mp vm).1⟩)
    · exact ri x y

/-- **Distinct atoms intersect in a clique.** Their overlap can be empty. The
statement concerns intersections of original vertex sets, not a complete quotient.

Source: Berry–Simonet, [§2, Property 2.5, p. 4](https://arxiv.org/pdf/1607.02911v1#page=4), citing Leimer. -/
public theorem atom_overlap {S X Y} (x : Atom G S X) (y : Atom G S Y) (ne : X ≠ Y) : G.IsClique
    (↑(X ∩ Y) : Set V) := by
  obtain ⟨L, t⟩ := exists_decomposition G S
  exact leaf_overlap G t ((atom_iff_maximal_leaf G t).mp x).2.1
    ((atom_iff_maximal_leaf G t).mp y).2.1 ne


private lemma edge_side {S A B : Finset V} (s : Split G S A B) {x y : V} (xs : x ∈ S) (ys :
    y ∈ S) (adj : G.Adj x y) : (x ∈ A ∧ y ∈ A) ∨ (x ∈ B ∧ y ∈ B) := by
  have xc := mem_union.mp (s.2.2.1 ▸ xs); have yc := mem_union.mp (s.2.2.1 ▸ ys)
  by_cases xa : x ∈ A <;> by_cases ya : y ∈ A
  · exact Or.inl ⟨xa, ya⟩
  · have yb := yc.resolve_left ya; by_cases xb : x ∈ B
    · exact Or.inr ⟨xb, yb⟩
    · exact (s.2.2.2.2 x xa xb y yb ya adj).elim
  · have xb := xc.resolve_left xa; by_cases yb : y ∈ B
    · exact Or.inr ⟨xb, yb⟩
    · exact (s.2.2.2.2 y ya yb x xb xa adj.symm).elim
  · exact Or.inr ⟨xc.resolve_left xa, yc.resolve_left ya⟩
omit [DecidableEq V] in
private lemma stay {S D : Finset V} (cl : ∀ u ∈ D, ∀ v ∈ S, G.Adj u v → v ∈ D) {x y : ↥(S :
    Set V)} (reach : (G.induce (S : Set V)).Reachable x y) (xd : x.val ∈ D) : y.val ∈ D := by
  classical
  obtain ⟨p⟩ := reach; induction p with
  | nil => exact xd
  | @cons u v z ed _ ih => exact ih (cl u xd v v.prop ed)
private lemma side_closed {S A B : Finset V} (s : Split G S A B) : ∀ x ∈ A \ B, ∀ y ∈ S \
    (A ∩ B), G.Adj x y → y ∈ A \ B := by
  intro x xm y ym ed; obtain ⟨xa, xb⟩ := mem_sdiff.mp xm; obtain ⟨ys, out⟩ := mem_sdiff.mp ym
  have ya := ((edge_side G s (s.1.subset xa) ys ed).resolve_right (fun h => xb h.1)).2
  exact mem_sdiff.mpr ⟨ya, fun yb => out (mem_inter.mpr ⟨ya, yb⟩)⟩
private lemma intersection_sep {S A B : Finset V} (s : Split G S A B) : ¬(G.induce (↑(S \
    (A ∩ B)) : Set V)).Preconnected := by
  obtain ⟨⟨x, xm⟩, y, ym⟩ := exclusives G s
  obtain ⟨xa, xb⟩ := mem_sdiff.mp xm; obtain ⟨yb, ya⟩ := mem_sdiff.mp ym; intro all
  let U := S \ (A ∩ B)
  have xs : x ∈ U := mem_sdiff.mpr ⟨s.1.subset xa, fun m => xb (mem_inter.mp m).2⟩
  have ys : y ∈ U := mem_sdiff.mpr ⟨s.2.1.subset yb, fun m => ya (mem_inter.mp m).1⟩
  exact ya (mem_sdiff.mp (stay G (side_closed G s) (all ⟨x, xs⟩ ⟨y, ys⟩) xm)).1
private lemma disconnected_parts (U : Finset V) (no : ¬(G.induce (U : Set V)).Preconnected) :
    ∃ C D : Finset V, C.Nonempty ∧ D.Nonempty ∧ Disjoint C D ∧ C ∪ D = U ∧
      ∀ x ∈ C, ∀ y ∈ D, ¬G.Adj x y := by
  classical
  change ¬∀ x y : ↥(U : Set V), (G.induce (U : Set V)).Reachable x y at no
  push Not at no; obtain ⟨x, y, apart⟩ := no
  let F (v : V) := ∃ m : v ∈ U, (G.induce (U : Set V)).Reachable x ⟨v, m⟩
  let C := U.filter F; let D := U \ C
  have xc : x.val ∈ C := mem_filter.mpr ⟨x.prop, x.prop, .refl _⟩
  have yd : y.val ∈ D := by
    refine mem_sdiff.mpr ⟨y.prop, ?_⟩; intro m
    obtain ⟨_, p⟩ := (mem_filter.mp m).2; exact apart p
  refine ⟨C, D, ⟨_, xc⟩, ⟨_, yd⟩, disjoint_sdiff, union_sdiff_of_subset (filter_subset ..), ?_⟩
  intro a am b bm ed
  obtain ⟨au, am⟩ := mem_filter.mp am; obtain ⟨_, reach⟩ := am; obtain ⟨bu, out⟩ := mem_sdiff.mp bm
  have ab : (G.induce (U : Set V)).Adj ⟨a, au⟩ ⟨b, bu⟩ := ed
  exact out (mem_filter.mpr ⟨bu, bu, reach.trans ab.reachable⟩)
private lemma split_of_parts {S K C D : Finset V} (ks : K ⊆ S) (cl : G.IsClique (K : Set V))
    (cn : C.Nonempty) (dn : D.Nonempty) (dj : Disjoint C D) (cover : C ∪ D =
      S \ K) (cross : ∀ x ∈ C, ∀ y ∈ D, ¬G.Adj x y) : Split G S (K ∪ C) (K ∪ D) ∧
        (K ∪ C) ∩ (K ∪ D) = K := by
  have cs : C ⊆ S \ K := fun x xm => cover ▸ mem_union_left D xm
  have ds : D ⊆ S \ K := fun x xm => cover ▸ mem_union_right C xm
  have ka := union_subset ks (cs.trans sdiff_subset)
  have kb := union_subset ks (ds.trans sdiff_subset)
  have notA : K ∪ C ≠ S := by
    intro eq
    obtain ⟨d, dm⟩ := dn
    obtain ⟨sm, no⟩ := mem_sdiff.mp (ds dm)
    exact Finset.disjoint_left.mp dj ((mem_union.mp (eq ▸ sm)).resolve_left no) dm
  have notB : K ∪ D ≠ S := by
    intro eq
    obtain ⟨c, cm⟩ := cn
    obtain ⟨sm, no⟩ := mem_sdiff.mp (cs cm)
    exact Finset.disjoint_left.mp dj cm ((mem_union.mp (eq ▸ sm)).resolve_left no)
  have inter : (K ∪ C) ∩ (K ∪ D) = K := by
    rw [← union_inter_distrib_left, disjoint_iff_inter_eq_empty.mp dj, union_empty]
  refine ⟨⟨ssubset_of_subset_of_ne ka notA, ssubset_of_subset_of_ne kb notB, ?_,
    by rw [inter]; exact cl, ?_⟩, inter⟩
  · ext x; by_cases k : x ∈ K
    · simp [k, ks k]
    · have eq := Finset.ext_iff.mp cover x; simpa [k] using eq
  · intro x xm out y ym yo
    exact cross x ((mem_union.mp xm).resolve_left (fun h => out (mem_union_left _ h))) y
      ((mem_union.mp ym).resolve_left (fun h => yo (mem_union_left _ h)))

/-- **Clique split versus disconnection after deletion.** A clique is the overlap
of a legal split if and only if it lies in the carrier and deleting it leaves at
least two mutually unreachable vertices in the actual induced graph.

Source: Brandstädt–Giakoumakis, [§1, p. 1](https://arxiv.org/pdf/1105.2874v1#page=1), clique separator; the empty overlap handles separate components. -/
public theorem separator_iff {S K : Finset V} :
    (∃ A B, Split G S A B ∧ A ∩ B = K) ↔ K ⊆ S ∧ G.IsClique (K : Set V) ∧
      ¬(G.induce (↑(S \ K) : Set V)).Preconnected := by
  constructor
  · rintro ⟨A, B, s, rfl⟩
    exact ⟨inter_subset_left.trans s.1.subset, s.2.2.2.1, intersection_sep G s⟩
  · rintro ⟨ks, cl, no⟩
    obtain ⟨C, D, cn, dn, dj, cover, cross⟩ := disconnected_parts G _ no
    exact ⟨_, _, split_of_parts G ks cl cn dn dj cover cross⟩

/-- **Connectedness and absence of clique cutsets characterize a terminal bag.**
For a nonempty bag the induced graph must be connected, and deleting any nonempty
clique leaves a preconnected graph. Empty deletion is handled by connectedness;
removing the entire bag or all but a single vertex does not spuriously split it.

Source: Berry–Simonet, [Characterization 2.3, p. 4](https://arxiv.org/pdf/1607.02911v1#page=4). -/
public theorem terminal_iff {S : Finset V} (sn : S.Nonempty) : Terminal G S ↔ (G.induce (S :
    Set V)).Connected ∧ ∀ K ⊆ S, K.Nonempty → G.IsClique (K : Set V) →
      (G.induce (↑(S \ K) : Set V)).Preconnected := by
  let _ : Nonempty ↥(S : Set V) := sn.to_subtype
  constructor
  · intro t
    have keep {K : Finset V} (ks : K ⊆ S) (cl : G.IsClique (K : Set V)) : (G.induce
      (↑(S \ K) : Set V)).Preconnected := by
      by_contra no; obtain ⟨A, B, s, _⟩ := (separator_iff G).mpr ⟨ks, cl, no⟩; exact no_split G t s
    have eq : S \ (∅ : Finset V) = S := by ext; simp
    have pc := keep (empty_subset S) (by simp); rw [eq] at pc
    exact ⟨⟨pc⟩, fun _ ks _ => keep ks⟩
  · rintro ⟨conn, all⟩ A _ B _ s; have no := intersection_sep G s
    by_cases ne : (A ∩ B).Nonempty
    · exact no (all _ (inter_subset_left.trans s.1.subset) ne s.2.2.2.1)
    · have eq := not_nonempty_iff_eq_empty.mp ne; have rem : S \ (A ∩ B) = S := by ext; simp [eq]
      rw [rem] at no; exact no conn.preconnected


/-- **Colorings glue across a clique, up to one palette permutation.** Both
induced sides may be colored independently. After a permutation of the colors on
the right, the global coloring agrees pointwise with the given colorings on both
sides. The result concerns the actual overlapping labels, not disjoint copies.

Source: Brandstädt–Giakoumakis, [§1, p. 1](https://arxiv.org/pdf/1105.2874v1#page=1), reduction of coloring to atoms; the labeled gluing statement is derived here. -/
public theorem glue {S A B : Finset V} (s : Split G S A B) {k : ℕ} (f : (G.induce (A :
    Set V)).Coloring (Fin k)) (g : (G.induce (B : Set V)).Coloring (Fin k)) :
    ∃ σ : Equiv.Perm (Fin k), ∃ h : (G.induce (S : Set V)).Coloring (Fin k),
      (∀ x : ↥(A : Set V), h ⟨x.val, s.1.subset x.prop⟩ = f x) ∧
        ∀ y : ↥(B : Set V), h ⟨y.val, s.2.1.subset y.prop⟩ = σ (g y) := by
  classical
  let K := A ∩ B
  let a (v : K) : ↥(A : Set V) := ⟨v.val, (mem_inter.mp v.prop).1⟩
  let b (v : K) : ↥(B : Set V) := ⟨v.val, (mem_inter.mp v.prop).2⟩
  have fi : Injective (fun v : K => f (a v)) := by
    intro x y eq
    by_contra ne
    exact f.valid (show (G.induce (A : Set V)).Adj (a x) (a y) from
      s.2.2.2.1 x.prop y.prop (fun id => ne (Subtype.ext id))) eq
  have gi : Injective (fun v : K => g (b v)) := by
    intro x y eq
    by_contra ne
    exact g.valid (show (G.induce (B : Set V)).Adj (b x) (b y) from
      s.2.2.2.1 x.prop y.prop (fun id => ne (Subtype.ext id))) eq
  obtain ⟨σ, align⟩ := Equiv.Perm.exists_extending_pair _ _ gi fi
  have other (v : ↥(S : Set V)) (no : v.val ∉ A) : v.val ∈ B :=
    (mem_union.mp (s.2.2.1 ▸ v.prop)).resolve_left no
  let c (v : ↥(S : Set V)) := if h : v.val ∈ A then f ⟨v.val, h⟩ else σ (g ⟨v.val, other v h⟩)
  have left_eq (v : ↥(S : Set V)) (h : v.val ∈ A) : c v = f ⟨v.val, h⟩ := by simp [c, h]
  have right_eq (v : ↥(S : Set V)) (h : v.val ∈ B) : c v = σ (g ⟨v.val, h⟩) := by
    by_cases va : v.val ∈ A
    · rw [left_eq v va]; exact (align ⟨v.val, mem_inter.mpr ⟨va, h⟩⟩).symm
    · simp [c, va]
  have corr {x y : ↥(S : Set V)} (edge : (G.induce (S : Set V)).Adj x y) : c x ≠ c y := by
    rcases edge_side G s x.prop y.prop edge with ⟨xa, ya⟩ | ⟨xb, yb⟩
    · rw [left_eq x xa, left_eq y ya]
      exact f.valid (show (G.induce (A : Set V)).Adj ⟨x.val, xa⟩ ⟨y.val, ya⟩ from edge)
    · rw [right_eq x xb, right_eq y yb]
      exact σ.injective.ne (g.valid (show (G.induce (B : Set V)).Adj ⟨x.val, xb⟩ ⟨y.val, yb⟩ from
        edge))
  exact ⟨σ, Coloring.mk c corr, fun x => left_eq _ x.prop, fun y => right_eq _ y.prop⟩
omit [DecidableEq V] in
private lemma color_sub {S X : Finset V} (xs : X ⊆ S) {k : ℕ} (h : (G.induce (S :
    Set V)).Colorable k) : (G.induce (X : Set V)).Colorable k := by
  classical
  obtain ⟨f⟩ := h
  exact ⟨Coloring.mk (fun x => f ⟨x.val, xs x.prop⟩) (fun {x y} edge => f.valid (show (G.induce
    (S : Set V)).Adj ⟨x.val, xs x.prop⟩ ⟨y.val, xs y.prop⟩ from edge))⟩
private lemma color_split {S A B : Finset V} (s : Split G S A B) (k : ℕ) : (G.induce (S :
    Set V)).Colorable k ↔ (G.induce (A : Set V)).Colorable k ∧
      (G.induce (B : Set V)).Colorable k := by
  refine ⟨fun h => ⟨color_sub G s.1.subset h, color_sub G s.2.1.subset h⟩, ?_⟩
  rintro ⟨⟨f⟩, ⟨g⟩⟩; obtain ⟨_, h, _⟩ := glue G s f g; exact ⟨h⟩

/-- **Chromatic number of a binary clique sum.** The overlap is itself a
clique, so the two proper colorings require no new colors at the join.

Source: Brandstädt–Giakoumakis, [§1, p. 1](https://arxiv.org/pdf/1105.2874v1#page=1), coloring via clique separators. -/
public theorem chi_split {S A B : Finset V} (s : Split G S A B) : (G.induce (S :
    Set V)).chromaticNumber = max (G.induce (A : Set V)).chromaticNumber (G.induce
      (B : Set V)).chromaticNumber := by
  let χ (X : Finset V) := (G.induce (X : Set V)).chromaticNumber
  have mono {X : Finset V} (xs : X ⊆ S) : χ X ≤ χ S :=
    chromaticNumber_le_of_forall_imp (fun _ h => color_sub G xs h)
  refine le_antisymm ?_ (max_le (mono s.1.subset) (mono s.2.1.subset))
  rcases le_total (χ A) (χ B) with ab | ba
  · rw [max_eq_right ab]
    apply chromaticNumber_le_of_forall_imp
    intro k hb
    exact (color_split G s k).mpr ⟨chromaticNumber_le_iff_colorable.mp
      (ab.trans hb.chromaticNumber_le), hb⟩
  · rw [max_eq_left ba]
    apply chromaticNumber_le_of_forall_imp
    intro k ha
    exact (color_split G s k).mpr ⟨ha, chromaticNumber_le_iff_colorable.mp
      (ba.trans ha.chromaticNumber_le)⟩
omit [DecidableEq V] in
private lemma omega_le {S K : Finset V} (ks : K ⊆ S) (cl : G.IsClique (K : Set V)) : K.card ≤
    (G.induce (S : Set V)).cliqueNum := by
  classical
  let f (v : K) : ↥(S : Set V) := ⟨v.val, ks v.prop⟩
  have fi : Injective f := fun _ _ eq => Subtype.ext (congrArg (fun v : ↥(S : Set V) => v.val) eq)
  have good : (G.induce (S : Set V)).IsClique (↑((univ : Finset K).image f) : Set ↥(S : Set V)) :=
    by
    intro x xm y ym ne
    obtain ⟨a, _, rfl⟩ := mem_image.mp xm
    obtain ⟨b, _, rfl⟩ := mem_image.mp ym
    exact cl a.prop b.prop (fun eq => ne (congrArg f (Subtype.ext eq)))
  simpa [card_image_of_injective _ fi] using good.card_le_cliqueNum
omit [DecidableEq V] in
private lemma maximum_on (S : Finset V) : ∃ K ⊆ S, G.IsClique (K : Set V) ∧ K.card = (G.induce
    (S : Set V)).cliqueNum := by
  classical
  obtain ⟨Q, q⟩ := (G.induce (S : Set V)).exists_isNClique_cliqueNum; let K := Q.image Subtype.val
  refine ⟨K, ?_, ?_, ?_⟩
  · intro x xm; obtain ⟨v, _, rfl⟩ := mem_image.mp xm; exact v.prop
  · intro x xm y ym ne
    obtain ⟨a, am, rfl⟩ := mem_image.mp xm
    obtain ⟨b, bm, rfl⟩ := mem_image.mp ym
    exact q.isClique am bm (fun eq => ne (congrArg Subtype.val eq))
  · simpa [K, card_image_of_injective _ Subtype.val_injective] using q.card_eq
omit [DecidableEq V] in
private lemma omega_mono {S A : Finset V} (inc : A ⊆ S) : (G.induce (A : Set V)).cliqueNum ≤
    (G.induce (S : Set V)).cliqueNum := by
  classical
  obtain ⟨K, ka, cl, eq⟩ := maximum_on G A; exact eq ▸ omega_le G (ka.trans inc) cl

/-- **Largest clique in a binary clique split.** Every clique lives on a single
side and conversely each side retains all adjacencies among its own vertices.

Source: Berry–Simonet, [§2, p. 4](https://arxiv.org/pdf/1607.02911v1#page=4); Brandstädt–Giakoumakis, [§1, p. 1](https://arxiv.org/pdf/1105.2874v1#page=1), optimization over atoms. -/
public theorem omega_split {S A B : Finset V} (s : Split G S A B) : (G.induce (S :
    Set V)).cliqueNum = max (G.induce (A : Set V)).cliqueNum (G.induce (B : Set V)).cliqueNum := by
  obtain ⟨K, ks, cl, eq⟩ := maximum_on G S
  refine le_antisymm ?_ (max_le (omega_mono G s.1.subset) (omega_mono G s.2.1.subset))
  rcases one_side G s ks (clique_terminal G cl) with ka | kb
  · exact eq ▸ (omega_le G ka cl).trans (le_max_left ..)
  · exact eq ▸ (omega_le G kb cl).trans (le_max_right ..)


/-- **Finite test of a proposed split.** Both children and the clique overlap
are checked from the actual induced adjacencies; nonexistent cross edges are not
assumed as part of an unchecked input certificate.

Source: Berry–Simonet, [§2, pp. 3–4](https://arxiv.org/pdf/1607.02911v1#page=3); finite split check derived here. -/
public instance splitDec [DecidableRel G.Adj] (S A B : Finset V) : Decidable (Split G S A B) := by
  unfold Split; infer_instance

/-- **Finite terminal-bag test.** Exhaust all pairs of subsets for a valid split.
This is a reference check, not a polynomial separator-finding implementation.

Source: Berry–Simonet, [Characterization 2.3, p. 4](https://arxiv.org/pdf/1607.02911v1#page=4). -/
public instance terminalDec [DecidableRel G.Adj] (S : Finset V) : Decidable (Terminal G S) := by
  unfold Terminal; infer_instance

/-- **Direct enumeration of the canonical atom family.** Only nonempty terminal
sets maximal in the original carrier are returned; the empty graph has no atoms.

Source: Berry–Simonet, [Characterization 2.3, p. 4](https://arxiv.org/pdf/1607.02911v1#page=4). -/
@[expose] public def atoms [DecidableRel G.Adj] (S : Finset V) : Finset (Finset V) := by
  letI (X : Finset V) : Decidable (Atom G S X) := by unfold Atom; infer_instance
  exact S.powerset.filter fun X => decide (Atom G S X)

/-- **Membership in the direct enumeration.** The procedure returns precisely
the semantic atoms, independently of any recursion order.

Source: Berry–Simonet, [Characterization 2.3, p. 4](https://arxiv.org/pdf/1607.02911v1#page=4). -/
public theorem mem_atoms [DecidableRel G.Adj] {S X : Finset V} : X ∈ atoms G S ↔ Atom G S X := by
  simp only [atoms, mem_filter, mem_powerset, decide_eq_true_eq]
  exact and_iff_right_of_imp (fun a => a.2.1)

/-- **Prune an arbitrary collection of raw leaf bags.** Discard the empty bag
and every bag properly contained in another bag. Equal bags already coalesce as
finite sets of original labels.

Source: Berry–Simonet, [Characterization 2.3, p. 4](https://arxiv.org/pdf/1607.02911v1#page=4); maximality pruning for nonminimal clique cuts derived here. -/
@[expose] public def prune (L : Finset (Finset V)) :=
    L.filter fun X => X.Nonempty ∧ ∀ Y ∈ L, X ⊆ Y → Y = X

/-- **Split-order independence as an equality of labeled families.** Pruning
the raw leaves always recovers the same family as the direct atom enumeration.

Source: Berry–Simonet, [Characterization 2.3, p. 4](https://arxiv.org/pdf/1607.02911v1#page=4); arbitrary-split version derived here. -/
public theorem prune_eq [DecidableRel G.Adj] {S L} (tree : Decomposes G S L) :
    prune L = atoms G S := by
  ext X; rw [mem_atoms, atom_iff_maximal_leaf G tree]; simp [prune, and_left_comm]
private lemma max_bags {β : Type*} [SemilatticeSup β] [OrderBot β] (f : Finset V → β) (zero :
    f ∅ = ⊥) (mono : Monotone f) (join : ∀ {S A B}, Split G S A B → f S =
      f A ⊔ f B) [DecidableRel G.Adj] (S : Finset V) : f S = (atoms G S).sup f := by
  obtain ⟨L, tree⟩ := exists_decomposition G S
  have value {U T} (der : Decomposes G U T) : f U = T.sup f := by
    induction der with
    | leaf _ => simp
    | branch sp _ _ l r => rw [join sp, l, r, sup_union]
  refine le_antisymm ?_ (Finset.sup_le (fun X m => mono ((mem_atoms G).mp m).2.1))
  rw [value tree]; apply Finset.sup_le; intro X xm; by_cases xn : X.Nonempty
  · have leaf := leaves_inside G tree xm
    obtain ⟨T, at', xt⟩ := extend G leaf.1 xn leaf.2
    exact (mono xt).trans (Finset.le_sup (f := f) ((mem_atoms G).mpr at'))
  · rw [not_nonempty_iff_eq_empty.mp xn, zero]; exact bot_le

/-- **Coloring reduces exactly to the canonical atoms.** The chromatic number
of the original induced graph is the largest atom chromatic number, with zero for
the empty family. It is not a sum over pieces or a bound requiring chordality.

Source: Brandstädt–Giakoumakis, [§1, p. 1](https://arxiv.org/pdf/1105.2874v1#page=1), coloring via clique separator decomposition. -/
public theorem chi_atoms [DecidableRel G.Adj] (S : Finset V) : (G.induce (S :
    Set V)).chromaticNumber = (atoms G S).sup (fun X => (G.induce (X : Set V)).chromaticNumber) :=
      by
  apply max_bags G (fun X => (G.induce (X : Set V)).chromaticNumber) _ _ (fun s => chi_split G s)
  · let _ : IsEmpty ↥((∅ : Finset V) : Set V) := ⟨fun v => notMem_empty _ v.prop⟩
    apply chromaticNumber_eq_zero_of_isEmpty
  · intro A B ab; exact chromaticNumber_le_of_forall_imp (fun k h => color_sub G ab h)

/-- **Clique number reduces exactly to the canonical atoms.** Each atom clique
is an original clique and a maximum original clique is supported on an atom when
the carrier is nonempty.

Source: Berry–Simonet, [§2, pp. 3–4](https://arxiv.org/pdf/1607.02911v1#page=4); Brandstädt–Giakoumakis, [§1, p. 1](https://arxiv.org/pdf/1105.2874v1#page=1). -/
public theorem omega_atoms [DecidableRel G.Adj] (S : Finset V) : (G.induce (S :
    Set V)).cliqueNum = (atoms G S).sup (fun X => (G.induce (X : Set V)).cliqueNum) := by
  apply max_bags G (fun X => (G.induce (X : Set V)).cliqueNum) _ (fun _ _ sub => omega_mono G sub)
    (fun s => omega_split G s)
  let _ : IsEmpty ↥((∅ : Finset V) : Set V) := ⟨fun v => notMem_empty _ v.prop⟩
  apply cliqueNum_of_isEmpty

/-- **First valid split among sublists of an ambient label order.** Reordering
the labels may choose a different separator, but it will not change the pruned atom
family. The list need only cover the current carrier.

Source: Brandstädt–Giakoumakis, [§1, p. 1](https://arxiv.org/pdf/1105.2874v1#page=1); this exhaustive reference splitter is derived here. -/
@[expose] public def firstSplit? [DecidableRel G.Adj] (labels : List V) (S : Finset V) :=
  let xs := labels.sublists.map List.toFinset
  (xs.flatMap fun A => xs.map (Prod.mk A)).find? fun p => decide (Split G S p.1 p.2)
private lemma find_good [DecidableRel G.Adj] {l : List V} {S A B} (h : firstSplit? G l S = some
    (A, B)) : Split G S A B := by
  unfold firstSplit? at h; have yes := List.find?_some h; exact of_decide_eq_true yes
private lemma find_none [DecidableRel G.Adj] {l : List V} {S : Finset V} (cover :
    S ⊆ l.toFinset) (h : firstSplit? G l S = none) : Terminal G S := by
  let xs := l.sublists.map List.toFinset
  have has {T : Finset V} (ts : T ⊆ S) : T ∈ xs := by
    let q := l.filter fun v => decide (v ∈ T)
    apply List.mem_map.mpr; refine ⟨q, List.mem_sublists.mpr (List.filter_sublist ..), ?_⟩
    ext v
    simp only [q, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    exact and_iff_right_of_imp (fun m => List.mem_toFinset.mp (cover (ts m)))
  intro A am B bm sp
  have member : (A, B) ∈ xs.flatMap (fun a => xs.map (Prod.mk a)) :=
    List.mem_flatMap.mpr ⟨A, has (mem_powerset.mp am), List.mem_map.mpr ⟨B, has
      (mem_powerset.mp bm), rfl⟩⟩
  exact (List.find?_eq_none.mp h _ member) (decide_eq_true sp)

/-- **Compute raw terminal bags by recursive splitting.** Fuel counts remaining
levels, not the total number of branches. One more than the carrier size suffices.
The recursion may legitimately retain a redundant bag before pruning.

Source: Brandstädt–Giakoumakis, [§1, p. 1](https://arxiv.org/pdf/1105.2874v1#page=1); the bounded exhaustive implementation is derived here. -/
@[expose] public def run [DecidableRel G.Adj] (labels : List V) : ℕ → Finset V → Finset (Finset V)
  | 0, S => {S}
  | k + 1, S =>
    match firstSplit? G labels S with
    | none => {S}
    | some (A, B) => run labels k A ∪ run labels k B

/-- **Correctness of the recursive atom computation.** With enough fuel and
all labels available, the computed raw bags have a valid split derivation; the
pruned result is therefore independent of the label order.

Source: Berry–Simonet, [Characterization 2.3, p. 4](https://arxiv.org/pdf/1607.02911v1#page=4); checked recursion derived here. -/
public theorem run_spec [DecidableRel G.Adj] (labels : List V) (k : ℕ) {S : Finset V} (cover :
    S ⊆ labels.toFinset) (enough : S.card < k) : Decomposes G S (run G labels k S) ∧
      prune (run G labels k S) = atoms G S := by
  have build (t : ℕ) (X : Finset V) (inL : X ⊆ labels.toFinset) (ok : X.card < t) : Decomposes G X
    (run G labels t X) := by
    induction t generalizing X with
    | zero => omega
    | succ t ih =>
      rw [run]; split
      · rename_i no; exact .leaf (find_none G inL no)
      · rename_i A B eq
        have sp := find_good G eq; have la := card_lt_card sp.1; have lb := card_lt_card sp.2.1
        exact .branch sp (ih A (sp.1.subset.trans inL) (by omega)) (ih B (sp.2.1.subset.trans inL)
          (by omega))
  have tree := build k S cover enough; exact ⟨tree, prune_eq G tree⟩


private lemma swap {S A B : Finset V} (s : Split G S A B) : Split G S B A := by
  refine ⟨s.2.1, s.1, (union_comm _ _).trans s.2.2.1, ?_,
    fun x xb xa y ya yb ed => s.2.2.2.2 y ya yb x xb xa ed.symm⟩
  rw [inter_comm]; exact s.2.2.2.1

/-- **Full connected witness on a side of a separator.** Some nonempty connected
set outside the clique has a neighbor at each clique vertex. It need not be supplied
as a maximal component: enlarging it to its component preserves this property.

Source: Berry–Simonet, [§2, p. 3](https://arxiv.org/pdf/1607.02911v1#page=3), full components of a separator. -/
@[expose] public def Full (S K : Finset V) := ∃ C : Finset V, C.Nonempty ∧ C ⊆ S \ K ∧
    (G.induce (C : Set V)).Preconnected ∧ ∀ k ∈ K, ∃ c ∈ C, G.Adj k c
private lemma middle {S A B C : Finset V} (s : Split G S A B) (cs : C ⊆ S) (conn : (G.induce (C :
    Set V)).Preconnected) (inside : (C ∩ A).Nonempty) (outside : ¬C ⊆ A) : ∃ z ∈ C, z ∈ A ∩ B := by
  obtain ⟨x, xm⟩ := inside; obtain ⟨y, ym, ya⟩ := not_subset.mp outside; by_contra! no
  have cl : ∀ u ∈ C ∩ A, ∀ v ∈ C, G.Adj u v → v ∈ C ∩ A := by
    intro u um v vm ed; obtain ⟨uc, ua⟩ := mem_inter.mp um
    have notB : u ∉ B := fun m => no u uc (mem_inter.mpr ⟨ua, m⟩)
    have side := (edge_side G s (cs uc) (cs vm) ed).resolve_right (fun h => notB h.1)
    exact mem_inter.mpr ⟨vm, side.2⟩
  exact ya (mem_inter.mp (stay G cl (conn ⟨x, (mem_inter.mp xm).1⟩ ⟨y, ym⟩) xm)).2
private lemma retract_conn {S A B C : Finset V} (s : Split G S A B) (cs : C ⊆ S) (conn :
    (G.induce (C : Set V)).Preconnected) {z : V} (zc : z ∈ C) (zj : z ∈ A ∩ B) : (G.induce
      (↑(C ∩ A) : Set V)).Preconnected := by
  classical
  -- Retract any excursion outside A onto the fixed point z in its clique boundary.
  let T := C ∩ A
  let f (x : ↥(C : Set V)) : ↥(T : Set V) := if m : x.val ∈ A then ⟨x.val, mem_inter.mpr ⟨x.prop,
    m⟩⟩ else ⟨z, mem_inter.mpr ⟨zc, (mem_inter.mp zj).1⟩⟩
  have outside {x y : ↥(C : Set V)} (xa : x.val ∉ A) (ya : y.val ∈ A)
    (ed : G.Adj x.val y.val) : f x = f y ∨ G.Adj (f x).val (f y).val := by
    have yb := ((edge_side G s (cs x.prop) (cs y.prop) ed).resolve_left (fun h => xa h.1)).2
    by_cases eq : z = y.val
    · left; apply Subtype.ext; simpa [f, xa, ya] using eq
    · right; simpa [f, xa, ya] using s.2.2.2.1 zj (mem_inter.mpr ⟨ya, yb⟩) eq
  have step {x y : ↥(C : Set V)} (ed : G.Adj x.val y.val) : f x =
    f y ∨ G.Adj (f x).val (f y).val := by
    by_cases xa : x.val ∈ A <;> by_cases ya : y.val ∈ A
    · right; simpa [f, xa, ya] using ed
    · exact (outside ya xa ed.symm).imp Eq.symm Adj.symm
    · exact outside xa ya ed
    · left; simp [f, xa, ya]
  have transport {x y : ↥(C : Set V)} (p : (G.induce (C : Set V)).Walk x y) : (G.induce
    (T : Set V)).Reachable (f x) (f y) := by
    induction p with
    | nil => exact .refl _
    | @cons x y w e _ ih =>
      rcases step e with eq | adj
      · exact eq ▸ ih
      · exact (show (G.induce (T : Set V)).Adj (f x) (f y) from adj).reachable.trans ih
  intro a b; let lift (v : ↥(T : Set V)) : ↥(C : Set V) := ⟨v.val, (mem_inter.mp v.prop).1⟩
  have back (v : ↥(T : Set V)) : f (lift v) = v := by
    apply Subtype.ext; simp [f, lift, (mem_inter.mp v.prop).2]
  obtain ⟨p⟩ := conn (lift a) (lift b); simpa only [back] using transport p
private lemma keep_full {S K A B C : Finset V} (s : Split G S A B) (ks : K ⊆ A) (cn :
    C.Nonempty) (cs : C ⊆ S \ K) (conn : (G.induce (C : Set V)).Preconnected) (full : ∀ k ∈ K,
      ∃ c ∈ C, G.Adj k c) (inside : (C ∩ A).Nonempty) : Full G A K := by
  by_cases ca : C ⊆ A
  · exact ⟨C, cn, fun u m => mem_sdiff.mpr ⟨ca m, (mem_sdiff.mp (cs m)).2⟩, conn, full⟩
  obtain ⟨z, zc, zj⟩ := middle G s (cs.trans sdiff_subset) conn inside ca
  refine ⟨C ∩ A, inside, fun u m => mem_sdiff.mpr ⟨(mem_inter.mp m).2, (mem_sdiff.mp (cs
    (mem_inter.mp m).1)).2⟩, retract_conn G s (cs.trans sdiff_subset) conn zc zj, ?_⟩
  intro k km; obtain ⟨u, um, ed⟩ := full k km; by_cases ua : u ∈ A
  · exact ⟨u, mem_inter.mpr ⟨um, ua⟩, ed⟩
  · have kb := ((edge_side G s (s.1.subset (ks km)) (mem_sdiff.mp (cs um)).1 ed).resolve_left
      (fun h => ua h.2)).1
    have ne : k ≠ z := fun eq => (mem_sdiff.mp (cs zc)).2 (eq ▸ km)
    exact ⟨z, mem_inter.mpr ⟨zc, (mem_inter.mp zj).1⟩, s.2.2.2.1 (mem_inter.mpr ⟨ks km, kb⟩) zj ne⟩
private lemma extending_bag {S K L} (tree : Decomposes G S L) (ks : K ⊆ S) (cl : G.IsClique (K :
    Set V)) (w : Full G S K) : ∃ Y ∈ L, K ⊂ Y := by
  induction tree with
  | @leaf U t =>
    obtain ⟨C, ⟨c, cm⟩, cs, _, _⟩ := w; obtain ⟨cu, ck⟩ := mem_sdiff.mp (cs cm)
    exact ⟨U, mem_singleton_self _, ssubset_of_subset_of_ne ks (fun eq => ck (eq ▸ cu))⟩
  | @branch U A B L R s lt rt li ri =>
    obtain ⟨C, cn, cs, conn, full⟩ := w
    have route {P Q : Finset V} (sp : Split G U P Q) (none : ¬(C ∩ P).Nonempty) : K ⊆ Q ∧
      (C ∩ Q).Nonempty := by
      have ex (v : V) (cm : v ∈ C) : v ∉ P := fun m => none ⟨v, mem_inter.mpr ⟨cm, m⟩⟩
      obtain ⟨c, cm⟩ := cn
      have cq := (mem_union.mp (sp.2.2.1 ▸ (mem_sdiff.mp (cs cm)).1)).resolve_left (ex _ cm)
      refine ⟨?_, ⟨c, mem_inter.mpr ⟨cm, cq⟩⟩⟩; intro k km; obtain ⟨u, um, ed⟩ := full k km
      exact ((edge_side G sp (ks km) (mem_sdiff.mp (cs um)).1 ed).resolve_left
        (fun h => ex _ um h.2)).1
    have either : (K ⊆ A ∧ (C ∩ A).Nonempty) ∨ (K ⊆ B ∧ (C ∩ B).Nonempty) := by
      rcases one_side G s ks (clique_terminal G cl) with ka | kb
      · by_cases m : (C ∩ A).Nonempty; · exact Or.inl ⟨ka, m⟩
        exact Or.inr (route s m)
      · by_cases m : (C ∩ B).Nonempty; · exact Or.inr ⟨kb, m⟩
        exact Or.inl (route (swap G s) m)
    rcases either with ⟨ka, m⟩ | ⟨kb, m⟩
    · obtain ⟨Y, yl, sub⟩ := li ka (keep_full G s ka cn cs conn full m)
      exact ⟨Y, mem_union_left _ yl, sub⟩
    · obtain ⟨Y, yr, sub⟩ := ri kb (keep_full G (swap G s) kb cn cs conn full m)
      exact ⟨Y, mem_union_right _ yr, sub⟩
private lemma local_atom {S A B X : Finset V} (s : Split G S A B) (a : Atom G A X) (full :
    Full G A (A ∩ B)) : Atom G S X := by
  obtain ⟨L, t⟩ := exists_decomposition G A
  obtain ⟨Y, ym, large⟩ := extending_bag G t inter_subset_left s.2.2.2.1 full
  -- If this atom lay in the overlap, the full witness would put it strictly
  -- inside another terminal bag on its own side.
  have notB : ¬X ⊆ B := by
    intro xb; have xk := subset_inter a.2.1 xb; have good := leaves_inside G t ym
    have eq := a.2.2.2 Y (mem_powerset.mpr good.1) good.2 (xk.trans large.subset)
    exact large.not_ge (eq ▸ xk)
  refine ⟨a.1, a.2.1.trans s.1.subset, a.2.2.1, ?_⟩; intro Z zs zt xz
  have za := (one_side G s (mem_powerset.mp zs) zt).resolve_right (fun zb => notB (xz.trans zb))
  exact a.2.2.2 Z (mem_powerset.mpr za) zt xz

/-- **Full-sided clique cuts need no pruning across the split.** If each side
has a connected full witness for the separating clique, then the atoms of the
parent are exactly the atoms of its two sides. In particular the overlap cannot
survive as a spurious atom of a side.

Source: Berry–Simonet, [§2, pp. 3–4, Characterization 2.3](https://arxiv.org/pdf/1607.02911v1#page=4), full components and atoms of clique minimal separator decomposition. -/
public theorem full_split_atoms {S A B X : Finset V} (s : Split G S A B) (fa : Full G A
    (A ∩ B)) (fb : Full G B (A ∩ B)) : Atom G S X ↔ Atom G A X ∨ Atom G B X := by
  constructor
  · intro a; have localize {T : Finset V} (ts : T ⊆ S) (xt : X ⊆ T) : Atom G T X :=
      ⟨a.1, xt, a.2.2.1, fun Y ym => a.2.2.2 Y (mem_powerset.mpr ((mem_powerset.mp ym).trans ts))⟩
    exact (one_side G s a.2.1 a.2.2.1).imp (localize s.1.subset) (localize s.2.1.subset)
  · rintro (a | b); · exact local_atom G s a fa
    exact local_atom G (swap G s) b (by simpa [inter_comm] using fb)


/-- **Reachability on a specified carrier.** Both endpoints must belong and must
be connected by a walk in that induced graph. This avoids choosing arbitrary labels
when deleting vertices or restoring one separator vertex.

Source: Berry–Simonet, [§2, p. 3](https://arxiv.org/pdf/1607.02911v1#page=3), components after deletion. -/
@[expose] public def Joined (U : Finset V) (a b : V) := ∃ (am : a ∈ U) (bm : b ∈ U), (G.induce
    (U : Set V)).Reachable ⟨a, am⟩ ⟨b, bm⟩
omit [DecidableEq V] in
private lemma joined_symm {U : Finset V} {a b : V} : Joined G U a b ↔ Joined G U b a := by
  classical
  constructor <;> rintro ⟨am, bm, p⟩ <;> exact ⟨bm, am, p.symm⟩
private noncomputable def comp (U : Finset V) (a : V) : Finset V := by
  classical exact U.filter (Joined G U a)
omit [DecidableEq V] in
private lemma in_comp {U : Finset V} {a x : V} : x ∈ comp G U a ↔ Joined G U a x := by
  classical
  simp only [comp, mem_filter]; exact and_iff_right_of_imp (fun ⟨_, xm, _⟩ => xm)
omit [DecidableEq V] in
private lemma comp_sub (U : Finset V) (a : V) : comp G U a ⊆ U :=
  fun _ m => by obtain ⟨_, xm, _⟩ := (in_comp G).mp m; exact xm
omit [DecidableEq V] in
private lemma self_comp {U : Finset V} {a : V} (am : a ∈ U) : a ∈ comp G U a :=
    (in_comp G).mpr ⟨am, am, .refl _⟩
omit [DecidableEq V] in
private lemma comp_closed (U : Finset V) (a : V) {x y : V} (xm : x ∈ comp G U a) (ym : y ∈ U)
    (ed : G.Adj x y) : y ∈ comp G U a := by
  classical
  obtain ⟨am, xu, p⟩ := (in_comp G).mp xm
  exact (in_comp G).mpr ⟨am, ym, p.trans (show (G.induce (U : Set V)).Adj ⟨x, xu⟩ ⟨y, ym⟩ from
    ed).reachable⟩
omit [DecidableEq V] in
private lemma comp_conn (U : Finset V) (a : V) : (G.induce (↑(comp G U a) :
    Set V)).Preconnected := by
  classical
  let C := comp G U a
  have lift {x y : ↥(U : Set V)} (p : (G.induce (U : Set V)).Walk x y)
    (xm : x.val ∈ C) : ∃ ym : y.val ∈ C, (G.induce (C : Set V)).Reachable ⟨x.val, xm⟩ ⟨y.val,
      ym⟩ := by
    induction p with
    | nil => exact ⟨xm, .refl _⟩
    | @cons x y v ed _ ih =>
      have yc := comp_closed G U a xm y.prop ed; obtain ⟨vm, reach⟩ := ih yc
      exact ⟨vm, (show (G.induce (C : Set V)).Adj ⟨x.val, xm⟩ ⟨y.val, yc⟩ from
        ed).reachable.trans reach⟩
  intro x y
  obtain ⟨am, xu, px⟩ := (in_comp G).mp x.prop; obtain ⟨_, yu, py⟩ := (in_comp G).mp y.prop
  obtain ⟨p⟩ := px.symm.trans py; exact (lift p x.prop).choose_spec

/-- **Minimal separator for a particular pair.** Both endpoints survive deletion;
they are disconnected after deleting `K`, but reachable after deleting *every*
proper subset of `K`. Minimality is for this pair, not minimum cardinality among
all separators of the graph.

Source: Berry–Simonet, [§2, p. 3](https://arxiv.org/pdf/1607.02911v1#page=3), minimal `ab`-separators. -/
@[expose] public def MinimalBetween (S K : Finset V) (a b : V) :=
    a ∈ S \ K ∧ b ∈ S \ K ∧ ¬Joined G (S \ K) a b ∧ ∀ J ⊂ K, Joined G (S \ J) a b
private lemma min_symm {S K : Finset V} {a b : V} (m : MinimalBetween G S K a b) :
    MinimalBetween G S K b a := ⟨m.2.1, m.1, mt (joined_symm G).mpr m.2.2.1, fun J sub =>
      (joined_symm G).mp (m.2.2.2 J sub)⟩
private lemma full_of_min {S A B : Finset V} (s : Split G S A B) {a b : V} (am : a ∈ A \ B) (bm :
    b ∈ B \ A) (m : MinimalBetween G S (A ∩ B) a b) : Full G A (A ∩ B) := by
  let K := A ∩ B; let U := S \ K; let C := comp G U a
  have start : a ∈ C := self_comp G m.1
  have side {c : V} (cm : c ∈ C) : c ∈ A \ B := by
    obtain ⟨ax, cx, p⟩ := (in_comp G).mp cm; exact stay G (side_closed G s) p am
  refine ⟨C, ⟨a, start⟩, ?_, comp_conn G U a, ?_⟩
  · intro c cm
    have ca := side cm
    exact mem_sdiff.mpr ⟨(mem_sdiff.mp ca).1, (mem_sdiff.mp (comp_sub G U a cm)).2⟩
  · intro k km; by_contra! no; have reach := m.2.2.2 (K.erase k) (erase_ssubset km)
    obtain ⟨ax, bx, p⟩ := reach
    have closed : ∀ u ∈ C, ∀ v ∈ S \ K.erase k, G.Adj u v → v ∈ C := by
      intro u um v vm ed; obtain ⟨vs, vo⟩ := mem_sdiff.mp vm
      by_cases eq : v = k; · subst v; exact (no u um ed.symm).elim
      exact comp_closed G U a um (mem_sdiff.mpr ⟨vs, fun h => vo (mem_erase.mpr ⟨eq, h⟩)⟩) ed
    exact (mem_sdiff.mp bm).2 (mem_sdiff.mp (side (stay G closed p start))).1

/-- **Atoms glue without pruning across a clique minimal separator.** When the
clique is minimal for an exclusive pair, the pair's two surviving components touch
every separator vertex. Hence neither side's atom can be contained in the overlap.

Source: Berry–Simonet, [§2, pp. 3–4, Characterization 2.3](https://arxiv.org/pdf/1607.02911v1#page=4), citing Leimer. -/
public theorem minimal_split_atoms {S A B X : Finset V} (s : Split G S A B) {a b : V} (am :
    a ∈ A \ B) (bm : b ∈ B \ A) (m : MinimalBetween G S (A ∩ B) a b) : Atom G S X ↔
      Atom G A X ∨ Atom G B X := by
  have rev : MinimalBetween G S (B ∩ A) b a := by rw [inter_comm]; exact min_symm G m
  apply full_split_atoms G s (full_of_min G s am bm m)
  rw [inter_comm]; exact full_of_min G (swap G s) bm am rev

/-- **Any decomposable carrier admits a pair-minimal clique split.** Start with
vertices on opposite exclusive sides and minimize the original separator among its
subsets that still separate that pair. It remains a clique; taking one component
against the rest gives two genuine smaller sides.

Source: Berry–Simonet, [§2, pp. 3–4](https://arxiv.org/pdf/1607.02911v1#page=3), clique minimal separators and full components. -/
public theorem exists_minimal_split {S : Finset V} (nt : ¬Terminal G S) :
    ∃ A B, Split G S A B ∧ ∃ a ∈ A \ B, ∃ b ∈ B \ A, MinimalBetween G S (A ∩ B) a b := by
  classical
  unfold Terminal at nt; push Not at nt; obtain ⟨P, _, Q, _, s⟩ := nt
  obtain ⟨⟨a, am⟩, b, bm⟩ := exclusives G s; let J := P ∩ Q
  have ax := mem_sdiff.mp am; have bx := mem_sdiff.mp bm
  have aout : a ∉ J := fun h => ax.2 (mem_inter.mp h).2
  have bout : b ∉ J := fun h => bx.2 (mem_inter.mp h).1
  have no : ¬Joined G (S \ J) a b := fun ⟨_, _, p⟩ => bx.2 (mem_sdiff.mp (stay G
    (side_closed G s) p am)).1
  let F := J.powerset.filter (fun T => ¬Joined G (S \ T) a b)
  obtain ⟨K, km, small⟩ := F.exists_min_image card ⟨J, mem_filter.mpr
    ⟨mem_powerset.mpr Subset.rfl, no⟩⟩
  obtain ⟨kj, sep⟩ := mem_filter.mp km; have sub := mem_powerset.mp kj; let U := S \ K
  have au : a ∈ U := mem_sdiff.mpr ⟨s.1.subset ax.1, fun h => aout (sub h)⟩
  have bu : b ∈ U := mem_sdiff.mpr ⟨s.2.1.subset bx.1, fun h => bout (sub h)⟩
  have minimal : MinimalBetween G S K a b := by
    refine ⟨au, bu, sep, ?_⟩
    intro H hk
    by_contra still
    exact (card_lt_card hk).not_ge (small H (mem_filter.mpr ⟨mem_powerset.mpr
      (hk.subset.trans sub), still⟩))
  let C := comp G U a
  let D := U \ C; have ac := self_comp G au; have bc : b ∉ C := mt (in_comp G).mp sep
  have bd : b ∈ D := mem_sdiff.mpr ⟨bu, bc⟩; have cs := comp_sub G U a
  have split := split_of_parts G (sub.trans (inter_subset_left.trans s.1.subset))
    (s.2.2.2.1.subset sub) ⟨a, ac⟩ ⟨b, bd⟩ disjoint_sdiff (union_sdiff_of_subset cs)
      (fun x xm y ym ed => (mem_sdiff.mp ym).2 (comp_closed G U a xm (mem_sdiff.mp ym).1 ed))
  refine ⟨_, _, split.1, a, mem_sdiff.mpr ⟨mem_union_right _ ac, ?_⟩, b, mem_sdiff.mpr
    ⟨mem_union_right _ bd, ?_⟩, ?_⟩
  · intro m; exact (mem_union.mp m).elim (mem_sdiff.mp au).2 (fun d => (mem_sdiff.mp d).2 ac)
  · intro m; exact (mem_union.mp m).elim (mem_sdiff.mp bu).2 bc
  · rw [split.2]; exact minimal


/-- **Decomposition using only pair-minimal clique separators.** Every branch
names a surviving pair for which its separator is minimal. The pair witnesses and
the tree shape need not be unique; the leaf bags will be.

Source: Berry–Simonet, [§1, p. 1 and Characterization 2.3, p. 4](https://arxiv.org/pdf/1607.02911v1#page=4), clique minimal separator decomposition. -/
public inductive MinimalRun (G : SimpleGraph V) : Finset V → Finset (Finset V) → Prop where
  /-- A terminal set is a raw leaf. -/
  | leaf {S} (terminal : Terminal G S) : MinimalRun G S {S}
  /-- Cut over a clique minimal for two specified vertices on opposite sides. -/
  | branch {S A B L R a b} (split : Split G S A B) (leftVertex : a ∈ A \ B)
    (rightVertex : b ∈ B \ A) (minimal : MinimalBetween G S (A ∩ B) a b) (left : MinimalRun G A L)
      (right : MinimalRun G B R) : MinimalRun G S (L ∪ R)

/-- **A complete pair-minimal decomposition always exists.** Each time we
can split at all, we can instead split at a clique minimal for one surviving pair.
Consequently no premise assuming a decomposition oracle is needed for the atom theorem.

Source: Berry–Simonet, [§1, p. 1 and §2, pp. 3–4](https://arxiv.org/pdf/1607.02911v1#page=4), decomposition by clique minimal separators. -/
public theorem exists_minimal_run (S : Finset V) : ∃ L, MinimalRun G S L := by
  classical
  induction S using Finset.strongInduction with
  | _ S ih =>
    by_cases t : Terminal G S; · exact ⟨{S}, .leaf t⟩
    obtain ⟨A, B, s, a, am, b, bm, m⟩ := exists_minimal_split G t
    obtain ⟨L, l⟩ := ih A s.1; obtain ⟨R, r⟩ := ih B s.2.1; exact ⟨_, .branch s am bm m l r⟩

/-- **Tarjan–Leimer canonical atoms for minimal splitting.** For a nonempty
carrier every complete derivation using pair-minimal separators has already produced
exactly the canonical family as its raw leaf sets. This differs from arbitrary
splitting, for which genuine containment and pruning can occur.

Source: R. E. Tarjan, *Decomposition by clique separators* (not read; unverified); H.-G. Leimer, *Optimal decomposition by clique separators* (not read; unverified); Berry–Simonet, [§1, p. 1 and Characterization 2.3, p. 4](https://arxiv.org/pdf/1607.02911v1#page=4). -/
public theorem minimal_leaves [DecidableRel G.Adj] {S L} (tree : MinimalRun G S L) (non :
    S.Nonempty) : L = atoms G S := by
  induction tree with
  | @leaf U t =>
    have d : Decomposes G U {U} := .leaf t
    ext X; rw [mem_atoms, atom_iff_maximal_leaf G d, mem_singleton]; constructor
    · rintro rfl; exact ⟨non, rfl, fun Y m _ => mem_singleton.mp m⟩
    · exact fun h => h.2.1
  | branch s am bm m l r li ri =>
    rw [li ⟨_, (mem_sdiff.mp am).1⟩, ri ⟨_, (mem_sdiff.mp bm).1⟩]
    ext X; rw [mem_union, mem_atoms, mem_atoms, mem_atoms, minimal_split_atoms G s am bm m]


omit [DecidableEq V] in
private lemma joined_mono {U T : Finset V} (ut : U ⊆ T) {a b : V} (p : Joined G U a b) :
    Joined G T a b := by
  obtain ⟨au, bu, path⟩ := p
  let f : G.induce (U : Set V) →g G.induce (T : Set V) :=
    ⟨fun v => ⟨v.val, ut v.prop⟩, fun {x y} e => e⟩
  exact ⟨ut au, ut bu, path.map f⟩

/-- **Restoring one separator vertex at a time tests pair-minimality.** It is
enough to regain a path after each single restoration: deleting any proper subset
leaves at least as many vertices as one of these tests.

Source: Berry–Simonet, [§2, p. 3](https://arxiv.org/pdf/1607.02911v1#page=3), minimal `ab`-separators; single-restoration test derived here. -/
public theorem minimal_iff_restore {S K : Finset V} {a b : V} :
    MinimalBetween G S K a b ↔ a ∈ S \ K ∧ b ∈ S \ K ∧ ¬Joined G (S \ K) a b ∧
      ∀ k ∈ K, Joined G (S \ K.erase k) a b := by
  refine ⟨fun m => ⟨m.1, m.2.1, m.2.2.1, fun k km => m.2.2.2 _ (erase_ssubset km)⟩, ?_⟩
  rintro ⟨au, bu, apart, restore⟩; refine ⟨au, bu, apart, ?_⟩; intro J jk
  obtain ⟨v, vk, vj⟩ := not_subset.mp jk.not_ge
  apply joined_mono G _ (restore v vk); intro u m; obtain ⟨us, out⟩ := mem_sdiff.mp m
  exact mem_sdiff.mpr ⟨us, fun uj => out (mem_erase.mpr ⟨fun eq => vj (eq ▸ uj), jk.subset uj⟩)⟩

/-- **Check a pair-minimal separator certificate.** Both labels must survive,
reachability must fail when the whole set is deleted, and it must return after each
single restoration. The connectivity test uses the actual finite induced graph.

Source: Berry–Simonet, [§2, p. 3](https://arxiv.org/pdf/1607.02911v1#page=3); the bounded certificate check is derived here. -/
@[expose] public def checkMinimal [DecidableRel G.Adj] (S K : Finset V) (a b : V) : Bool := by
  letI (U : Finset V) : Decidable (Joined G U a b) := by unfold Joined; infer_instance
  exact decide (a ∈ S \ K ∧ b ∈ S \ K ∧ ¬Joined G (S \ K) a b ∧
    ∀ k ∈ K, Joined G (S \ K.erase k) a b)

/-- **Minimal separator checker specification.** Acceptance verifies minimality
for these endpoints against all proper subsets, not just the fact that deleting
the entire clique separates them.

Source: Berry–Simonet, [§2, p. 3](https://arxiv.org/pdf/1607.02911v1#page=3). -/
public theorem checkMinimal_iff [DecidableRel G.Adj] {S K : Finset V} {a b : V} :
    checkMinimal G S K a b = true ↔ MinimalBetween G S K a b := by
  rw [minimal_iff_restore]; simp only [checkMinimal, decide_eq_true_eq]

end SimpleGraph.CliqueSeparatorAtoms
