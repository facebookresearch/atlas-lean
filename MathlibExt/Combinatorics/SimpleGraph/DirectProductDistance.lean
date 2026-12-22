/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.SimpleGraph.SnortOppositions
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.Combinatorics.SimpleGraph.Walk.Counting

/-!
# Distances and components in the direct product

Both coordinates traverse an edge on every step. We use the tensor-product case of the
existing Boolean formula product, not the Cartesian or strong product. `distance` takes
the minimum of two parity maxima; `connected_iff` gives Weichsel’s criterion, while
`componentEquiv` names both components in the bipartite case. `evaluate` computes the
extended distance from the factors and `shortest` constructs an optimal product walk.
-/
namespace SimpleGraph.DirectProduct
open Finset
variable {V W : Type*}

/-- **Direct graph product.** Specialize the formula product to simultaneous adjacency.
There is no option to move in only one coordinate, even when the other vertex is held fixed.

Source: Brešar, Gastineau, Klavžar and Togni, [*Exact Distance Graphs of Product Graphs*, §1, p. 3](https://arxiv.org/pdf/1810.10198v1#page=3), definitions of the four graph products. -/
public abbrev graph [DecidableEq V] [DecidableEq W] (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] :=
  MetaMathlibExt.formulaProduct (fun e f _ _ => e && f) G H

section Product
variable [DecidableEq V] [DecidableEq W] (G : SimpleGraph V) (H : SimpleGraph W)
variable [DecidableRel G.Adj] [DecidableRel H.Adj]

/-- **Simultaneous adjacency.** A product edge projects to an edge in each factor, and
any such pair of edges is a product edge.

Source: Brešar et al., [§1, p. 3](https://arxiv.org/pdf/1810.10198v1#page=3). -/
public theorem adj_iff (x y : V × W) : (graph G H).Adj x y ↔ G.Adj x.1 y.1 ∧ H.Adj x.2 y.2 := by
  simp only [graph, MetaMathlibExt.formulaProduct, fromRel_adj, Bool.and_eq_true, decide_eq_true_eq]
  rw [G.adj_comm y.1 x.1, H.adj_comm y.2 x.2, or_self]
  exact ⟨And.right, fun h => ⟨fun e => h.1.ne (congrArg Prod.fst e), h⟩⟩

private def fstHom : graph G H →g G := ⟨Prod.fst, fun {a b} e => ((adj_iff G H a b).mp e).1⟩
private def sndHom : graph G H →g H := ⟨Prod.snd, fun {a b} e => ((adj_iff G H a b).mp e).2⟩

variable {G H} in
/-- **Zipping two walks of equal length.** Combine a walk in each factor, step by step, into a
walk of the direct product. -/
@[expose] public def zip {a b : V} (p : G.Walk a b) {c d : W} (q : H.Walk c d)
    (eq : p.length = q.length) :
    (graph G H).Walk (a, c) (b, d) :=
  match p, q with
  | .nil, .nil => .nil
  | .cons e p, .cons f q => .cons ((adj_iff G H _ _).mpr ⟨e, f⟩) (zip p q (Nat.succ.inj eq))

private lemma zip_len {a b : V} (p : G.Walk a b) {c d : W} (q : H.Walk c d)
    (eq : p.length = q.length) :
    (zip p q eq).length = p.length := by
  induction p generalizing c d with
  | nil => cases q with
    | nil => rfl
    | cons e q => change 0 = q.length + 1 at eq; omega
  | cons e p ih => cases q with
    | nil => simp at eq
    | cons f q => simp [zip, ih]

/-- **Product walk lengths are the common lengths.** Projection preserves length in
both coordinates. Conversely equal-length walks can be zipped, edge by edge, without
inserting pauses. This statement also covers isolated vertices and length zero.

Source: Brešar et al., [§2, Lemma 2.1(iii), p. 4](https://arxiv.org/pdf/1810.10198v1#page=4), common-length characterization of direct-product distance. -/
public theorem exact_length (x y : V × W) (n : ℕ) :
    (∃ p : (graph G H).Walk x y, p.length = n) ↔
      (∃ p : G.Walk x.1 y.1, p.length = n) ∧ ∃ q : H.Walk x.2 y.2, q.length = n := by
  constructor
  · rintro ⟨p, e⟩; exact ⟨⟨p.map (fstHom G H), (Walk.length_map ..).trans e⟩,
      ⟨p.map (sndHom G H), (Walk.length_map ..).trans e⟩⟩
  · rintro ⟨⟨p, l⟩, q, k⟩; exact ⟨zip p q (l.trans k.symm), (zip_len G H ..).trans l⟩

end Product

private abbrev K₂ := completeGraph (Fin 2)
private lemma color_parity {G : SimpleGraph V} (C : G.Coloring (Fin 2)) {u v : V} (p : G.Walk u v) :
    ((C u).val + p.length) % 2 = (C v).val := by
  induction p with
  | @nil x => change ((C x).val + 0) % 2 = _; rw [Nat.add_zero, Nat.mod_eq_of_lt (C x).isLt]
  | @cons a b c e p ih =>
    have ne : (C a).val ≠ (C b).val := fun h => C.valid e (Fin.ext h)
    have ha := (C a).isLt; have hb := (C b).isLt; simp only [Walk.length_cons]; omega

private lemma toggle (i j : Fin 2) (n : ℕ) :
    (∃ p : K₂.Walk i j, p.length = n) ↔ (i.val + n) % 2 = j.val := by
  constructor
  · rintro ⟨p, rfl⟩; exact color_parity (Coloring.mk id (fun h => h) : K₂.Coloring (Fin 2)) p
  · intro eq; induction n generalizing i with
    | zero =>
      have ij : i = j := Fin.ext (by simpa only [Nat.add_zero, Nat.mod_eq_of_lt i.isLt] using eq)
      subst j; exact ⟨.nil, rfl⟩
    | succ n ih =>
      let k : Fin 2 := ⟨1 - i.val, by have := i.isLt; omega⟩
      have diff : K₂.Adj i k := by
        change i ≠ k; intro h; have hv := congrArg Fin.val h; dsimp [k] at hv; have := i.isLt
        omega
      obtain ⟨p, l⟩ := ih k (by dsimp [k]; have := i.isLt; omega)
      exact ⟨p.cons diff, by simp [l]⟩

/-- **Parity-constrained extended distance.** Use the two-sheet lift by the single edge:
start on sheet zero and end on sheet `k`. The resulting extended distance is infinite
exactly when the corresponding parity of walk does not exist.

Source: Brešar et al., [Lemma 2.1(iii), p. 4](https://arxiv.org/pdf/1810.10198v1#page=4), specialized to the two-vertex factor. -/
public noncomputable def parityDist [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : Fin 2) (a b : V) : ℕ∞ :=
  (graph G K₂).edist (a, 0) (b, k)

section One
variable [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
private lemma lift_spec (a b : V) (k : Fin 2) (n : ℕ) :
    (∃ p : (graph G K₂).Walk (a, 0) (b, k), p.length = n) ↔
      (∃ p : G.Walk a b, p.length = n) ∧ n % 2 = k.val := by
  rw [exact_length, toggle]; simp

/-- **Least-length specification for a parity distance.** An extended number is a lower
bound exactly if it is a lower bound for every walk with the requested parity. The bound
is unconstrained for an empty class of walks.

Source: Brešar et al., [Lemma 2.1(iii), p. 4](https://arxiv.org/pdf/1810.10198v1#page=4), synchronized walks; this lower-bound formulation is derived here. -/
public theorem le_parity_iff (a b : V) (k : Fin 2) (d : ℕ∞) : d ≤ parityDist G k a b ↔
    ∀ p : G.Walk a b, p.length % 2 = k.val → d ≤ p.length := by
  change d ≤ ⨅ p : (graph G K₂).Walk (a, 0) (b, k), (p.length : ℕ∞) ↔ _; rw [le_iInf_iff]
  constructor
  · intro h p m; obtain ⟨w, l⟩ := (lift_spec G a b k p.length).mpr ⟨⟨p, rfl⟩, m⟩
    simpa [l] using h w
  · intro h w; obtain ⟨⟨p, l⟩, m⟩ := (lift_spec G a b k w.length).mp ⟨w, rfl⟩
    exact l ▸ h p (l.symm ▸ m)

/-- **Finite parity minima are attained.** A finite parity distance supplies a walk of
that parity whose length realizes the minimum; the ordinary zero convention for
unreachable vertices is not used.

Source: Brešar et al., [Lemma 2.1(iii), p. 4](https://arxiv.org/pdf/1810.10198v1#page=4); attainment in the two-sheet lift is derived here. -/
public theorem parity_attained (a b : V) (k : Fin 2) (h : parityDist G k a b ≠ ⊤) :
    ∃ p : G.Walk a b, p.length % 2 = k.val ∧ (p.length : ℕ∞) = parityDist G k a b := by
  obtain ⟨w, l⟩ := exists_walk_of_edist_ne_top h
  obtain ⟨⟨p, eq⟩, m⟩ := (lift_spec G a b k w.length).mp ⟨w, rfl⟩
  exact ⟨p, eq.symm ▸ m, eq.symm ▸ l⟩

private lemma min_le {a b : V} (k : Fin 2) (p : G.Walk a b) (m : p.length % 2 = k.val) :
    parityDist G k a b ≤ p.length := (le_parity_iff G a b k _).mp le_rfl p m

/-- **Unconstrained distance splits into two parities.** Taking the smaller parity
distance recovers Mathlib's `edist`, including infinity if no walk exists.

Source: Brešar et al., [§1 and Lemma 2.1, pp. 3–4](https://arxiv.org/pdf/1810.10198v1#page=4); this split of the minimum is derived here. -/
public theorem edist_split (a b : V) :
    G.edist a b = min (parityDist G 0 a b) (parityDist G 1 a b) := by
  apply le_antisymm
  · exact le_min ((le_parity_iff ..).mpr (fun p _ => G.edist_le p))
      ((le_parity_iff ..).mpr (fun p _ => G.edist_le p))
  · apply le_iInf; intro p; by_cases even : p.length % 2 = 0
    · exact (min_le_left ..).trans (min_le G 0 p even)
    · exact (min_le_right ..).trans (min_le G 1 p (by change _ = 1; omega))

end One

section Metric
variable [DecidableEq V] [DecidableEq W] (G : SimpleGraph V) (H : SimpleGraph W)
variable [DecidableRel G.Adj] [DecidableRel H.Adj]

/-- **Deciding product adjacency in the two factors.** The tensor specialization can
be tested without building an edge set on the product.

Source: Brešar et al., [§1, p. 3](https://arxiv.org/pdf/1810.10198v1#page=3), the two-coordinate adjacency rule. -/
public instance productDecidable : DecidableRel (graph G H).Adj := fun x y =>
  decidable_of_iff (G.Adj x.1 y.1 ∧ H.Adj x.2 y.2) (adj_iff G H x y).symm

omit [DecidableEq V] [DecidableRel G.Adj] in
private lemma pad {a b : V} (p : G.Walk a b) (start : ∃ x, G.Adj a x) (n : ℕ)
    (le : p.length ≤ n) (par : n % 2 = p.length % 2) : ∃ q : G.Walk a b, q.length = n := by
  obtain ⟨x, e⟩ := start
  have extra (k : ℕ) : ∃ q : G.Walk a b, q.length = p.length + 2 * k := by
    induction k with
    | zero => exact ⟨p, by omega⟩
    | succ k ih =>
      obtain ⟨q, h⟩ := ih; exact ⟨(q.cons e.symm).cons e, by simp only [Walk.length_cons]; omega⟩
  obtain ⟨q, h⟩ := extra ((n - p.length) / 2); exact ⟨q, by omega⟩

private lemma sync {x y : V × W} (p : G.Walk x.1 y.1) (q : H.Walk x.2 y.2)
    (g : ∃ z, G.Adj x.1 z) (h : ∃ z, H.Adj x.2 z) (par : p.length % 2 = q.length % 2) :
    ∃ r : (graph G H).Walk x y, r.length = max p.length q.length := by
  let n := max p.length q.length
  have m : n % 2 = p.length % 2 := by
    rcases le_total p.length q.length with l | l <;> simp [n, l, par]
  exact (exact_length G H x y n).mpr
    ⟨pad G p g n (le_max_left ..) m, pad H q h n (le_max_right ..) (m.trans par)⟩

/-- **Distance of either parity in the direct product.** If both starting coordinates
have a neighbor, the shortest walk of the requested parity has length the larger of
the two factor parity distances. Infinity propagates when either factor lacks that parity.
Only the starting vertices need a neighbor to insert the two-step backtracks.

Source: Brešar et al., [Lemma 2.1(iii), p. 4](https://arxiv.org/pdf/1810.10198v1#page=4); the parity maximum follows here by synchronizing walks. -/
public theorem parity_max (x y : V × W) (k : Fin 2) (g : ∃ z, G.Adj x.1 z) (h : ∃ z, H.Adj x.2 z) :
    parityDist (graph G H) k x y = max (parityDist G k x.1 y.1) (parityDist H k x.2 y.2) := by
  apply le_antisymm
  · by_cases gt : parityDist G k x.1 y.1 = ⊤; · simp [gt]
    by_cases ht : parityDist H k x.2 y.2 = ⊤; · simp [ht]
    obtain ⟨p, pm, pl⟩ := parity_attained G _ _ k gt
    obtain ⟨q, qm, ql⟩ := parity_attained H _ _ k ht
    obtain ⟨r, rl⟩ := sync G H p q g h (pm.trans qm.symm)
    have rm : r.length % 2 = k.val := by rw [rl]; rcases le_total p.length q.length with l | l
                                         · rwa [max_eq_right l]
                                         · rwa [max_eq_left l]
    have le := min_le (graph G H) k r rm
    rw [← pl, ← ql]; rw [rl] at le; exact le
  · apply (le_parity_iff ..).mpr; intro r rm
    obtain ⟨⟨p, pl⟩, q, ql⟩ := (exact_length G H x y r.length).mp ⟨r, rfl⟩
    exact max_le (pl ▸ min_le G k p (pl.symm ▸ rm)) (ql ▸ min_le H k q (ql.symm ▸ rm))

/-- **Exact extended distance in the direct product.** Take the maximum of the even
factor distances and the maximum of the odd ones, *then* the smaller of these two answers.
The parities must agree. Ordinary factor distances cannot be substituted into this formula.

Source: Brešar et al., [§2, Lemma 2.1(iii), p. 4](https://arxiv.org/pdf/1810.10198v1#page=4), giving the shortest common walk length; this min–max expression is derived here. -/
public theorem distance (x y : V × W) (g : ∃ z, G.Adj x.1 z) (h : ∃ z, H.Adj x.2 z) :
    (graph G H).edist x y = min (max (parityDist G 0 x.1 y.1) (parityDist H 0 x.2 y.2))
      (max (parityDist G 1 x.1 y.1) (parityDist H 1 x.2 y.2)) := by
  rw [edist_split, parity_max G H x y 0 g h, parity_max G H x y 1 g h]

/-- **Isolated-coordinate exception.** If either starting coordinate has no incident
edge, no nontrivial walk can leave the product vertex. Its distance is zero to itself
and infinity to every other vertex; the usual parity padding need not work in this case.

Source: Brešar et al., [§1 and Lemma 2.1(iii), pp. 3–4](https://arxiv.org/pdf/1810.10198v1#page=4); this boundary case follows from simultaneous adjacency. -/
public theorem isolated_distance (x y : V × W) (iso : (∀ z, ¬ G.Adj x.1 z) ∨ (∀ z, ¬ H.Adj x.2 z)) :
    (graph G H).edist x y = if x = y then 0 else ⊤ := by
  split_ifs with eq; · subst y; exact edist_self
  apply edist_eq_top_of_not_reachable; rintro ⟨p⟩; cases p with
  | nil => exact eq rfl
  | cons e _ =>
    obtain ⟨a, b⟩ := (adj_iff G H _ _).mp e; exact iso.elim (fun no => no _ a) (fun no => no _ b)

/-- **Reachability is a common-parity question.** Between two product vertices there is
a walk if and only if their two coordinate pairs have walks of the same parity, provided
both starting coordinates have a neighbor. The walk lengths need not initially agree.

Source: Brešar et al., [Lemma 2.1(iii), p. 4](https://arxiv.org/pdf/1810.10198v1#page=4), and two-step padding. -/
public theorem reachable_iff (x y : V × W) (g : ∃ z, G.Adj x.1 z) (h : ∃ z, H.Adj x.2 z) :
    (graph G H).Reachable x y ↔ ∃ (p : G.Walk x.1 y.1) (q : H.Walk x.2 y.2),
        p.length % 2 = q.length % 2 := by
  constructor
  · rintro ⟨r⟩; obtain ⟨⟨p, pl⟩, q, ql⟩ := (exact_length G H x y r.length).mp ⟨r, rfl⟩
    exact ⟨p, q, by rw [pl, ql]⟩
  · rintro ⟨p, q, par⟩; exact ⟨(sync G H p q g h par).choose⟩

end Metric

private lemma neighbor {G : SimpleGraph V} [Nontrivial V] (g : G.Connected) (x : V) :
    ∃ z, G.Adj x z :=
  exists_adj_iff_not_isIsolated.mpr (g.preconnected.not_isIsolated x)

/-- **Both parities of walks in a connected nonbipartite graph.** An odd closed walk
can be reached from either endpoint; the detour to it and back has odd length. Inserting
that detour changes the parity without changing the endpoints.

Source: Brešar et al., [§3, proof of Proposition 3.4(a), p. 10](https://arxiv.org/pdf/1810.10198v1#page=10), for Weichsel's nonbipartite criterion; the parity witness is derived here. -/
public theorem both_parities {G : SimpleGraph V} (g : G.Connected) (nb : ¬G.IsBipartite)
    (a b : V) (k : Fin 2) :
    ∃ p : G.Walk a b, p.length % 2 = k.val := by
  rw [isBipartite_iff_forall_walk_even_length] at nb; push Not at nb
  obtain ⟨r, loop, odd⟩ := nb; obtain ⟨w⟩ := g a r; obtain ⟨p⟩ := g a b
  by_cases eq : p.length % 2 = k.val; · exact ⟨p, eq⟩
  refine ⟨w.append (loop.append (w.reverse.append p)), ?_⟩
  simp only [Walk.length_append, Walk.length_reverse]
  have := k.isLt; rw [Nat.odd_iff] at odd; omega

section Components
variable [DecidableEq V] [DecidableEq W] (G : SimpleGraph V) (H : SimpleGraph W)
variable [DecidableRel G.Adj] [DecidableRel H.Adj]

/-- **Component label from two bipartitions.** Record whether the two factor colors
agree. Relabeling one bipartition exchanges the names of the two classes but does not
change the partition into components.

Source: Brešar et al., [§1 and §3, pp. 3, 10](https://arxiv.org/pdf/1810.10198v1#page=10), for direct-product adjacency and Weichsel's connectivity criterion; these component labels are derived here. -/
@[expose] public def label (C : G.Coloring (Fin 2)) (D : H.Coloring (Fin 2)) (x : V × W) : Bool :=
  decide (C x.1 = D x.2)

private lemma mod_label (a b c d : Fin 2) (n m : ℕ) (p : (a.val + n) % 2 = b.val)
    (q : (c.val + m) % 2 = d.val) : n % 2 = m % 2 ↔ decide (a = c) = decide (b = d) := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> simp_all <;> omega

/-- **Reachability for two bipartite factors.** In connected, nontrivial factors two
product vertices belong to the same component precisely when their agreement labels
coincide. This gives the actual two classes, not just a failure of connectivity.

Source: Brešar et al., [§3, p. 10](https://arxiv.org/pdf/1810.10198v1#page=10), for the connectivity criterion; the exact classes follow by matching walk parities. -/
public theorem reachable_iff_label [Nontrivial V] [Nontrivial W] (g : G.Connected) (h : H.Connected)
    (C : G.Coloring (Fin 2)) (D : H.Coloring (Fin 2)) (x y : V × W) :
    (graph G H).Reachable x y ↔ label G H C D x = label G H C D y := by
  rw [reachable_iff G H x y (neighbor g _) (neighbor h _)]
  have same (p : G.Walk x.1 y.1) (q : H.Walk x.2 y.2) :=
    mod_label _ _ _ _ _ _ (color_parity C p) (color_parity D q)
  constructor
  · rintro ⟨p, q, l⟩; exact (same p q).mp l
  · intro l; obtain ⟨p⟩ := g x.1 y.1; obtain ⟨q⟩ := h x.2 y.2; exact ⟨p, q, (same p q).mpr l⟩

omit [DecidableEq V] [DecidableEq W] [DecidableRel G.Adj] [DecidableRel H.Adj] in
private lemma label_onto [Nontrivial V] [Nonempty W] (g : G.Connected) (C : G.Coloring (Fin 2))
    (D : H.Coloring (Fin 2)) :
    Function.Surjective (label G H C D) := by
  obtain ⟨w⟩ := ‹Nonempty W›; obtain ⟨x⟩ := g.nonempty; obtain ⟨y, e⟩ := neighbor g x
  have ne := C.valid e
  have two (i j t : Fin 2) (ne : i ≠ j) (b : Bool) : decide (i = t) = b ∨ decide (j = t) = b := by
    fin_cases i <;> fin_cases j <;> fin_cases t <;> cases b <;> first | exact (ne rfl).elim | decide
  intro b; rcases two _ _ (D w) ne b with l | l
  · exact ⟨(x, w), l⟩
  · exact ⟨(y, w), l⟩

/-- **Exactly two components of a product of connected bipartite graphs.** The quotient
by reachability is in bijection with the two agreement labels. Both classes are inhabited
because a factor edge has opposite colors at its ends.

Source: Weichsel, *The Kronecker product of graphs* (1962; not read; unverified); Brešar et al., [§3, Proposition 3.4(a), proof, p. 10](https://arxiv.org/pdf/1810.10198v1#page=10), for the bipartite obstruction. The bijection is proved here. -/
public noncomputable def componentEquiv [Nontrivial V] [Nontrivial W]
    (g : G.Connected) (h : H.Connected)
    (C : G.Coloring (Fin 2)) (D : H.Coloring (Fin 2)) : (graph G H).ConnectedComponent ≃ Bool := by
  let f := label G H C D
  let lift : (graph G H).ConnectedComponent → Bool := ConnectedComponent.lift f
    (fun x y p _ => (reachable_iff_label G H g h C D x y).mp ⟨p⟩)
  refine Equiv.ofBijective lift ⟨?_, ?_⟩
  · intro a b; induction a, b using ConnectedComponent.ind₂ with
    | h x y =>
      exact fun eq => ConnectedComponent.sound ((reachable_iff_label G H g h C D x y).mpr eq)
  · intro b; obtain ⟨x, e⟩ := label_onto G H g C D b; exact ⟨(graph G H).connectedComponentMk x, e⟩

/-- **Weichsel's connectivity criterion.** For simple graphs on nontrivial vertex sets,
the direct product is connected if and only if both factors are connected and at least
one factor is not bipartite. Projecting product walks proves necessity of factor
connectivity; synchronizing parities proves sufficiency.

Source: P. Weichsel, *The Kronecker product of graphs*, Proc. Amer. Math. Soc. 13 (1962), 47–52 (not read; unverified). Brešar et al., [*Exact Distance Graphs of Product Graphs*, §3, proof of Proposition 3.4(a), p. 10 and ref. 21](https://arxiv.org/pdf/1810.10198v1#page=10), explicitly recall the criterion. -/
public theorem connected_iff [Nontrivial V] [Nontrivial W] : (graph G H).Connected ↔
    G.Connected ∧ H.Connected ∧ (¬G.IsBipartite ∨ ¬H.IsBipartite) := by
  constructor
  · intro conn
    have g := conn.map (fstHom G H) Prod.fst_surjective
    have h := conn.map (sndHom G H) Prod.snd_surjective
    refine ⟨g, h, ?_⟩; by_contra! both
    obtain ⟨⟨C⟩, ⟨D⟩⟩ := both; have card := Nat.card_congr (componentEquiv G H g h C D)
    rw [card_connectedComponent_eq_one_iff.mpr conn, Nat.card_eq_fintype_card,
      Fintype.card_bool] at card; omega
  · rintro ⟨g, h, nb⟩; constructor; intro x y
    apply (reachable_iff G H x y (neighbor g _) (neighbor h _)).mpr
    rcases nb with nb | nb
    · obtain ⟨q⟩ := h x.2 y.2
      obtain ⟨p, l⟩ := both_parities g nb x.1 y.1 (Fin.ofNat 2 q.length); exact ⟨p, q, l⟩
    · obtain ⟨p⟩ := g x.1 y.1
      obtain ⟨q, l⟩ := both_parities h nb x.2 y.2 (Fin.ofNat 2 p.length); exact ⟨p, q, l.symm⟩

/-- **Component-count dichotomy.** With connected nontrivial factors there are exactly
two components if both factors are bipartite and one otherwise. The factors themselves
need not have finite vertex sets.

Source: Weichsel, *The Kronecker product of graphs* (1962; not read; unverified); Brešar et al., [§3, proof of Proposition 3.4(a), p. 10](https://arxiv.org/pdf/1810.10198v1#page=10), for connectivity; the two-class enumeration follows from the labeling. -/
public theorem component_count [Nontrivial V] [Nontrivial W] (g : G.Connected) (h : H.Connected) :
    (G.IsBipartite ∧ H.IsBipartite → Nat.card (graph G H).ConnectedComponent = 2) ∧
      ((¬G.IsBipartite ∨ ¬H.IsBipartite) → Nat.card (graph G H).ConnectedComponent = 1) := by
  constructor
  · rintro ⟨⟨C⟩, ⟨D⟩⟩; simpa using Nat.card_congr (componentEquiv G H g h C D)
  · intro nb; exact card_connectedComponent_eq_one_iff.mpr ((connected_iff G H).mpr ⟨g, h, nb⟩)

end Components

section Spectrum
variable [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- **Full length spectrum of one parity.** If the initial vertex has a neighbor, an
`n`-step walk exists exactly when the shortest walk of parity `n mod 2` is no longer than
`n`. A finite minimum is attained and every larger length of the same parity is attained.

Source: Brešar et al., [Lemma 2.1(iii), p. 4](https://arxiv.org/pdf/1810.10198v1#page=4), common walk lengths; the parity spectrum follows by two-edge backtracking. -/
public theorem length_spectrum (a b : V) (start : ∃ x, G.Adj a x) (n : ℕ) :
    (∃ p : G.Walk a b, p.length = n) ↔ parityDist G (Fin.ofNat 2 n) a b ≤ n := by
  constructor
  · rintro ⟨p, rfl⟩; exact min_le G _ p rfl
  · intro le; have finite := ne_top_of_le_ne_top (ENat.natCast_ne_top n) le
    obtain ⟨p, m, eq⟩ := parity_attained G a b _ finite; rw [← eq] at le
    exact pad G p start n (by exact_mod_cast le) m.symm

end Spectrum

section Counting
variable [DecidableEq V] [DecidableEq W] (G : SimpleGraph V) (H : SimpleGraph W)
variable [DecidableRel G.Adj] [DecidableRel H.Adj]
private lemma zip_fst {a b : V} (p : G.Walk a b) {c d : W} (q : H.Walk c d)
    (eq : p.length = q.length) :
    (zip p q eq).map (fstHom G H) = p := by
  induction p generalizing c d with
  | nil => cases q with | nil => rfl | cons e q => change 0 = q.length + 1 at eq; omega
  | cons e p ih => cases q with
    | nil => simp at eq
    | cons f q => simp only [zip, Walk.map_cons]; rw [ih]; rfl
private lemma zip_snd {a b : V} (p : G.Walk a b) {c d : W} (q : H.Walk c d)
    (eq : p.length = q.length) :
    (zip p q eq).map (sndHom G H) = q := by
  induction p generalizing c d with
  | nil => cases q with | nil => rfl | cons e q => change 0 = q.length + 1 at eq; omega
  | cons e p ih => cases q with
    | nil => simp at eq
    | cons f q => simp only [zip, Walk.map_cons]; rw [ih]; rfl
private lemma zip_maps {x y : V × W} (p : (graph G H).Walk x y) :
    zip (p.map (fstHom G H)) (p.map (sndHom G H)) (by simp) = p := by
  induction p with | nil => rfl | cons e p ih => simp only [Walk.map_cons, zip]; rw [ih]; rfl

/-- **Pairing walks of a fixed length.** Projection is a bijection, not just a test of
existence: two factor walks of the specified length determine each product step uniquely.

Source: Brešar et al., [§1 and §2, Lemma 2.1(iii), pp. 3–4](https://arxiv.org/pdf/1810.10198v1#page=4); the fixed-length bijection formalizes synchronous traversal. -/
public def walkEquiv (x y : V × W) (n : ℕ) : {p : (graph G H).Walk x y // p.length = n} ≃
    {p : G.Walk x.1 y.1 // p.length = n} × {q : H.Walk x.2 y.2 // q.length = n} where
  toFun p := (⟨p.val.map (fstHom G H), (Walk.length_map ..).trans p.prop⟩,
    ⟨p.val.map (sndHom G H), (Walk.length_map ..).trans p.prop⟩)
  invFun pq := ⟨zip pq.1.val pq.2.val (pq.1.prop.trans pq.2.prop.symm),
    (zip_len G H ..).trans pq.1.prop⟩
  left_inv p := Subtype.ext (zip_maps G H p.val)
  right_inv pq := Prod.ext (Subtype.ext (zip_fst G H pq.1.val pq.2.val _))
    (Subtype.ext (zip_snd G H ..))

/-- **Walk counts factor by length.** The number of product walks of length `n` is the
product of the two length-`n` counts, also when one of the counts is zero. At the first
feasible length this counts shortest walks in the product, without assuming their
projections are shortest in the individual factors.

Source: Brešar et al., [Lemma 2.1(iii), p. 4](https://arxiv.org/pdf/1810.10198v1#page=4); the count is derived from the fixed-length bijection. -/
public theorem count_length [Fintype V] [Fintype W] (x y : V × W) (n : ℕ) :
    ((graph G H).finsetWalkLength n x y).card = (G.finsetWalkLength n x.1 y.1).card *
      (H.finsetWalkLength n x.2 y.2).card := by
  rw [← card_set_walk_length_eq, ← card_set_walk_length_eq, ← card_set_walk_length_eq]
  simp_rw [← Nat.card_eq_fintype_card]
  exact (Nat.card_congr (walkEquiv G H x y n)).trans (Nat.card_prod ..)

end Counting

section Compute
variable [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- **Exact-length frontier.** Start with the singleton source and take the neighbors
of the previous frontier on every step. Old entries are not retained automatically: this
is a set of endpoints at exactly `n` steps, not a ball of radius `n`.

Source: Brešar et al., [Lemma 2.1(iii), p. 4](https://arxiv.org/pdf/1810.10198v1#page=4); this finite common-length computation is derived here. -/
@[expose] public def frontier (s : V) : ℕ → Finset V
  | 0 => {s}
  | n + 1 => let prev := frontier s n; univ.filter fun x => ∃ z ∈ prev, G.Adj x z

omit [DecidableEq V] in
/-- **Exact frontier semantics.** Frontier membership is equivalent to a genuine walk
of that length. In particular no vertex can stay in place merely because it appeared in
the preceding frontier.

Source: Brešar et al., [Lemma 2.1(iii), p. 4](https://arxiv.org/pdf/1810.10198v1#page=4); the invariant verifies the finite algorithm. -/
public theorem frontier_spec (s t : V) (n : ℕ) :
    t ∈ frontier G s n ↔ ∃ p : G.Walk s t, p.length = n := by
  have backward (m : ℕ) (x : V) : x ∈ frontier G s m ↔ ∃ p : G.Walk x s, p.length = m := by
    induction m generalizing x with
    | zero => simp [frontier]
    | succ m ih =>
      simp only [frontier, mem_filter, mem_univ, true_and]; constructor
      · rintro ⟨z, old, e⟩; obtain ⟨p, l⟩ := (ih z).mp old; exact ⟨p.cons e, by simp [l]⟩
      · rintro ⟨p, l⟩; cases p with
        | nil => simp at l
        | cons e p => exact ⟨_, (ih _).mpr ⟨p, Nat.succ.inj l⟩, e⟩
  rw [backward]; exact ⟨fun ⟨p, l⟩ => ⟨p.reverse, by simpa using l⟩,
    fun ⟨p, l⟩ => ⟨p.reverse, by simpa using l⟩⟩

/-- **Finite bound for a shortest parity walk.** A finite parity minimum is strictly less
than twice the number of vertices: it lifts to an ordinary shortest path in the two-sheet
graph, which cannot repeat a lifted vertex. No diameter bound for the original graph is
needed, and the original projected walk can revisit vertices.

Source: Brešar et al., [Lemma 2.1(iii), p. 4](https://arxiv.org/pdf/1810.10198v1#page=4); the bound is derived here using the single-edge factor. -/
public theorem parity_bound (s t : V) (k : Fin 2) (finite : parityDist G k s t ≠ ⊤) :
    ∃ p : G.Walk s t, p.length % 2 = k.val ∧ (p.length : ℕ∞) = parityDist G k s t
      ∧ p.length < 2 * Fintype.card V := by
  let L := graph G K₂
  have reach : L.Reachable (s, 0) (t, k) := reachable_of_edist_ne_top finite
  obtain ⟨r, l⟩ := reach.exists_walk_length_eq_dist
  have path := r.isPath_of_length_eq_dist l; have lt := path.length_lt_natCard
  rw [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin, mul_comm] at lt
  obtain ⟨⟨p, len⟩, m⟩ := (lift_spec G s t k r.length).mp ⟨r, rfl⟩
  exact ⟨p, len.symm ▸ m, by rw [len, l]; exact reach.coe_dist_eq_edist, len.trans_lt lt⟩

/-- **Compute a parity distance using only the factor.** Search exact frontiers up to
`2|V|−1`. Return `none` when that parity is unavailable; `some 0` is reserved for a
length-zero walk, so an unreachable pair is not confused with a vertex and itself.

Source: Brešar et al., [Lemma 2.1(iii), p. 4](https://arxiv.org/pdf/1810.10198v1#page=4); this bounded search is derived here. -/
@[expose] public def parityCode (k : Fin 2) (s t : V) : Option ℕ :=
  (List.range (2 * Fintype.card V)).find? fun n => decide (n % 2 = k.val ∧ t ∈ frontier G s n)

private def value : Option ℕ → ℕ∞ | none => ⊤ | some n => n

/-- **Correctness of parity search.** Interpreting `none` as infinity recovers the exact
extended parity distance. Both a successful result and the assertion of unreachability
are certified by the same finite bound.

Source: Brešar et al., [Lemma 2.1(iii), p. 4](https://arxiv.org/pdf/1810.10198v1#page=4); bounded-search correctness is derived here. -/
public theorem parityCode_spec (k : Fin 2) (s t : V) :
    (parityCode G k s t).elim (⊤ : ℕ∞) (fun n => (n : ℕ∞)) = parityDist G k s t := by
  by_cases top : parityDist G k s t = ⊤
  · have no : parityCode G k s t = none := by
      apply List.find?_eq_none.mpr; intro n _; simp only [decide_eq_true_eq]; rintro ⟨m, f⟩
      obtain ⟨p, l⟩ := (frontier_spec G s t n).mp f
      have le := min_le G k p (l.symm ▸ m); rw [top] at le
      exact ENat.natCast_ne_top _ (top_unique le)
    rw [no, top]; rfl
  · obtain ⟨p, m, l, lt⟩ := parity_bound G s t k top
    have found : parityCode G k s t = some p.length := by
      apply List.find?_range_eq_some.mpr
      refine ⟨decide_eq_true ⟨m, (frontier_spec G s t _).mpr ⟨p, rfl⟩⟩, List.mem_range.mpr lt, ?_⟩
      intro n small; simp only [Bool.not_eq_true', decide_eq_false_iff_not]; rintro ⟨m', f⟩
      obtain ⟨q, z⟩ := (frontier_spec G s t n).mp f
      have le := min_le G k q (z.symm ▸ m'); rw [← l, z] at le
      exact small.not_ge (by exact_mod_cast le)
    rw [found]; exact l

end Compute

/-- **Larger of two optional lengths.** `none` when either length is missing. -/
@[expose] public def later : Option ℕ → Option ℕ → Option ℕ
  | some i, some j => some (max i j)
  | _, _ => none
/-- **Smaller of two optional lengths.** A missing length is ignored. -/
@[expose] public def earlier : Option ℕ → Option ℕ → Option ℕ
  | none, b => b
  | some a, none => some a
  | some a, some b => some (min a b)
private lemma value_later (a b) : value (later a b) = max (value a) (value b) := by
  cases a <;> cases b <;> simp [later, value]; rfl
private lemma value_earlier (a b) : value (earlier a b) = min (value a) (value b) := by
  cases a <;> cases b <;> simp [earlier, value]; rfl
private lemma code_value [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : Fin 2) (s t : V) : value (parityCode G k s t) = parityDist G k s t := by
  have h := parityCode_spec G k s t; cases e : parityCode G k s t <;> rwa [e] at h

section Evaluate
variable [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (G : SimpleGraph V) (H : SimpleGraph W)
variable [DecidableRel G.Adj] [DecidableRel H.Adj]

/-- **Evaluate a product distance from the factors.** Test for isolated coordinates,
then combine the four bounded parity searches. A missing coordinate parity makes that
candidate unavailable, not zero. The algorithm need not search the product graph.

Source: Brešar et al., [Lemma 2.1(iii), p. 4](https://arxiv.org/pdf/1810.10198v1#page=4); this finite min–max evaluator is derived here. -/
@[expose] public def evaluate (x y : V × W) : Option ℕ :=
  if (∃ u, G.Adj x.1 u) ∧ (∃ v, H.Adj x.2 v) then
    let d (k : Fin 2) := later (parityCode G k x.1 y.1) (parityCode H k x.2 y.2)
    earlier (d 0) (d 1)
  else if x = y then some 0 else none

/-- **End-to-end correctness of the product evaluator.** Map a missing result to
infinity. The answer then equals the actual product metric for arbitrary finite simple
graphs, including disconnected factors and isolated starting vertices.

Source: Brešar et al., [Lemma 2.1(iii), p. 4](https://arxiv.org/pdf/1810.10198v1#page=4); implementation correctness is derived here. -/
public theorem evaluate_spec (x y : V × W) :
    (evaluate G H x y).elim (⊤ : ℕ∞) (fun n => (n : ℕ∞)) = (graph G H).edist x y := by
  suffices h : value (evaluate G H x y) = _ by cases e : evaluate G H x y <;> rwa [e] at h
  unfold evaluate; split_ifs with has eq
  · simp only [value_earlier, value_later, code_value, distance G H x y has.1 has.2]
  · subst y; exact edist_self.symm
  · have iso : (∀ u, ¬ G.Adj x.1 u) ∨ ∀ v, ¬ H.Adj x.2 v := by
      by_cases left : ∃ u, G.Adj x.1 u
      · exact Or.inr (fun v e => has ⟨left, v, e⟩)
      · exact Or.inl (fun u e => left ⟨u, e⟩)
    rw [isolated_distance G H x y iso, ite_eq_right eq]; rfl

/-- **Certifying an unreachable pair.** Returning `none` is equivalent to nonexistence
of *any* walk between the two product vertices.

Source: Brešar et al., [§2, Lemma 2.1(iii), p. 4](https://arxiv.org/pdf/1810.10198v1#page=4). -/
public theorem none_iff (x y : V × W) : evaluate G H x y = none ↔ ¬(graph G H).Reachable x y := by
  rw [← edist_ne_top_iff_reachable, not_not, ← evaluate_spec]; cases e : evaluate G H x y <;> simp

end Evaluate

/-- **Exact-length walk search.** Search the given vertex list for a walk of length exactly `n`
from `x` to `y`. -/
@[expose] public def routeAt [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (xs : List V) (y : V) :
    (n : ℕ) → (x : V) → Option {p : G.Walk x y // p.length = n}
  | 0, x => if eq : x = y then some ⟨Walk.nil.copy rfl eq, by simp⟩ else none
  | n + 1, x => xs.findSome? fun z => if e : G.Adj x z then
      (routeAt G xs y n z).map fun p =>
        (⟨p.val.cons e, by simp [p.prop]⟩ : {p : G.Walk x y // p.length = n + 1})
    else none

private lemma route_exists [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (xs : List V)
    (full : ∀ x, x ∈ xs) {x y : V} (p : G.Walk x y) : (routeAt G xs y p.length x).isSome := by
  induction p with
  | nil => simp [routeAt]
  | @cons u v w e p ih =>
    simp only [Walk.length_cons, routeAt, List.isSome_findSome?, List.any_eq_true]
    exact ⟨v, full v, by simpa [e] using ih⟩

section Witness
variable [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (G : SimpleGraph V) (H : SimpleGraph W)
variable [DecidableRel G.Adj] [DecidableRel H.Adj]

/-- **Constructing a certified shortest product walk.** First compute the optimal common
length using only the two factors. Find walks of that exact length in each coordinate
using the supplied vertex orders and zip them to an actual Mathlib walk. Coordinate
walks may backtrack, but a returned product walk is itself shortest.

Source: Brešar et al., [Lemma 2.1(iii), p. 4](https://arxiv.org/pdf/1810.10198v1#page=4); the finite witness construction is derived here. -/
@[expose] public def shortest (xs : List V) (ys : List W) (x y : V × W) :
    Option ((graph G H).Walk x y) :=
  match evaluate G H x y with
  | none => none
  | some n => match routeAt G xs y.1 n x.1, routeAt H ys y.2 n x.2 with
    | some p, some q => some (zip p.val q.val (p.prop.trans q.prop.symm))
    | _, _ => none

/-- **Exact output length and completeness of witness construction.** A full enumeration
in each factor suffices. The walk search returns a walk whose length is precisely the
evaluator's answer, and returns no witness exactly for disconnected pairs.

Source: Brešar et al., [Lemma 2.1(iii), p. 4](https://arxiv.org/pdf/1810.10198v1#page=4); witness correctness is derived here. -/
public theorem shortest_spec (xs : List V) (ys : List W) (full : ∀ v, v ∈ xs) (all : ∀ w, w ∈ ys)
    (x y : V × W) : (shortest G H xs ys x y).map Walk.length = evaluate G H x y := by
  cases code : evaluate G H x y with
  | none => simp [shortest, code]
  | some n =>
    have e := evaluate_spec G H x y; rw [code] at e
    obtain ⟨r, len⟩ := exists_walk_of_edist_eq_coe e.symm
    obtain ⟨⟨p, pl⟩, q, ql⟩ := (exact_length G H x y n).mp ⟨r, len⟩
    have pf := route_exists G xs full p; rw [pl] at pf
    have qf := route_exists H ys all q; rw [ql] at qf
    obtain ⟨P, hp⟩ := Option.isSome_iff_exists.mp pf
    obtain ⟨Q, hq⟩ := Option.isSome_iff_exists.mp qf
    simp [shortest, code, hp, hq, zip_len, P.prop]

/-- **Returned witnesses are simple paths.** No lifted shortest walk repeats a product
vertex, even when its projection revisits vertices in the same factor.

Source: Brešar et al., [§2, Lemma 2.1(iii), p. 4](https://arxiv.org/pdf/1810.10198v1#page=4); the path certificate uses minimality in the product, not in each projection. -/
public theorem shortest_isPath (xs : List V) (ys : List W) (full : ∀ v, v ∈ xs) (all : ∀ w, w ∈ ys)
    {x y : V × W} {p : (graph G H).Walk x y} (got : shortest G H xs ys x y = some p) :
    p.IsPath ∧ p.length = (graph G H).dist x y := by
  have code := shortest_spec G H xs ys full all x y; rw [got, Option.map_some] at code
  have e := evaluate_spec G H x y; rw [← code] at e
  have reach : (graph G H).Reachable x y := ⟨p⟩
  have len : p.length = (graph G H).dist x y :=
    Nat.cast_injective (R := ℕ∞) (e.trans reach.coe_dist_eq_edist.symm)
  exact ⟨p.isPath_of_length_eq_dist len, len⟩

end Witness
end SimpleGraph.DirectProduct
