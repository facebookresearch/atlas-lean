/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Mathlib.Combinatorics.SimpleGraph.Walk.Counting
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import MathlibExt.Combinatorics.SimpleGraph.SignedCycleBalance

/-!
# Godsil's inverse of a matched tree

An alternating path contributing to the inverse begins and ends with an edge of the perfect
matching. At a fixed target, summing the proposed column over the neighbors of a vertex gives
one at the target and zero elsewhere. A vertex sign switch then removes all negative entries.
-/
namespace SimpleGraph.MatchedTreeInverse
open Finset Matrix
variable {V : Type*} {T : SimpleGraph V}

/-- **Alternating matching flags with a prescribed first edge.** `true` marks a matching
edge. Test that consecutive flags alternate with the given starting flag and that the last
edge is matched. The empty list is accepted only when an unmatched edge would come next.

Source: K. Guo, [*Partially ordering the class of invertible trees*, §2, p. 3](https://arxiv.org/pdf/1803.07181v1#page=3), the alternating paths used in the inverse formula. -/
@[expose] public def accepts : Bool → List Bool → Bool
  | b, [] => !b
  | b, e :: l => (e == b) && accepts (!b) l

/-- **Matching flags on a walk.** Read the given subgraph along the ordered edges of the
walk. In particular the order is that of the path itself, not a global ordering of vertices.

Source: Guo, [§2, pp. 3–4](https://arxiv.org/pdf/1803.07181v1#page=3), matching-alternating paths. -/
@[expose] public def flags (M : T.Subgraph) [DecidableRel M.Adj] {a b : V} (p : T.Walk a b) :
    List Bool := p.darts.map (fun d => decide (M.Adj d.fst d.snd))

/-- **Signed weight of a matching-alternating path.** Give weight zero unless the path starts
and ends matched and alternates in between. For an accepted path of `2j+1` edges the weight
is `(-1)^j`; in particular a single matching edge has weight one and a trivial walk has zero.

Source: Guo, [Theorem 3.1, p. 4](https://arxiv.org/pdf/1803.07181v1#page=4), counting edges rather than vertices for the sign. -/
@[expose] public def weight (M : T.Subgraph) [DecidableRel M.Adj] {a b : V} (p : T.Walk a b) :
    ℤ := if accepts true (flags M p) then (-1 : ℤ) ^ (p.length/2) else 0
-- Evaluate a suffix starting in either state. Only the unmatched transition negates it.

private def value : Bool → List Bool → ℤ
  | true, [] => 0
  | false, [] => 1
  | true, e :: l => if e then value false l else 0
  | false, e :: l => if e then 0 else -value true l

private lemma flags_len (M : T.Subgraph) [DecidableRel M.Adj] {a b : V} (p : T.Walk a b) :
    (flags M p).length = p.length := by
  simp [flags]

private lemma flags_cons (M : T.Subgraph) [DecidableRel M.Adj] {a b c : V} (h : T.Adj a b) (p :
    T.Walk b c) : flags M (p.cons h) = decide (M.Adj a b) :: flags M p := rfl

private lemma parity (l : List Bool) (b : Bool) (h : accepts b l = true) :
    l.length % 2 = if b then 1 else 0 := by
  induction l generalizing b with
  | nil => cases b <;> simp_all [accepts]
  | cons e l ih =>
    cases b <;> cases e
    · have tail : accepts true l = true := by simpa [accepts] using h
      have k : l.length % 2 = 1 := ih true tail
      simp only [List.length_cons, Bool.false_eq_true, ite_false]; omega
    · simp [accepts] at h
    · simp [accepts] at h
    · have tail : accepts false l = true := by simpa [accepts] using h
      have k : l.length % 2 = 0 := ih false tail
      simp only [List.length_cons, ite_true]; omega

private lemma value_eq (b : Bool) (l : List Bool) : value b l = if accepts b l then (-1 : ℤ) ^
    (l.length/2) else 0 := by
  induction l generalizing b with
  | nil => cases b <;> simp [value, accepts]
  | cons e l ih =>
    cases b <;> cases e <;> simp [value, accepts, ih]
    · by_cases h : accepts true l = true
      · have o := parity l true h; have k : (l.length + 1)/2 = l.length/2 + 1 := by simp at o; omega
        simp [h, k, pow_succ]
      · simp [h]
    · by_cases h : accepts false l = true
      · have ev := parity l false h; have k : (l.length + 1)/2 = l.length/2 := by simp at ev; omega
        simp [h, k]
      · simp [h]

private lemma weight_val (M : T.Subgraph) [DecidableRel M.Adj] {a b : V} (p : T.Walk a b) :
    weight M p = value true (flags M p) := by
  simp [weight, value_eq, flags_len]

/-- **Enumerate simple routes up to an edge bound.** These are lists of original vertex
labels, in traversal order. Prepending a neighbor is allowed only if it is a new vertex.
At length zero the sole route from a vertex to itself is its singleton list.

Source: Guo, [§2, p. 3](https://arxiv.org/pdf/1803.07181v1#page=3); finite path search for evaluating the inverse formula. -/
@[expose] public def routes [Fintype V] [DecidableEq V] (T :
    SimpleGraph V) [DecidableRel T.Adj] : ℕ → V → V → Finset (List V)
  | 0, a, b => if a = b then {[a]} else ∅
  | n + 1, a, b => (if a = b then {[a]} else ∅) ∪ (T.neighborFinset a).biUnion (fun w =>
    ((routes T n w b).filter (fun l => a ∉ l)).image (fun l => a :: l))

/-- **The route search lists exactly the paths.** Membership is witnessed by a Mathlib
simple path with the specified endpoints, support in that order, and at most the allowed
number of edges. This fact does not require the input graph to be a tree.

Source: Guo, [§2, p. 3](https://arxiv.org/pdf/1803.07181v1#page=3); correctness of the finite route enumeration. -/
public theorem mem_routes_iff [Fintype V] [DecidableEq V] (T :
    SimpleGraph V) [DecidableRel T.Adj] (n : ℕ) (a b : V) (l : List V) : l ∈ routes T n a b ↔
      ∃ p : T.Walk a b, p.IsPath ∧ p.length ≤ n ∧ p.support = l := by
  induction n generalizing a l with
  | zero =>
    rw [routes]; constructor
    · split_ifs with h
      · subst b; intro m; exact ⟨.nil, Walk.IsPath.nil, le_rfl, (mem_singleton.mp m).symm⟩
      · simp
    · rintro ⟨p, hp, le, rfl⟩; cases p with
      | nil => simp
      | cons e p => simp at le
  | succ n ih =>
    rw [routes, mem_union]; constructor
    · rintro (start | extn)
      · split_ifs at start with h
        · subst b; exact ⟨.nil, Walk.IsPath.nil, Nat.zero_le _, (mem_singleton.mp start).symm⟩
        · simp at start
      · obtain ⟨w, mw, hit⟩ := mem_biUnion.mp extn; obtain ⟨t, mt, rfl⟩ := mem_image.mp hit
        obtain ⟨p, hp, le, rfl⟩ := (ih w t).mp (mem_filter.mp mt).1
        let e := (T.mem_neighborFinset ..).mp mw
        exact ⟨p.cons e, hp.cons (mem_filter.mp mt).2, Nat.succ_le_succ le, rfl⟩
    · rintro ⟨p, hp, le, rfl⟩; cases p with
      | nil => exact Or.inl (by simp)
      | @cons a w b e p =>
        obtain ⟨simple, fresh⟩ := (Walk.cons_isPath_iff ..).mp hp
        exact Or.inr (mem_biUnion.mpr ⟨w, (T.mem_neighborFinset ..).mpr e, mem_image.mpr
          ⟨p.support, mem_filter.mpr ⟨(ih w p.support).mpr ⟨p, simple, Nat.le_of_succ_le_succ le,
            rfl⟩, fresh⟩, rfl⟩⟩)

/-- **Matching word of a vertex sequence.** Mark each consecutive pair that belongs to
the matching subgraph. On the support list of a walk this gives its ordered edge flags.

Source: Guo, [§2, p. 3](https://arxiv.org/pdf/1803.07181v1#page=3), matching status of consecutive path edges. -/
@[expose] public def routeFlags (M : T.Subgraph) [DecidableRel M.Adj] : List V → List Bool
  | [] => []
  | [_] => []
  | a :: b :: l => decide (M.Adj a b) :: routeFlags M (b :: l)

private lemma route_flags (M : T.Subgraph) [DecidableRel M.Adj] {a b : V} (p : T.Walk a b) :
    routeFlags M p.support = flags M p := by
  induction p with
  | nil => rfl
  | cons e p ih => rw [flags_cons, ← ih]; cases p <;> rfl

/-- **Path matrix on the original vertex labels.** Sum the signed path weights between each
ordered pair of vertices. In a tree exactly one simple path is present in each sum. This
finite definition can also be evaluated without constructing a matrix inverse.

Source: Guo, [Theorem 3.1, p. 4](https://arxiv.org/pdf/1803.07181v1#page=4), the tree path formula. -/
@[expose] public def pathMatrix [Fintype V] [DecidableEq V] [DecidableRel T.Adj] (M :
    T.Subgraph) [DecidableRel M.Adj] : Matrix V V ℤ :=
      Matrix.of fun a b => ∑ l ∈ routes T (Fintype.card V) a b, if accepts true
        (routeFlags M l) then (-1 : ℤ) ^ ((l.length - 1)/2) else 0

private lemma entry [Fintype V] [DecidableEq V] [DecidableRel T.Adj] {M :
    T.Subgraph} [DecidableRel M.Adj] (tree : T.IsTree) {a b : V} (p : T.Walk a b)
      (hp : p.IsPath) : pathMatrix M a b = value true (flags M p) := by
  have eq : routes T (Fintype.card V) a b = {p.support} := by
    ext l; rw [mem_routes_iff, mem_singleton]; constructor
    · rintro ⟨q, hq, _, rfl⟩
      have same := tree.isAcyclic.subsingleton_path a b |>.elim (⟨q, hq⟩ : T.Path a b) ⟨p, hp⟩
      exact congrArg (fun w : T.Path a b => w.val.support) same
    · rintro rfl; exact ⟨p, hp, hp.length_lt.le, rfl⟩
  unfold pathMatrix
  simp only [Matrix.of_apply, eq, sum_singleton, route_flags, Walk.length_support,
    Nat.add_sub_cancel, value_eq, flags_len]

private noncomputable def mate {M : T.Subgraph} (pm : M.IsPerfectMatching) (x : V) : V :=
    (Subgraph.isPerfectMatching_iff.mp pm x).choose

private lemma mated {M : T.Subgraph} (pm : M.IsPerfectMatching) (x : V) : M.Adj x (mate pm x) :=
    (Subgraph.isPerfectMatching_iff.mp pm x).choose_spec.1

private lemma mate_iff {M : T.Subgraph} (pm : M.IsPerfectMatching) {x y : V} :
    M.Adj x y ↔ y = mate pm x := ⟨fun h => pm.1.eq_of_adj_left h (mated pm x),
      fun eq => eq ▸ mated pm x⟩

private lemma mate_inv {M : T.Subgraph} (pm : M.IsPerfectMatching) (x : V) : mate pm
    (mate pm x) = x := ((mate_iff pm).mp (mated pm x).symm).symm

section Inverse
variable [Fintype V] [DecidableEq V] [DecidableRel T.Adj] {M : T.Subgraph} [DecidableRel M.Adj]

private lemma child (tree : T.IsTree) {a b t w : V} (e : T.Adj a b) (p : T.Walk b t) (hp :
    (p.cons e).IsPath) (aw : T.Adj a w) (other : w ≠ b) : pathMatrix M w t =
      if M.Adj a w then value false (flags M (p.cons e)) else 0 := by
  have fresh : w ∉ (p.cons e).support := by
    intro mem; apply other
    simpa only [Walk.snd_cons] using tree.isAcyclic.eq_snd_of_adj_start hp aw mem
  rw [entry tree ((p.cons e).cons aw.symm) (hp.cons fresh), flags_cons]; by_cases m : M.Adj a w
  · simp [value, m, m.symm]
  · simp [value, m, show ¬M.Adj w a from fun h => m h.symm]

omit [Fintype V] [DecidableEq V] [DecidableRel T.Adj] in
private lemma blocked {a b t : V} (e : T.Adj a b) (p : T.Walk b t) (hp : (p.cons e).IsPath) (pm :
    M.IsPerfectMatching) (m : M.Adj a b) : value true (flags M p) = 0 := by
  cases p with
  | nil => rfl
  | @cons b c t f q =>
    have ac : a ≠ c := by
      rintro rfl
      exact ((Walk.cons_isPath_iff ..).mp hp).2 (List.mem_cons_of_mem _ q.start_mem_support)
    have miss : ¬M.Adj b c := fun h => ac (pm.1.eq_of_adj_left m.symm h)
    simp [flags_cons, value, miss]

private lemma row_cons (tree : T.IsTree) (pm : M.IsPerfectMatching) {a b t : V} (e : T.Adj a b)
    (p : T.Walk b t) (hp : (p.cons e).IsPath) : (∑ w ∈ T.neighborFinset a, pathMatrix M w t) =
      0 := by
  classical
  have mb : b ∈ T.neighborFinset a := (T.mem_neighborFinset ..).mpr e
  let U := (T.neighborFinset a).erase b; let d := value false (flags M (p.cons e))
  -- Separate the next vertex of the path. Among all other neighbors only the mate
  -- can start an accepted path. Its contribution cancels the next-vertex term.
  have split : (∑ w ∈ T.neighborFinset a, pathMatrix M w t) = (∑ w ∈ U, if w =
    mate pm a then d else 0) + value true (flags M p) := by
    rw [← sum_erase_add _ _ mb, entry tree p ((Walk.cons_isPath_iff ..).mp hp).1]
    congr 1; apply sum_congr rfl; intro w mw
    refine (child tree e p hp ((T.mem_neighborFinset ..).mp (mem_of_mem_erase mw))
      (ne_of_mem_erase mw)).trans ?_
    by_cases h : M.Adj a w
    · simp only [ite_eq_left h, ite_eq_left ((mate_iff pm).mp h), d]
    · simp only [ite_eq_right h, ite_eq_right (mt (mate_iff pm).mpr h)]
  rw [split]; by_cases m : M.Adj a b
  · have zero := blocked e p hp pm m
    have no : mate pm a ∉ U := by rw [← (mate_iff pm).mp m]; exact notMem_erase b _
    simp [zero, no]
  · have yes : mate pm a ∈ U := mem_erase.mpr ⟨fun eq => m ((mate_iff pm).mpr eq.symm),
      (T.mem_neighborFinset ..).mpr (M.adj_sub (mated pm a))⟩
    simp [yes, d, flags_cons, value, m]

private lemma row (tree : T.IsTree) (pm : M.IsPerfectMatching) (a t : V) :
    (∑ w ∈ T.neighborFinset a, pathMatrix M w t) = if a = t then 1 else 0 := by
  classical
  obtain ⟨p, hp, _⟩ := tree.existsUnique_path a t; cases p with
  | nil =>
    simp only [ite_true]
    have eq (w : V) (mw : w ∈ T.neighborFinset a) : pathMatrix M w a = if w =
      mate pm a then 1 else 0 := by
      have e := (T.mem_neighborFinset ..).mp mw
      rw [entry tree e.symm.toWalk (Walk.IsPath.of_adj _)]
      change value true (decide (M.Adj w a) :: []) = _; by_cases m : M.Adj a w
      · simp only [decide_eq_true m.symm, value, ite_true, ite_eq_left ((mate_iff pm).mp m)]
      · have no : ¬M.Adj w a := fun h => m h.symm
        simp only [decide_eq_false no, value, Bool.false_eq_true, ite_false, ite_eq_right (mt
          (mate_iff pm).mpr m)]
    rw [sum_congr rfl eq]; simp [(T.mem_neighborFinset ..).mpr (M.adj_sub (mated pm a))]
  | @cons a b t e p =>
    have ne : a ≠ t := fun eq => ((Walk.cons_isPath_iff ..).mp hp).2 (eq ▸ p.end_mem_support)
    rw [ite_eq_right ne]; exact row_cons tree pm e p hp

/-- **The path matrix is a right inverse over the integers.** Let the finite tree have a
perfect matching. In each column the sum over the neighbors of a vertex vanishes except
at that column's vertex, where its matched neighbor contributes one. Thus the ordinary
integer adjacency matrix of the matched tree is unimodular.

Source: Guo, [Theorem 3.1, p. 4](https://arxiv.org/pdf/1803.07181v1#page=4); direct verification by paths. -/
public theorem mul_pathMatrix (tree : T.IsTree) (pm : M.IsPerfectMatching) :
    T.adjMatrix ℤ * pathMatrix M = 1 := by
  ext a t; rw [adjMatrix_mul_apply, Matrix.one_apply]; exact row tree pm a t

/-- **Godsil's inverse adjacency formula.** For every simple path between the given
vertices, the actual integer matrix inverse has precisely its signed alternating weight.
The tree supplies a unique such path for every pair, including the empty diagonal path.

Source: Guo, [Theorem 3.1, p. 4](https://arxiv.org/pdf/1803.07181v1#page=4), the entries of the inverse of a matched tree. -/
public theorem inverse_entry (tree : T.IsTree) (pm : M.IsPerfectMatching) {a b : V} (p :
    T.Walk a b) (hp : p.IsPath) : (T.adjMatrix ℤ)⁻¹ a b =
      if accepts true (flags M p) then (-1 : ℤ) ^ (p.length/2) else 0 := by
  rw [Matrix.inv_eq_right_inv (mul_pathMatrix tree pm), entry tree p hp, ← weight_val]; rfl

end Inverse

section Switch
variable [Fintype V] [DecidableEq V] [DecidableRel T.Adj] {M : T.Subgraph} [DecidableRel M.Adj]

/-- **The matched-tree inverse over a commutative ring.** For a finite tree with a
perfect matching, map the integer path weights into the coefficient ring. This gives
the inverse of the ordinary adjacency matrix over that ring, including over the reals
or rationals. An arbitrary matching does not suffice.

Source: Guo, [Theorem 3.1, p. 4](https://arxiv.org/pdf/1803.07181v1#page=4); change of coefficients from the integral inverse identity. -/
public theorem inverse_over (R : Type*) [CommRing R] (tree : T.IsTree) (pm :
    M.IsPerfectMatching) : (T.adjMatrix R)⁻¹ = (pathMatrix M).map (Int.castRingHom R) := by
  apply Matrix.inv_eq_right_inv
  let h : Matrix V V ℤ →+* Matrix V V R := (Int.castRingHom R).mapMatrix
  have mapped := congrArg h (mul_pathMatrix tree pm)
  rw [map_mul, map_one] at mapped
  have eq : h (T.adjMatrix ℤ) = T.adjMatrix R := by
    ext x y; change ((T.adjMatrix ℤ x y : ℤ) : R) = _; simp [adjMatrix_apply]
  rw [eq] at mapped; exact mapped

/-- **The underlying inverse graph.** Two distinct labels are joined when the computed
path-matrix entry in either direction is nonzero. For a matched tree both directions agree,
and the diagonal entries vanish.

Source: Guo, [§3, p. 5](https://arxiv.org/pdf/1803.07181v1#page=5), the underlying graph of the signed inverse adjacency matrix. -/
@[expose] public def inverseGraph (M : T.Subgraph) [DecidableRel M.Adj] : SimpleGraph V :=
    fromRel fun a b => pathMatrix M a b ≠ 0

/-- **Decidable adjacency of the inverse graph.** The finite path calculation suffices to
test adjacency on the original vertex labels, without numerical inversion.

Source: Guo, [Theorem 3.1 and §3, pp. 4–5](https://arxiv.org/pdf/1803.07181v1#page=4), nonzero inverse entries. -/
public instance inverseGraphDecidable (M : T.Subgraph) [DecidableRel M.Adj] : DecidableRel
    (inverseGraph M).Adj := fun x y => inferInstanceAs (Decidable (x ≠ y ∧
      (pathMatrix M x y ≠ 0 ∨ pathMatrix M y x ≠ 0)))

private lemma path_sym (tree : T.IsTree) (pm : M.IsPerfectMatching) (a b : V) :
    pathMatrix M a b = pathMatrix M b a := by
  have eq := Matrix.inv_eq_right_inv (mul_pathMatrix tree pm)
  have sym : (pathMatrix M)ᵀ = pathMatrix M := by
    rw [← eq, Matrix.transpose_nonsing_inv, transpose_adjMatrix]
  exact congrArg (fun A : Matrix V V ℤ => A b a) sym

private lemma diag_zero (tree : T.IsTree) (M : T.Subgraph) [DecidableRel M.Adj] (a : V) :
    pathMatrix M a a = 0 := entry tree Walk.nil Walk.IsPath.nil

private lemma graph_iff (tree : T.IsTree) (pm : M.IsPerfectMatching) {a b : V} :
    (inverseGraph M).Adj a b ↔ pathMatrix M a b ≠ 0 := by
  rw [inverseGraph, fromRel_adj, path_sym tree pm b a]
  simp only [or_self, and_iff_right_iff_imp]; intro non eq; subst b; exact non (diag_zero tree M a)

/-- **Recognizing inverse edges on the original labels.** Distinctness and orientation do
not have to be checked separately: the simple path contributes an edge exactly when it
starts and ends in the matching and alternates. A pair of nonneighbors may become adjacent.

Source: Guo, [Theorem 3.1, pp. 4–5](https://arxiv.org/pdf/1803.07181v1#page=4), support of the inverse. -/
public theorem inverseGraph_adj_iff (tree : T.IsTree) (pm : M.IsPerfectMatching) {a b : V} (p :
    T.Walk a b) (hp : p.IsPath) : (inverseGraph M).Adj a b ↔ accepts true (flags M p) = true := by
  rw [graph_iff tree pm, entry tree p hp, value_eq]; split_ifs <;> simp_all

omit [Fintype V] [DecidableEq V] [DecidableRel T.Adj] in
private lemma signing (tree : T.IsTree) (M : T.Subgraph) [DecidableRel M.Adj] : ∃ s : V → ℤ,
    (∀ v, s v = 1 ∨ s v = -1) ∧ ∀ {u v}, T.Adj u v → s u = if M.Adj u v then s v else -s v := by
  classical
  -- Harary balance is automatic on a tree, even with arbitrary edge signs.
  let σ (xy : Sym2 V) := decide (xy ∉ M.edgeSet)
  obtain ⟨side, h⟩ := (exists_side_iff_forall_isCycle_even (G :=
    T) σ).mpr (fun v c cyc => (tree.isAcyclic c cyc).elim)
  let s (v : V) : ℤ := if side v then -1 else 1
  refine ⟨s, fun v => by cases e : side v <;> simp [s, e], ?_⟩
  intro u v e; have eq := h e; unfold σ at eq; simp only [Subgraph.mem_edgeSet] at eq
  cases su : side u <;> cases sv : side v <;> by_cases uv : M.Adj u v <;> simp_all [s]

omit [Fintype V] [DecidableEq V] [DecidableRel T.Adj] in
private lemma sign_value (M : T.Subgraph) [DecidableRel M.Adj] (s : V → ℤ) (unit :
    ∀ v, s v = 1 ∨ s v = -1) (step : ∀ {u v}, T.Adj u v → s u =
      if M.Adj u v then s v else -s v) {a b : V} (p : T.Walk a b) (first : Bool) : value first
        (flags M p) = if accepts first (flags M p) then s a * s b else 0 := by
  induction p generalizing first with
  | @nil a => cases first <;> rcases unit a with h | h <;> simp [flags, value, accepts, h]
  | @cons a b c e p ih =>
    rw [flags_cons]; have st := step e
    by_cases m : M.Adj a b <;> cases first <;> simp [m] at st <;> simp [m, value, accepts, ih, st,
      neg_ite]

/-- **Switching to a simple adjacency matrix.** A single diagonal matrix with entries
`±1` conjugates the inverse to the ordinary adjacency matrix of the inverse graph. It uses
equal signs across matched edges and opposite signs across the other tree edges, so the
choice does not depend on the pair of vertices being tested.

Source: Guo, [Lemma 3.5 and Theorem 3.6, pp. 6–7](https://arxiv.org/pdf/1803.07181v1#page=6), switching equivalence of the signed inverse graph. -/
public theorem switching (tree : T.IsTree) (pm : M.IsPerfectMatching) : ∃ s : V → ℤ,
    (∀ v, s v = 1 ∨ s v = -1) ∧ (∀ {u v}, T.Adj u v → s u = if M.Adj u v then s v else -s v) ∧
      diagonal s * (T.adjMatrix ℤ)⁻¹ * diagonal s = (inverseGraph M).adjMatrix ℤ := by
  classical
  obtain ⟨s, units, step⟩ := signing tree M
  refine ⟨s, units, step, ?_⟩; ext a b; obtain ⟨p, hp, _⟩ := tree.existsUnique_path a b
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.inv_eq_right_inv (mul_pathMatrix tree pm),
    entry tree p hp, sign_value M s units step, adjMatrix_apply]
  by_cases h : accepts true (flags M p) = true
  · have edge := (inverseGraph_adj_iff tree pm p hp).mpr h
    simp only [ite_eq_left h, ite_eq_left edge]
    rcases units a with aa | aa <;> rcases units b with bb | bb <;> rw [aa, bb] <;> decide
  · have no := mt (inverseGraph_adj_iff tree pm p hp).mp h; simp [h, no]

/-- **Matched-pair permutation.** Exchange the two ends of every matched edge. Since the
matching is perfect this is an involutive permutation of all vertices, including vertices
incident with many other tree edges.

Source: Guo, [§3, p. 5](https://arxiv.org/pdf/1803.07181v1#page=5), the permutation exchanging matched partners. -/
public noncomputable def partner {M : T.Subgraph} (pm : M.IsPerfectMatching) : Equiv.Perm V :=
    ⟨mate pm, mate pm, mate_inv pm, mate_inv pm⟩

omit [Fintype V] [DecidableEq V] [DecidableRel T.Adj] in
/-- **Recognition of matched partners.** The partner of `a` is the unique vertex joined
to it in the matching, independently of an orientation or a choice of bipartition.

Source: Guo, [§3, p. 5](https://arxiv.org/pdf/1803.07181v1#page=5), the matched-pair permutation. -/
public theorem adj_iff_partner {M : T.Subgraph} (pm : M.IsPerfectMatching) (a b : V) :
    M.Adj a b ↔ b = partner pm a := mate_iff pm

/-- **Perfect matching as seen by the inverse.** Across an original edge the inverse has
entry one on a matched edge, zero on an unmatched edge. Thus the matching can be read off
from the inverse together with the input edges.

Source: Guo, [Lemma 2.3 and Theorem 3.1, pp. 3–4](https://arxiv.org/pdf/1803.07181v1#page=4), one-edge specialization. -/
public theorem on_edge (tree : T.IsTree) (pm : M.IsPerfectMatching) {u v : V} (e : T.Adj u v) :
    (T.adjMatrix ℤ)⁻¹ u v = if M.Adj u v then 1 else 0 := by
  rw [inverse_entry tree pm e.toWalk (Walk.IsPath.of_adj _)]
  by_cases h : M.Adj u v <;> simp [Adj.toWalk, flags, accepts, h]

/-- **Signed spanning copy of the original tree.** Relabel an input edge by swapping
both endpoints with their matched partners. Its inverse entry is positive one for a
matched edge and negative one otherwise. The relabeling matters: an original unmatched
edge itself has zero inverse entry.

Source: Guo, [Lemma 3.3, p. 5](https://arxiv.org/pdf/1803.07181v1#page=5), the signed spanning tree inside the inverse graph. -/
public theorem partner_entry (tree : T.IsTree) (pm : M.IsPerfectMatching) {u v : V} (uv :
    T.Adj u v) : (T.adjMatrix ℤ)⁻¹ (partner pm u) (partner pm v) = if M.Adj u v then 1 else -1 :=
      by
  change (T.adjMatrix ℤ)⁻¹ (mate pm u) (mate pm v) = _; by_cases hit : M.Adj u v
  · rw [← (mate_iff pm).mp hit, ← (mate_iff pm).mp hit.symm, on_edge tree pm uv.symm,
      ite_eq_left hit.symm, ite_eq_left hit]
  · let a := mate pm u
    let b := mate pm v; have au : M.Adj a u := (mated pm u).symm; have vb : M.Adj v b := mated pm v
    have av : a ≠ v := fun h => hit ((mate_iff pm).mpr h.symm)
    have ub : u ≠ b := fun h => hit ((mate_iff pm).mpr h).symm
    have ab : a ≠ b := fun h => uv.ne (by simpa [a, b, mate_inv] using congrArg (mate pm) h)
    let p := ((M.adj_sub vb).toWalk.cons uv).cons (M.adj_sub au)
    have path : p.IsPath := by
      apply Walk.IsPath.mk'; change [a, u, v, b].Nodup; simp [au.ne, uv.ne, vb.ne, ab, av, ub]
    rw [inverse_entry tree pm p path, ite_eq_right hit]
    simp [p, Adj.toWalk, flags, accepts, au, vb, hit]

/-- **The inverse graph contains a spanning copy of the tree.** The vertex map giving the
copy is the partner permutation, so it is onto the original labels. Containment is not
claimed under the identity permutation.

Source: Guo, [Lemma 3.3 and Theorem 3.6, pp. 5–7](https://arxiv.org/pdf/1803.07181v1#page=5), relabeled spanning copy. -/
public theorem spanning_copy (tree : T.IsTree) (pm : M.IsPerfectMatching) : T.map
    (partner pm) ≤ inverseGraph M := by
  intro a b edge
  obtain ⟨_, u, v, h, rfl, rfl⟩ := edge
  rw [graph_iff tree pm, ← Matrix.inv_eq_right_inv (mul_pathMatrix tree pm),
    partner_entry tree pm h]
  split_ifs <;> decide

/-- **Connectivity of the inverse graph.** The partner permutation sends the original tree
onto a spanning connected subgraph of the inverse graph.

Source: Guo, [Theorem 3.6, p. 7](https://arxiv.org/pdf/1803.07181v1#page=7), spanning-tree consequence. -/
public theorem inverseGraph_connected (tree : T.IsTree) (pm : M.IsPerfectMatching) :
    (inverseGraph M).Connected :=
  (((Iso.map (partner pm) T).connected_iff).mp tree.connected).mono (spanning_copy tree pm)

/-- **The original bipartition also colors the inverse graph.** Any two-coloring of the
tree separates the ends of every inverse edge. This uses the odd length of a contributing
path, not an arbitrary relabeling of the vertex set.

Source: Guo, [§3, p. 5](https://arxiv.org/pdf/1803.07181v1#page=5), shared bipartition of the tree and its inverse graph. -/
public theorem same_bipartition (tree : T.IsTree) (pm : M.IsPerfectMatching) (c : T.Coloring Bool)
    {a b : V} (h : (inverseGraph M).Adj a b) : c a ≠ c b := by
  obtain ⟨p, hp, _⟩ := tree.existsUnique_path a b
  have odd := parity _ _ ((inverseGraph_adj_iff tree pm p hp).mp h)
  rw [flags_len] at odd
  intro eq; have even := (c.even_length_iff_congr p).mpr (by rw [eq]); rcases even with ⟨k, hk⟩
  change p.length % 2 = 1 at odd; omega

end Switch

/-- **Matching pattern of length `2j+1`.** There are `j` repetitions of a matched edge and
an unmatched edge, followed by a final matched edge. In particular both ends are matched.

Source: Guo, [§2 and Theorem 3.1, pp. 3–4](https://arxiv.org/pdf/1803.07181v1#page=3), alternating path convention. -/
@[expose] public def pattern : ℕ → List Bool
  | 0 => [true]
  | j + 1 => true :: false :: pattern j

/-- **The flag test is exactly the alternating odd-length pattern.** The test accepts
neither the empty walk nor a path which merely alternates but has an unmatched end.

Source: Guo, [§2, p. 3](https://arxiv.org/pdf/1803.07181v1#page=3), the matching-alternating paths of the entry formula. -/
public theorem accepts_iff_pattern (l : List Bool) :
    accepts true l = true ↔ ∃ j, l = pattern j := by
  let rec sound : ∀ w : List Bool, accepts true w = true → ∃ j, w = pattern j
    | [], h => by simp [accepts] at h
    | false :: _, h => by simp [accepts] at h
    | [true], _ => ⟨0, rfl⟩
    | true :: true :: _, h => by simp [accepts] at h
    | true :: false :: w, h => by
      obtain ⟨j, rfl⟩ := sound w (by simpa [accepts] using h)
      exact ⟨j + 1, rfl⟩
  refine ⟨sound l, ?_⟩; rintro ⟨j, rfl⟩
  induction j with
  | zero => rfl
  | succ j ih => simpa [pattern, accepts] using ih

end SimpleGraph.MatchedTreeInverse
