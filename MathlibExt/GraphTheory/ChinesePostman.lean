/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.ComputerScience.TJoinDominant
public import Mathlib.Basic.NNReal.Basic
import MathlibExt.Combinatorics.SimpleGraph.EdgeIndexedMultigraph
import Mathlib.Algebra.BigOperators.ModEq
import Mathlib.Algebra.Order.BigOperators.Group.Multiset
import Mathlib.Tactic.Linarith

/-!
# The undirected Chinese postman problem

Edge labels distinguish parallel edges. Extra traversals correct exactly the odd degrees;
removing pairs of copies cannot increase nonnegative cost. Removing paths between terminals
in the support of a join gives the reverse comparison with metric perfect matchings.
-/

public section

namespace MathlibExt.Combinatorics.Optimization.TJoin

open SimpleGraph Finset EdgeIndexedMultigraph
open scoped NNReal

-- Degree as a count of incident edge identities, stated with endpoint membership.
private theorem degree_eq_card_filter_mem {V E : Type*} [DecidableEq V] [Fintype E]
    (M : EdgeIndexedMultigraph V E) (v : V) :
    M.degree v = (Finset.univ.filter (fun e => v ∈ M.ends e)).card := by
  classical
  rw [← M.filter_inc_card v]
  exact congrArg Finset.card (Finset.filter_congr fun e _ => Iff.rfl)

-- Occurrences satisfying a predicate are counted by the filtered multiset.
private theorem filter_card_eq_coe_filter_card {E : Type*} [DecidableEq E]
    (J : Multiset E) (p : E → Prop) [DecidablePred p] :
    (J.filter p).card = (Finset.univ.filter fun e' : ↥J => p (e' : E)).card := by
  conv_lhs => rw [← Multiset.map_univ_coe J]
  rw [Multiset.filter_map, Multiset.card_map]
  rfl

-- Along a walk, edge incidences plus endpoint marks count each visit of a vertex twice.
private theorem walk_countP_edges_add_endpoints {W : Type*} [DecidableEq W]
    {H : SimpleGraph W} {u v : W} (p : H.Walk u v) (z : W) :
    p.edges.countP (z ∈ ·) + (if z = u then 1 else 0) + (if z = v then 1 else 0) =
      2 * p.support.countP (· = z) := by
  induction p with
  | @nil t =>
      by_cases hzt : z = t
      · subst z
        simp
      · simp [hzt, Ne.symm hzt]
  | @cons u w v h p ih =>
      simp only [SimpleGraph.Walk.edges_cons, List.countP_cons,
        SimpleGraph.Walk.support_cons]
      have huw : u ≠ w := H.ne_of_adj h
      by_cases hzu : z = u
      · subst z
        simp [huw, Sym2.mem_iff] at ih ⊢
        omega
      · by_cases hzw : z = w
        · subst z
          simp [hzu, Ne.symm hzu, Sym2.mem_iff] at ih ⊢
          omega
        · simp [hzu, Ne.symm hzu, hzw, Sym2.mem_iff] at ih ⊢
          omega

variable {V E : Type*} [DecidableEq V] [DecidableEq E] (M : EdgeIndexedMultigraph V E)

-- The number of incident occurrences in an edge multiset, including repetitions.
private noncomputable abbrev inc (J : Multiset E) (v : V) : ℕ :=
  (J.filter (fun e ↦ v ∈ M.ends e)).card

private theorem occurrence_degree (J : Multiset E) (v : V) :
    (multisetGraph M J).degree v = inc M J v := by
  classical
  change (multisetGraph M J).degree v = (J.filter (fun e ↦ v ∈ M.ends e)).card
  rw [degree_eq_card_filter_mem, filter_card_eq_coe_filter_card]
  rfl

private abbrev bit (p : Prop) [Decidable p] : ℕ := if p then 1 else 0

omit [DecidableEq E] in
private theorem walk_parity {a b : V} (p : M.IndexedWalk a b) (v : V) :
    inc M (p.edges : Multiset E) v % 2 = (bit (v = a) + bit (v = b)) % 2 := by
  have h := walk_countP_edges_add_endpoints p.toWalk v
  rw [p.edges_toWalk, List.countP_map] at h
  rw [inc, ← Multiset.countP_eq_card_filter, Multiset.coe_countP]
  change (p.edges.countP ((fun x : Sym2 V ↦ decide (v ∈ x)) ∘ M.ends)) % 2 = _
  dsimp only [bit]
  omega

omit [DecidableEq V] [DecidableEq E] in
private theorem forget_walk {F : Type*} {N : EdgeIndexedMultigraph V F} (g : F → E)
    (hg : ∀ e, M.ends (g e) = N.ends e) {a b : V} (p : N.IndexedWalk a b) :
    ∃ q : M.IndexedWalk a b, q.edges = p.edges.map g ∧ q.support = p.support := by
  induction p with
  | nil => exact ⟨.nil _, rfl, rfl⟩
  | cons e he _ ih =>
    obtain ⟨q, hq, hs⟩ := ih
    exact ⟨.cons (g e) ((hg e).trans he) q, by simp [hq], by simp [hs]⟩

omit [DecidableEq V] [DecidableEq E] in
private theorem lift_path {a b : V} (p : M.underlying.Walk a b) :
    ∃ q : M.IndexedWalk a b, q.support = p.support := by
  induction p with
  | nil => exact ⟨.nil _, rfl⟩
  | cons h _ ih =>
    obtain ⟨e, he⟩ := M.underlying_adj.mp h
    obtain ⟨q, hq⟩ := ih
    exact ⟨.cons e he q, by simp [hq]⟩

omit [DecidableEq V] [DecidableEq E] in
private theorem simple_edges {a b : V} {p : M.IndexedWalk a b} (hp : p.support.Nodup) :
    p.edges.Nodup := by
  have h : p.toWalk.IsPath := by simpa [SimpleGraph.Walk.isPath_def] using hp
  have ht := h.isTrail.edges_nodup
  rw [p.edges_toWalk] at ht
  exact List.Nodup.of_map _ ht

variable [Fintype V] [Fintype E]

omit [Fintype E] in
private theorem join_iff (T : Finset V) (J : Multiset E) :
    IsTJoin M T J ↔ ∀ v, inc M J v % 2 = bit (v ∈ T) := by
  classical
  change oddDegreeVertices _ = T ↔ _
  rw [Finset.ext_iff]
  simp only [oddDegreeVertices, mem_filter, mem_univ, true_and, occurrence_degree, Nat.odd_iff]
  apply forall_congr'
  intro v
  by_cases h : v ∈ T <;> simp [bit, h]

omit [Fintype V] [DecidableEq E] in
private theorem base_inc (v : V) : inc M (univ : Finset E).val v = M.degree v := by
  classical
  rw [← M.filter_inc_card v, inc, card_def, filter_val]
  congr 2

omit [DecidableEq V] in
private theorem tour_iff (hc : M.underlying.Connected) (J : Multiset E) :
    (∃ (u : V) (p : M.IndexedWalk u u), (p.edges : Multiset E) = univ.val + J) ↔
      IsTJoin M (oddDegreeVertices M) J := by
  classical
  let B := (univ : Finset E).val + J
  let N := multisetGraph M B
  have heven : (∀ v, Even (N.degree v)) ↔ IsTJoin M (oddDegreeVertices M) J := by
    rw [join_iff]; apply forall_congr'; intro v
    change Even ((multisetGraph M B).degree v) ↔ _
    rw [occurrence_degree]
    have hadd : inc M B v = M.degree v + inc M J v := by
      simp only [B, inc, Multiset.filter_add, Multiset.card_add, ← base_inc M v]
    rw [hadd, Nat.even_iff]
    simp only [oddDegreeVertices, mem_filter, mem_univ, true_and, Nat.odd_iff, bit]
    split_ifs <;> omega
  rw [← heven]
  constructor
  · rintro ⟨u, p, hp⟩ v
    rw [Nat.even_iff, occurrence_degree]
    have h := walk_parity M p v
    rw [hp] at h
    by_cases eq : v = u <;> simpa [bit, eq, B] using h
  · intro h
    have hsub : M.underlying ≤ N.underlying := by
      intro u v ha
      obtain ⟨e, he⟩ := M.underlying_adj.mp ha
      have hpos : 0 < B.count e := Multiset.count_pos.mpr (by simp [B])
      exact N.underlying_adj.mpr ⟨⟨e, 0, hpos⟩, he⟩
    obtain ⟨u, q, hq⟩ := N.exists_indexedEulerian (hc.mono hsub) h
    obtain ⟨p, hp, _⟩ := forget_walk M (fun e : ↥B ↦ (e : E)) (fun _ ↦ rfl) q
    have allEdges : (q.edges : Multiset ↥B) = univ.val := by
      apply (Multiset.Nodup.ext (Multiset.coe_nodup.mpr hq.1) (Finset.nodup _)).mpr
      intro e; simp [hq.2 e]
    exact ⟨u, p, by rw [hp, ← Multiset.map_coe, allEdges, Multiset.map_univ_coe]⟩

-- Keeping just the odd multiplicities is a parity-preserving submultiset.
private def oddPart (J : Multiset E) : Finset E := univ.filter fun e ↦ Odd (J.count e)

private theorem oddPart_count (J : Multiset E) (e : E) :
    (oddPart J).val.count e = J.count e % 2 := by
  by_cases h : e ∈ oddPart J
  · rw [Multiset.count_eq_one_of_mem (oddPart J).nodup h]
    exact (Nat.odd_iff.mp (mem_filter.mp h).2).symm
  · rw [Multiset.count_eq_zero.mpr h]
    have : ¬ Odd (J.count e) := fun ho ↦ h (mem_filter.mpr ⟨mem_univ _, ho⟩)
    rw [Nat.odd_iff] at this; omega

private theorem oddPart_le (J : Multiset E) : (oddPart J).val ≤ J :=
  Multiset.le_iff_count.mpr fun e ↦ by rw [oddPart_count]; exact Nat.mod_le _ _

omit [DecidableEq V] in
private theorem oddPart_join {T : Finset V} {J : Multiset E} (hj : IsTJoin M T J) :
    IsTJoin M T (oddPart J).val := by
  classical
  apply (join_iff M ..).mpr
  intro v
  rw [← (join_iff M ..).mp hj v]
  let p := fun e ↦ v ∈ M.ends e
  have form (K : Multiset E) : inc M K v = ∑ e : E, (K.filter p).count e :=
    (Multiset.sum_count_eq_card (fun _ _ ↦ mem_univ _)).symm
  rw [form, form]
  apply Nat.ModEq.sum
  intro e _
  simp only [Multiset.count_filter]; by_cases h : p e <;> simp [h, oddPart_count, Nat.ModEq]

variable {M} in
omit [DecidableEq V] [Fintype E] in
private theorem path_in_join [Finite E] {T : Finset V} {J : Finset E} (hj : IsTJoin M T J.val)
    {a : V} (ha : a ∈ T) : ∃ b ∈ T, b ≠ a ∧ ∃ p : M.IndexedWalk a b,
      p.support.Nodup ∧ (p.edges : Multiset E) ≤ J.val := by
  classical
  let := Fintype.ofFinite E
  let N := multisetGraph M J.val
  let C := N.underlying.connectedComponentMk a
  let S := C.supp.toFinset
  have hasa : a ∈ S := Set.mem_toFinset.mpr ((C.mem_supp_iff a).mpr rfl)
  have ex : ∃ b ∈ T, b ≠ a ∧ b ∈ S := by
    by_contra! h
    have single : S ∩ T = {a} := by
      ext b; simp only [mem_inter, mem_singleton]
      exact ⟨fun ⟨hs, ht⟩ ↦ by_contra fun hn ↦ h b ht hn hs, fun e ↦ e ▸ ⟨hasa, ha⟩⟩
    have oddCut : IsTOdd T S := by simp [IsTOdd, single]
    have H := (tJoin_mem_dominant M T (hj ▸ even_card_oddDegreeVertices N) J.val hj).1 S oddCut
    have miss (e : E) (he : e ∈ J.val) : M.ends e ∉ ConstrainedForest.cutEdges M.underlying S := by
      rintro hcut
      obtain ⟨_, x, hx, y, hy, hexy⟩ := mem_filter.mp hcut
      let i : ↥J.val := ⟨e, 0, Multiset.count_pos.mpr he⟩
      have hxy : N.underlying.Adj x y := N.underlying_adj.mpr ⟨i, hexy⟩
      exact hy (Set.mem_toFinset.mpr (C.mem_supp_of_adj_mem_supp (Set.mem_toFinset.mp hx) hxy))
    simp [Multiset.filter_eq_nil.mpr miss] at H
  obtain ⟨b, hb, hba, hs⟩ := ex
  have reach : N.underlying.Reachable a b := ConnectedComponent.exact
    ((C.mem_supp_iff b).mp (Set.mem_toFinset.mp hs)).symm
  obtain ⟨p, hp⟩ := reach.exists_isPath
  obtain ⟨q, hq⟩ := lift_path N p
  obtain ⟨z, hz, hzs⟩ := forget_walk M (fun i : ↥J.val ↦ (i : E)) (fun _ ↦ rfl) q
  have hzsimple : z.support.Nodup := hzs ▸ hq ▸ hp.support_nodup
  refine ⟨b, hb, hba, z, hzsimple, ?_⟩
  have hn := simple_edges M hzsimple
  apply (Multiset.le_iff_subset (Multiset.coe_nodup.mpr hn)).mpr
  intro e he
  rw [Multiset.mem_coe, hz, List.mem_map] at he
  obtain ⟨i, _, rfl⟩ := he
  exact Multiset.coe_mem (x := i)

/-- **Vertex-simple paths with labelled edges.**
A path in a loopless multigraph has ordered endpoints, records the label of each traversed edge,
and visits no vertex twice. No terminal set is specified. A path with no edges starts and ends at
the same vertex.

Source: C. Chekuri, *T-joins and Applications*,
[§1, Proposition 4, p. 1](https://courses.grainger.illinois.edu/cs598csc/sp2010/Lectures/Lecture13.pdf#page=1),
for paths joining pairs of terminals in a $T$-join decomposition. -/
structure TerminalPath {V E : Type*} (M : EdgeIndexedMultigraph V E) where
  /-- Initial endpoint. -/
  src : V
  /-- Final endpoint. -/
  dst : V
  /-- The walk with edge identities. -/
  walk : M.IndexedWalk src dst
  /-- No repeated vertices. -/
  simple : walk.support.Nodup

private abbrev pairs (L : List (TerminalPath M)) := L.map fun p ↦ (p.src, p.dst)
private abbrev used (L : List (TerminalPath M)) : Multiset E := ↑(L.flatMap fun p ↦ p.walk.edges)
private abbrev ends (P : List (V × V)) : Multiset V := ↑(P.flatMap fun p ↦ [p.1, p.2])

/-- **A perfect pairing of terminals.** A list of ordered pairs represents a perfect matching
on $T$ if each member of $T$ occurs exactly once among the endpoints, and no other vertex occurs.
The ordering of the pairs and of their endpoints does not affect the matching.

Source: C. Chekuri, *T-joins and Applications*, [§1.1, steps 2–3, p. 2](https://courses.grainger.illinois.edu/cs598csc/sp2010/Lectures/Lecture13.pdf#page=2). -/
@[expose] def IsTerminalPairing {V : Type*} (T : Finset V) (P : List (V × V)) : Prop :=
  (↑(P.flatMap fun p ↦ [p.1, p.2]) : Multiset V) = T.val

omit [DecidableEq E] [Fintype V] [Fintype E] in
private theorem family_parity (L : List (TerminalPath M)) (v : V) :
    inc M (used M L) v % 2 = (ends (pairs M L)).count v % 2 := by
  induction L with
  | nil => simp [used, inc, ends, pairs]
  | cons p L ih =>
    have hw := walk_parity M p.walk v
    change inc M ((p.walk.edges : Multiset E) + used M L) v % 2 =
      (p.src ::ₘ p.dst ::ₘ ends (pairs M L)).count v % 2
    simp only [inc, Multiset.filter_add, Multiset.card_add, Multiset.count_cons] at ih hw ⊢
    dsimp only [bit] at hw
    split_ifs at * <;> omega

omit [Fintype E] in
omit [DecidableEq V] in
private theorem family_join {L : List (TerminalPath M)} {T : Finset V}
    (h : IsTerminalPairing T (pairs M L)) : IsTJoin M T (used M L) := by
  classical
  apply (join_iff M ..).mpr; intro v
  rw [family_parity, show ends (pairs M L) = T.val from h, Multiset.count_eq_of_nodup T.nodup]
  by_cases hv : v ∈ T <;> simp [bit, hv]

omit [DecidableEq V] [Fintype E] in
private theorem decompose [Finite E] (T : Finset V) (J : Finset E) (hJ : IsTJoin M T J.val) :
    ∃ L : List (TerminalPath M), IsTerminalPairing T (pairs M L) ∧ used M L ≤ J.val := by
  classical
  let := Fintype.ofFinite E
  by_cases ht : T = ∅
  · exact ⟨[], by simp [IsTerminalPairing, pairs, ht], by simp [used]⟩
  obtain ⟨a, ha⟩ := nonempty_iff_ne_empty.mpr ht
  obtain ⟨b, hb, hba, p, hs, hle⟩ := path_in_join hJ ha
  let F : Finset E := ⟨p.edges, Multiset.coe_nodup.mpr (simple_edges M hs)⟩
  let K := J \ F
  let U := (T.erase a).erase b
  have plus : F.val + K.val = J.val := by
    dsimp only [K]
    rw [sdiff_val, add_comm, Multiset.sub_add_cancel hle]
  have term : a ::ₘ b ::ₘ U.val = T.val := by
    change a ::ₘ b ::ₘ ((T.val.erase a).erase b) = T.val
    have hb' : b ∈ T.val.erase a := show b ∈ T.erase a from mem_erase.mpr ⟨hba, hb⟩
    rw [Multiset.cons_erase hb', Multiset.cons_erase (show a ∈ T.val from ha)]
  have hK : IsTJoin M U K.val := by
    apply (join_iff M ..).mpr; intro v
    have h := (join_iff M ..).mp hJ v
    have h' := walk_parity M p v
    rw [← plus] at h
    have heq := congrArg (Multiset.count v) term
    rw [Multiset.count_eq_of_nodup T.nodup, Multiset.count_cons, Multiset.count_cons,
      Multiset.count_eq_of_nodup U.nodup] at heq
    simp only [Finset.mem_val] at heq
    simp only [inc, Multiset.filter_add, Multiset.card_add, F] at h h' ⊢
    dsimp only [bit] at *
    split_ifs at * <;> omega
  obtain ⟨L, hL, huse⟩ := decompose U K hK
  refine ⟨⟨a, b, p, hs⟩ :: L, ?_, ?_⟩
  · change a ::ₘ b ::ₘ ends (pairs M L) = T.val
    rwa [show ends (pairs M L) = U.val from hL]
  · change F.val + used M L ≤ J.val
    rw [← plus]; exact add_le_add_right huse _
termination_by T.card
decreasing_by
  classical
  exact (card_le_card (erase_subset b (T.erase a))).trans_lt (card_erase_lt_of_mem ha)

private abbrev cost (w : E → ℝ≥0) (J : Multiset E) := (J.map w).sum

omit [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] in
private theorem cost_mono (w : E → ℝ≥0) {J K : Multiset E} (h : J ≤ K) : cost w J ≤ cost w K := by
  obtain ⟨R, rfl⟩ := Multiset.le_iff_exists_add.mp h
  simp [cost]

omit [DecidableEq V] [Fintype E] in
private theorem choose_join [Finite E] (w : E → ℝ≥0) {T : Finset V}
    (h : ∃ J : Finset E, IsTJoin M T J.val) :
    ∃ J : Finset E, IsTJoin M T J.val ∧ ∀ K : Multiset E,
      IsTJoin M T K → cost w J.val ≤ cost w K := by
  classical
  let := Fintype.ofFinite E
  let U := (univ : Finset (Finset E)).filter fun F ↦ IsTJoin M T F.val
  obtain ⟨J, hJ⟩ := h
  obtain ⟨B, hB, hmin⟩ := U.exists_min_image (fun F ↦ cost w F.val) ⟨J, by simpa [U] using hJ⟩
  refine ⟨B, (mem_filter.mp hB).2, fun K hK ↦ ?_⟩
  exact (hmin (oddPart K) (by simpa [U] using oddPart_join M hK)).trans (cost_mono w (oddPart_le K))

omit [Fintype V] in
omit [DecidableEq V] in
private theorem any_pairing (T : Finset V) (he : Even T.card) : ∃ P, IsTerminalPairing T P := by
  classical
  by_cases ht : T = ∅
  · exact ⟨[], by simp [ht, IsTerminalPairing]⟩
  obtain ⟨a, ha⟩ := nonempty_iff_ne_empty.mpr ht
  have hp := card_pos.mpr ⟨a, ha⟩
  have hcard := card_erase_of_mem ha
  rw [Nat.even_iff] at he
  obtain ⟨b, hb⟩ := card_pos.mp (show 0 < (T.erase a).card by omega)
  have hcard' := card_erase_of_mem hb
  obtain ⟨P, hP⟩ := any_pairing ((T.erase a).erase b) (Nat.even_iff.mpr (by omega))
  refine ⟨(a, b)::P, ?_⟩
  change a ::ₘ b ::ₘ ends P = T.val
  rw [show ends P = ((T.erase a).erase b).val from hP]
  have hb' : b ∈ T.val.erase a := hb
  exact (congrArg (Multiset.cons a) (Multiset.cons_erase hb')).trans (Multiset.cons_erase ha)
termination_by T.card
decreasing_by
  classical
  exact (card_le_card (erase_subset ..)).trans_lt (card_erase_lt_of_mem ha)

/-- **Shortest-path distance with nonnegative edge lengths.**
In a loopless multigraph with nonnegative lengths on its labelled edges, the distance from $a$ to
$b$ is the infimum of the lengths of all vertex-simple paths from $a$ to $b$. No finiteness or
connectedness is assumed. If no such path exists, the value is zero.

Source: C. Chekuri, *T-joins and Applications*,
[§1.1, step 1, p. 2](https://courses.grainger.illinois.edu/cs598csc/sp2010/Lectures/Lecture13.pdf#page=2),
for shortest-path distances between terminals in a finite connected graph. -/
noncomputable def terminalDist (w : E → ℝ≥0) (a b : V) : ℝ≥0 :=
  sInf {c | ∃ p : M.IndexedWalk a b, p.support.Nodup ∧
    (Multiset.map w (p.edges : Multiset E)).sum = c}

omit [DecidableEq V] [Fintype V] in
omit [DecidableEq E] [Fintype E] in
/-- **Attainment of terminal distance.** In a connected undirected loopless multigraph with
finitely many edges of nonnegative length, every pair of vertices is joined by a vertex-simple
path whose length attains the shortest-path distance.

Source: C. Chekuri, *T-joins and Applications*, [§1.1, step 1, p. 2](https://courses.grainger.illinois.edu/cs598csc/sp2010/Lectures/Lecture13.pdf#page=2). -/
theorem exists_shortest_terminal_path [Finite E] (hc : M.underlying.Connected) (w : E → ℝ≥0)
    (a b : V) :
    ∃ p : M.IndexedWalk a b, p.support.Nodup ∧
      (Multiset.map w (p.edges : Multiset E)).sum = terminalDist M w a b ∧
      ∀ q : M.IndexedWalk a b, q.support.Nodup →
        (Multiset.map w (p.edges : Multiset E)).sum ≤
          (Multiset.map w (q.edges : Multiset E)).sum := by
  classical
  let := Fintype.ofFinite E
  let U := (univ : Finset (Finset E)).filter fun F ↦ ∃ p : M.IndexedWalk a b,
    p.support.Nodup ∧ (p.edges : Multiset E) = F.val
  have mem (p : M.IndexedWalk a b) (hs : p.support.Nodup) : p.edges.toFinset ∈ U := by
    refine mem_filter.mpr ⟨mem_univ _, p, hs, ?_⟩
    rw [List.toFinset_val, List.dedup_eq_self.mpr (simple_edges M hs)]
  obtain ⟨q, hq⟩ := hc.exists_isPath a b
  obtain ⟨p, hp⟩ := lift_path M q
  obtain ⟨F, hF, hm⟩ := U.exists_min_image (fun F ↦ cost w F.val) ⟨_, mem p (hp ▸ hq.support_nodup)⟩
  obtain ⟨s, hs, he⟩ := (mem_filter.mp hF).2
  have low (q : M.IndexedWalk a b) (hq : q.support.Nodup) :
      cost w (s.edges : Multiset E) ≤ cost w (q.edges : Multiset E) := by
    rw [he]
    simpa [List.toFinset_val, List.dedup_eq_self.mpr (simple_edges M hq)] using hm _ (mem q hq)
  refine ⟨s, hs, ?_, low⟩
  exact (IsLeast.csInf_eq (s := {c | ∃ q : M.IndexedWalk a b, q.support.Nodup ∧
    cost w (q.edges : Multiset E) = c})
    ⟨⟨s, hs, rfl⟩, fun _ ⟨q, hq, heq⟩ ↦ heq ▸ low q hq⟩).symm

private noncomputable abbrev metricCost (w : E → ℝ≥0) (P : List (V × V)) :=
  (P.map fun q ↦ terminalDist M w q.1 q.2).sum

omit [DecidableEq V] [Fintype V] in
omit [DecidableEq E] [Fintype E] in
private theorem shortest_family [Finite E] (hc : M.underlying.Connected) (w : E → ℝ≥0)
    (P : List (V × V)) :
    ∃ L : List (TerminalPath M), pairs M L = P ∧ cost w (used M L) = metricCost M w P := by
  classical
  let := Fintype.ofFinite E
  induction P with
  | nil => exact ⟨[], rfl, rfl⟩
  | cons q P ih =>
    obtain ⟨L, hL, hw⟩ := ih
    obtain ⟨p, hs, hd, _⟩ := exists_shortest_terminal_path M hc w q.1 q.2
    refine ⟨⟨q.1, q.2, p, hs⟩::L, congrArg (q :: ·) hL, ?_⟩
    change cost w ((p.edges : Multiset E) + used M L) = _ + metricCost M w P
    simpa only [cost, Multiset.map_add, Multiset.sum_add] using congrArg₂ (· + ·) hd hw

omit [DecidableEq V] [Fintype V] in
omit [DecidableEq E] [Fintype E] in
private theorem metric_le (w : E → ℝ≥0)
    (L : List (TerminalPath M)) :
    metricCost M w (pairs M L) ≤ cost w (used M L) := by
  classical
  induction L with
  | nil => exact le_rfl
  | cons p L ih =>
    have low : terminalDist M w p.src p.dst ≤ cost w (p.walk.edges : Multiset E) :=
      csInf_le (OrderBot.bddBelow _) ⟨p.walk, p.simple, rfl⟩
    change terminalDist M w p.src p.dst + metricCost M w (pairs M L) ≤
      cost w ((p.walk.edges : Multiset E) + used M L)
    exact (add_le_add low ih).trans_eq (by simp [cost])

omit [DecidableEq V] [DecidableEq E] [Fintype E] in
private theorem lengths (L : List (TerminalPath M)) {T : Finset V}
    (h : IsTerminalPairing T (pairs M L)) :
    2 * L.length = T.card ∧ (used M L).card ≤ L.length * (Fintype.card V - 1) := by
  have eq (P : List (V × V)) : (ends P).card = 2 * P.length := by
    induction P with
    | nil => rfl
    | cons q P ih =>
      change (q.1 ::ₘ q.2 ::ₘ ends P).card = _
      simp only [Multiset.card_cons, List.length_cons, ih]; omega
  refine ⟨by simpa [pairs, show ends (pairs M L) = T.val from h] using (eq (pairs M L)).symm, ?_⟩
  clear h
  induction L with
  | nil => simp [used]
  | cons p L ih =>
    have bound := p.simple.length_le_card
    have hl := p.walk.toWalk.length_support
    rw [p.walk.support_toWalk, p.walk.length_toWalk] at hl
    change ((p.walk.edges : Multiset E) + used M L).card ≤ _
    rw [Multiset.card_add, List.length_cons, Nat.succ_mul, Multiset.coe_card]; omega

omit [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E] in
private theorem routed_cost_eq (w : E → ℝ≥0) (L : List (TerminalPath M))
    (h : ∀ p ∈ L, cost w (p.walk.edges : Multiset E) = terminalDist M w p.src p.dst) :
    cost w (used M L) = metricCost M w (pairs M L) := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    change cost w ((p.walk.edges : Multiset E) + used M L) = _ + metricCost M w (pairs M L)
    simpa only [cost, Multiset.map_add, Multiset.sum_add] using congrArg₂ (· + ·)
      (h p List.mem_cons_self) (ih (fun q hq ↦ h q (List.mem_cons_of_mem _ hq)))

/-- **Symmetric difference of a list of paths.**
Given any list of vertex-simple paths in a loopless multigraph with finitely many labelled edges,
return the edge labels whose total number of occurrences is odd. The paths need not be shortest
paths, and their endpoints need not form a terminal pairing.

Source: C. Chekuri, *T-joins and Applications*,
[§1.1, step 4, p. 2](https://courses.grainger.illinois.edu/cs598csc/sp2010/Lectures/Lecture13.pdf#page=2),
for odd-occurrence recovery from shortest paths for a minimum-weight terminal pairing. -/
@[expose] def recoverJoin (L : List (TerminalPath M)) : Finset E :=
  let es := L.flatMap fun p ↦ p.walk.edges
  univ.filter fun e ↦ es.count e % 2 = 1

omit [DecidableEq V] [Fintype V] in
private theorem recover_eq (L : List (TerminalPath M)) : recoverJoin M L = oddPart (used M L) := by
  ext e; simp [recoverJoin, oddPart, used, Nat.odd_iff]

omit [DecidableEq V] in
private theorem recovery (w : E → ℝ≥0) {T : Finset V} {L : List (TerminalPath M)}
    (h : IsTerminalPairing T (pairs M L)) : IsTJoin M T (recoverJoin M L).val ∧
      cost w (recoverJoin M L).val ≤ cost w (used M L) := by
  classical
  rw [recover_eq]; exact ⟨oddPart_join M (family_join M h), cost_mono w (oddPart_le _)⟩

omit [DecidableEq V] [Fintype E] in
private theorem matching_opt [Finite E] (hc : M.underlying.Connected) (w : E → ℝ≥0) (T : Finset V)
    (he : Even T.card) : ∃ (J : Finset E) (P : List (V × V)),
    IsTJoin M T J.val ∧ IsTerminalPairing T P ∧ cost w J.val = metricCost M w P ∧
    (∀ K : Finset E, IsTJoin M T K.val → cost w J.val ≤ cost w K.val) ∧
    ∀ Q : List (V × V), IsTerminalPairing T Q → cost w J.val ≤ metricCost M w Q := by
  classical
  let := Fintype.ofFinite E
  have fromPair (P : List (V × V)) (hp : IsTerminalPairing T P) :
      ∃ K : Finset E, IsTJoin M T K.val ∧ cost w K.val ≤ metricCost M w P := by
    obtain ⟨L, hL, hw⟩ := shortest_family M hc w P
    obtain ⟨hjoin, hle⟩ := recovery M w (hL ▸ hp : IsTerminalPairing T (pairs M L))
    exact ⟨_, hjoin, hle.trans_eq hw⟩
  obtain ⟨P, hP⟩ := any_pairing T he
  obtain ⟨F, hF, _⟩ := fromPair P hP
  obtain ⟨J, hJ, low⟩ := choose_join M w ⟨F, hF⟩
  obtain ⟨L, hL, huse⟩ := decompose M T J hJ
  have low' (Q : List (V × V)) (hQ : IsTerminalPairing T Q) : cost w J.val ≤ metricCost M w Q := by
    obtain ⟨K, hK, hle⟩ := fromPair Q hQ
    exact (low K.val hK).trans hle
  exact ⟨J, pairs M L, hJ, hL,
    le_antisymm (low' _ hL) ((metric_le M w L).trans (cost_mono w huse)),
    fun K ↦ low K.val, low'⟩

omit [DecidableEq V] in
/-- **Closed postman tours and odd-degree joins.** In a finite connected undirected loopless
multigraph, let $T$ be the vertices of odd degree. A closed walk traversing each edge once plus
prescribed extra occurrences exists if and only if the multiset of extras is a $T$-join. For
nonnegative edge lengths, a minimum-cost join can be chosen as an edge set $J$, even among
multiset joins. There is a closed tour using each edge once and exactly the edges of $J$ a
second time. Its length is minimum among all closed covering walks and equals the sum of all
edge lengths plus the minimum join cost.

Sources:
- J. Edmonds and E. L. Johnson, *Matching, Euler tours and the Chinese postman*,
  [abstract](https://research.ibm.com/publications/matching-euler-tours-and-the-chinese-postman),
  for the postman reduction to matching.
- R. C. Larson and A. R. Odoni, *Urban Operations Research*, [§6.4.4, Algorithm 6.5, steps 2–4](https://web.mit.edu/urban_or_book/www/book/chapter6/6.4.4.html),
  for duplicating shortest paths between matched odd vertices and the optimal tour length.
- C. Chekuri, *T-joins and Applications*, [§1, p. 1 and §1.2.1, p. 3](https://courses.grainger.illinois.edu/cs598csc/sp2010/Lectures/Lecture13.pdf#page=1),
  for the multiplicity reduction and the cost of an optimal covering tour. -/
theorem chinese_postman_via_t_join (hc : M.underlying.Connected) (w : E → ℝ≥0) :
    let T := oddDegreeVertices M
    let base := (univ : Finset E).val
    let weight (B : Multiset E) := (B.map w).sum
    (∀ K : Multiset E, (∃ (u : V) (p : M.IndexedWalk u u), (p.edges : Multiset E) = base + K) ↔
      IsTJoin M T K) ∧
    ∃ J : Finset E, IsTJoin M T J.val ∧
      (∀ K : Multiset E, IsTJoin M T K → weight J.val ≤ weight K) ∧
      (∃ (u : V) (p : M.IndexedWalk u u), (p.edges : Multiset E) = base + J.val) ∧
      IsLeast {c | ∃ (v : V) (p : M.IndexedWalk v v), base ≤ (p.edges : Multiset E) ∧
        weight p.edges = c} (weight base + weight J.val) := by
  classical
  intro T base weight
  refine ⟨tour_iff M hc, ?_⟩
  have hbase : IsTJoin M T base := by
    apply (join_iff M ..).mpr; intro v; rw [base_inc]
    simp only [T, oddDegreeVertices, mem_filter, mem_univ, true_and, Nat.odd_iff, bit]
    split_ifs <;> omega
  obtain ⟨J, hJ, low⟩ := choose_join M w ⟨univ, hbase⟩
  obtain ⟨u, q, hq⟩ := (tour_iff M hc J.val).mpr hJ
  refine ⟨J, hJ, low, ⟨u, q, hq⟩, ⟨⟨u, q, ?_, ?_⟩, ?_⟩⟩
  · rw [hq]; exact le_self_add
  · change cost w (q.edges : Multiset E) = _; rw [hq]; simp [cost, base, weight]
  · rintro c ⟨v, p, hp, rfl⟩
    obtain ⟨K, eq⟩ := Multiset.le_iff_exists_add.mp hp
    have join := (tour_iff M hc K).mp ⟨v, p, eq⟩
    change _ ≤ cost w (p.edges : Multiset E)
    rw [eq]; simpa [cost, weight] using add_le_add_right (low K join) (weight base)

omit [DecidableEq V] [Fintype E] in
/-- **Minimal terminal joins decompose into paths pairing the terminals.** In a finite undirected
loopless multigraph, every inclusion-minimal edge-set $T$-join is the union of exactly $|T|/2$
vertex-simple paths. Every terminal occurs once as an endpoint; the edge occurrences across all
paths are precisely the elements of the join, with none repeated.

Source: C. Chekuri, *T-joins and Applications*, [§1, Proposition 4, p. 1](https://courses.grainger.illinois.edu/cs598csc/sp2010/Lectures/Lecture13.pdf#page=1),
for the decomposition into cycles and terminal paths, specialized to inclusion-minimal joins. -/
theorem minimal_tJoin_path_partition [Finite E] (T : Finset V) (J : Finset E)
    (hJ : IsTJoin M T J.val) (hmin : ∀ K : Finset E, K ⊆ J → IsTJoin M T K.val → J ⊆ K) :
    ∃ L : List (TerminalPath M), IsTerminalPairing T (L.map fun p ↦ (p.src, p.dst)) ∧
      2 * L.length = T.card ∧ (↑(L.flatMap fun p ↦ p.walk.edges) : Multiset E) = J.val := by
  classical
  let := Fintype.ofFinite E
  obtain ⟨L, hL, hle⟩ := decompose M T J hJ
  let K : Finset E := ⟨used M L, Multiset.nodup_of_le hle J.nodup⟩
  have hsub : K ⊆ J := val_le_iff.mp hle
  have eq := le_antisymm hsub (hmin K hsub (family_join M hL))
  exact ⟨L, hL, (lengths M L hL).1, congrArg Finset.val eq⟩

omit [DecidableEq V] in
/-- **Minimum-weight terminal joins by metric perfect matching.** Let $G$ be a finite connected
undirected loopless multigraph, with nonnegative edge lengths and an even terminal set $T$.
The minimum weight of an edge-set $T$-join equals the minimum perfect-matching weight on the
complete graph on $T$ with shortest-path distances as costs. For any optimal matching and any
choice of shortest paths for its pairs, their symmetric difference is an optimal join. To
recover it one tests each edge for odd multiplicity in the concatenated paths, whose total
number of edge occurrences is at most $(|T|/2)(|V|-1)$.

Source: C. Chekuri, *T-joins and Applications*, [§1.1, steps 1–4 and Theorem 5, p. 2](https://courses.grainger.illinois.edu/cs598csc/sp2010/Lectures/Lecture13.pdf#page=2),
for the metric-matching reduction and odd-occurrence recovery. -/
theorem min_tJoin_metric_perfect_matching (hc : M.underlying.Connected) (w : E → ℝ≥0)
    (T : Finset V) (he : Even T.card) :
    let joinCosts := {c | ∃ J : Finset E, IsTJoin M T J.val ∧ (J.val.map w).sum = c}
    let matchingCost (P : List (V × V)) := (P.map fun q ↦ terminalDist M w q.1 q.2).sum
    let matchingCosts := matchingCost '' {P | IsTerminalPairing T P}
    (∃ c, IsLeast joinCosts c ∧ IsLeast matchingCosts c) ∧
    ∀ L : List (TerminalPath M), IsTerminalPairing T (L.map fun p ↦ (p.src, p.dst)) →
      IsLeast matchingCosts (matchingCost (L.map fun p ↦ (p.src, p.dst))) →
      (∀ p ∈ L, (Multiset.map w (p.walk.edges : Multiset E)).sum = terminalDist M w p.src p.dst) →
      IsTJoin M T (recoverJoin M L).val ∧ IsLeast joinCosts (((recoverJoin M L).val.map w).sum) ∧
        (L.flatMap fun p ↦ p.walk.edges).length ≤ (T.card / 2) * (Fintype.card V - 1) := by
  classical
  intro joinCosts matchingCost matchingCosts
  obtain ⟨J, P, hJ, hP, eq, low, low'⟩ := matching_opt M hc w T he
  have hj : IsLeast joinCosts (cost w J.val) := ⟨⟨J, hJ, rfl⟩, fun _ ⟨K, hK, hh⟩ ↦ hh ▸ low K hK⟩
  have hp : IsLeast matchingCosts (cost w J.val) :=
    ⟨⟨P, hP, eq.symm⟩, fun _ ⟨Q, hQ, hh⟩ ↦ hh ▸ low' Q hQ⟩
  refine ⟨⟨_, hj, hp⟩, ?_⟩
  intro L hL hmin hs
  obtain ⟨hr, hcost⟩ := recovery M w hL
  have eq' : cost w (recoverJoin M L).val = cost w J.val := le_antisymm
    (hcost.trans_eq ((routed_cost_eq M w L hs).trans (hmin.unique hp))) (low _ hr)
  refine ⟨hr, ?_, ?_⟩
  · change IsLeast joinCosts (cost w (recoverJoin M L).val)
    rw [eq']; exact hj
  obtain ⟨hlen, hl⟩ := lengths M L hL
  rw [← hlen, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
  exact hl

end MathlibExt.Combinatorics.Optimization.TJoin
