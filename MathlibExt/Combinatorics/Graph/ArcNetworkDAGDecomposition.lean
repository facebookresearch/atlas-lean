/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.Graph.ArcNetworkWalk
public import Mathlib.Data.Fintype.List
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith

/-!
# Paths carrying a flow on a ranked arc network

In general a terminal trail may revisit vertices, but not labeled arcs. When a vertex rank
increases strictly along each arc, `TerminalPath.vertices_nodup_of_rank` shows that every
such trail is a vertex-simple path.
On a finite labeled network whose vertex rank increases strictly along every arc, every
nonnegative real arc load conserved away from sources and sinks can be recovered from weighted
terminal paths. Sources and sinks are determined by the full network, not by which
arcs currently carry positive load. A vertex incident to no arc has both roles; a route with
no arcs contributes no junction load and is unnecessary for a decomposition.

For directed flow decomposition and its bottleneck-subtraction proof, see R. K. Ahuja,
T. L. Magnanti and J. B. Orlin, *Network Flows* (MIT Operations Research Center, August
1988), §2.1, Theorem 2.1, “Flow Decomposition (Directed Case)”. Their general theorem
allows cycles; here the strict rank excludes cycles and each subtraction exhausts an arc.
For the junction-fitting application see A. I. Tomescu et al., *A novel min-cost flow method
for estimating transcript expression with RNA-Seq* (2013), section “From a flow to a set of paths”,
<https://doi.org/10.1186/1471-2105-14-S5-S15>.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.Graph.ArcNetwork

variable {V E : Type*} {tail head : E → V}

/-- An arc-simple terminal walk (trail) starts at a vertex with no incoming arc and ends at
a vertex with no outgoing arc. No labeled arc repeats. Vertices may repeat in general;
`TerminalPath.vertices_nodup_of_rank` rules this out under a strictly increasing vertex rank.
An empty walk is allowed at an isolated vertex, which has both terminal roles. -/
structure TerminalPath (tail head : E → V) where
  origin : V
  dest : V
  edges : List E
  source : ∀ e, head e ≠ origin
  sink : ∀ e, tail e ≠ dest
  walk : IsArcWalk tail head origin dest edges
  nodup : edges.Nodup

/-- On finite vertex and arc types there are finitely many arc-simple terminal walks, even
with parallel arcs or repeated vertices: only finitely many arc lists have no duplicate. -/
instance [Finite V] [Finite E] : Finite (TerminalPath tail head) := by
  let _ := Fintype.ofFinite E
  exact Finite.of_injective (fun p : TerminalPath tail head =>
    (p.origin, p.dest, (⟨p.edges, p.nodup⟩ : {l : List E // l.Nodup}))) (by
      rintro ⟨_, _, _, _, _, _, _⟩ ⟨_, _, _, _, _, _, _⟩ h
      simpa using h)

private theorem walk_rank_tail_le (rank : V → ℕ) (hr : ∀ e, rank (tail e) < rank (head e))
    {s t : V} {l : List E} (hl : IsArcWalk tail head s t l) :
    ∀ e ∈ l, rank s ≤ rank (tail e) := by
  induction l generalizing s with
  | nil => simp
  | cons a l ih =>
    obtain ⟨rfl, hw⟩ := walk_cons_pair hl
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact le_rfl
    · exact (hr a).le.trans (ih hw e he)

private theorem walk_vertices_nodup (rank : V → ℕ) (hr : ∀ e, rank (tail e) < rank (head e))
    {s t : V} {l : List E} (hl : IsArcWalk tail head s t l) : (s :: l.map head).Nodup := by
  induction l generalizing s with
  | nil => simp
  | cons a l ih =>
    obtain ⟨rfl, hw⟩ := walk_cons_pair hl
    refine List.nodup_cons.mpr ⟨?_, ih hw⟩
    intro h
    obtain ⟨e, he, heq⟩ := List.mem_map.mp h
    have hlt := (walk_rank_tail_le rank hr (walk_cons_mk rfl hw) e he).trans_lt (hr e)
    exact hlt.ne (congrArg rank heq.symm)

/-- If the vertex rank strictly increases along every labeled arc, the visited vertices of
any terminal walk, including its origin and the head of each successive arc, do not repeat. -/
theorem TerminalPath.vertices_nodup_of_rank (p : TerminalPath tail head) (rank : V → ℕ)
    (hr : ∀ e, rank (tail e) < rank (head e)) : (p.origin :: p.edges.map head).Nodup :=
  walk_vertices_nodup rank hr p.walk

/-- A strictly increasing vertex rank prevents repetitions of any labeled arc in a walk. -/
theorem IsArcWalk.nodup_of_rank (rank : V → ℕ) (hr : ∀ e, rank (tail e) < rank (head e))
    {s t : V} {l : List E} (hl : IsArcWalk tail head s t l) : l.Nodup :=
  (List.nodup_cons.mp (walk_vertices_nodup rank hr hl)).2.of_map head

variable [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- A real junction load is nonnegative on each labeled arc and has zero net inflow wherever
both an incoming and an outgoing arc exist. Empty and isolated boundaries need no exception. -/
def IsTerminalFlow (tail head : E → V) (x : E → ℝ) : Prop :=
  (∀ e, 0 ≤ x e) ∧ ∀ v, (∃ e, head e = v) → (∃ e, tail e = v) →
    (incidenceMatrix tail head).mulVec x v = 0

/-- On a finite labeled network, a finite family of arc-simple terminal walks with
nonnegative real weights yields a nonnegative load balanced at every internal vertex.
The walks may revisit vertices; acyclicity is not needed. -/
theorem terminalFlow_edgeVolume {P : Type*} [Fintype P] (p : P → TerminalPath tail head)
    {w : P → ℝ} (hw : ∀ i, 0 ≤ w i) :
    IsTerminalFlow tail head (edgeVolume (fun i => (p i).edges) w) := by
  refine ⟨edgeVolume_nonneg _ hw, fun v ⟨i, hi⟩ ⟨j, hj⟩ => ?_⟩
  rw [incidenceMatrix_mulVec_edgeVolume (fun k => (p k).walk)]
  apply Finset.sum_eq_zero
  intro k _
  simp [show (p k).origin ≠ v from fun h => (p k).source i (hi.trans h.symm),
    show (p k).dest ≠ v from fun h => (p k).sink j (hj.trans h.symm)]

omit [Fintype V] [DecidableEq E] in
private theorem pos_on_fiber {x : E → ℝ} (hx : ∀ e, 0 ≤ x e) (a : E → V) (v : V) :
    0 < ∑ e ∈ Finset.univ.filter (fun e => a e = v), x e ↔ ∃ e, a e = v ∧ 0 < x e := by
  rw [Finset.sum_pos_iff_of_nonneg (fun e _ => hx e)]
  simp

/-- On a finite labeled network, at a vertex `v` with both an incoming and an outgoing arc, a
terminal flow is positive on some arc entering `v` if and only if it is positive on some arc
leaving `v`. -/
private theorem IsTerminalFlow.exists_pos_in_iff_out {x : E → ℝ}
    (hx : IsTerminalFlow tail head x) {v : V} (hin : ∃ e, head e = v) (hout : ∃ e, tail e = v) :
    (∃ e, head e = v ∧ 0 < x e) ↔ ∃ e, tail e = v ∧ 0 < x e := by
  have hb := hx.2 v hin hout
  rw [incidence_mulVec, sub_eq_zero] at hb
  rw [← pos_on_fiber hx.1 head v, ← pos_on_fiber hx.1 tail v, hb]

private theorem positive_route (rank : V → ℕ) (hr : ∀ e, rank (tail e) < rank (head e))
    {x : E → ℝ} (hx : IsTerminalFlow tail head x) (hpos : ∃ e, 0 < x e) :
    ∃ p : TerminalPath tail head, p.edges ≠ [] ∧ ∀ e ∈ p.edges, 0 < x e := by
  classical
  let S := Finset.univ.filter (fun e => 0 < x e)
  have hS : S.Nonempty := by simpa [S, Finset.Nonempty] using hpos
  obtain ⟨a, ha, hmin⟩ := S.exists_min_image (fun e => rank (tail e)) hS
  have ha' : 0 < x a := (Finset.mem_filter.mp ha).2
  have hs : ∀ i, head i ≠ tail a := by
    intro i hi
    obtain ⟨j, hj, hj'⟩ := (hx.exists_pos_in_iff_out ⟨i, hi⟩ ⟨a, rfl⟩).mpr ⟨a, rfl, ha'⟩
    have hle := hmin j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj'⟩)
    exact (hr j).not_ge (hj ▸ hle)
  let M := Finset.univ.sup rank
  have extend (b : E) (hb : 0 < x b) : ∃ t l, (∀ i, tail i ≠ t) ∧
      IsArcWalk tail head (head b) t l ∧ ∀ e ∈ l, 0 < x e := by
    generalize hn : M - rank (head b) = n
    induction n using Nat.strong_induction_on generalizing b with
    | ind n ih =>
      by_cases ht : ∃ i, tail i = head b
      · obtain ⟨j, hj, hj'⟩ := (hx.exists_pos_in_iff_out ⟨b, rfl⟩ ht).mp ⟨b, rfl, hb⟩
        have hlt : rank (head b) < rank (head j) := hj ▸ hr j
        have hle : rank (head j) ≤ M := Finset.le_sup (f := rank) (Finset.mem_univ _)
        obtain ⟨t, l, ht', hl, hp⟩ := ih (M - rank (head j)) (by omega) j hj' rfl
        exact ⟨t, j :: l, ht', walk_cons_mk hj hl, fun e he =>
          (List.mem_cons.mp he).elim (fun h => h ▸ hj') (hp e)⟩
      · exact ⟨head b, [], fun i hi => ht ⟨i, hi⟩, walk_nil, by simp⟩
  obtain ⟨t, l, ht, hw, hp⟩ := extend a ha'
  have hw' : IsArcWalk tail head (tail a) t (a :: l) := walk_cons_mk rfl hw
  exact ⟨⟨tail a, t, a :: l, hs, ht, hw', hw'.nodup_of_rank rank hr⟩, List.cons_ne_nil _ _,
    fun e he => (List.mem_cons.mp he).elim (fun h => h ▸ ha') (hp e)⟩

/-- On a finite network with strictly increasing vertex rank, each nonnegative real load
balanced wherever arcs both enter and leave is the traversal-count volume of a finite family
of positively weighted nonempty terminal paths. Its size is at most the number of initially positive
arcs; consequently the zero load admits the empty decomposition. For the general directed
path-and-cycle theorem see Ahuja, Magnanti and Orlin, *Network Flows* (1988), §2.1, Thm 2.1. -/
theorem exists_terminalPath_decomposition (rank : V → ℕ)
    (hr : ∀ e, rank (tail e) < rank (head e)) {x : E → ℝ} (hx : IsTerminalFlow tail head x) :
    ∃ (k : ℕ) (p : Fin k → TerminalPath tail head) (w : Fin k → ℝ),
      k ≤ (Finset.univ.filter (fun e => 0 < x e)).card ∧ (∀ i, 0 < w i ∧ (p i).edges ≠ []) ∧
        edgeVolume (fun i => (p i).edges) w = x := by
  classical
  generalize hn : (Finset.univ.filter (fun e => 0 < x e)).card = n
  induction n using Nat.strong_induction_on generalizing x with
  | ind n ih =>
    by_cases hpos : ∃ e, 0 < x e
    · obtain ⟨r, hrne, hp⟩ := positive_route rank hr hx hpos
      have hne : r.edges.toFinset.Nonempty := by simpa using hrne
      obtain ⟨a, ha, hm⟩ := r.edges.toFinset.exists_min_image x hne
      have ha' := List.mem_toFinset.mp ha
      let c : E → ℝ := fun e => (r.edges.count e : ℝ)
      let y : E → ℝ := x - x a • c
      have hcy (e : E) : y e = x e - x a * c e := rfl
      have hc (e : E) : c e = if e ∈ r.edges then 1 else 0 := by
        split_ifs with he
        · simp [c, List.count_eq_one_of_mem r.nodup he]
        · simp [c, List.count_eq_zero_of_not_mem he]
      have hy : IsTerminalFlow tail head y := by
        constructor
        · intro e
          rw [hcy, hc]
          split_ifs with he
          · simpa using sub_nonneg.mpr (hm e (List.mem_toFinset.mpr he))
          · simpa using hx.1 e
        · intro v hin hout
          have hc_bal : (incidenceMatrix tail head).mulVec c v = 0 := by
            convert (terminalFlow_edgeVolume (fun _ : Fin 1 => r) (w := fun _ => 1)
              (fun _ => zero_le_one)).2 v hin hout using 3
            funext e
            simp [edgeVolume, c]
          change ((incidenceMatrix tail head).mulVec (x - x a • c)) v = 0
          simp [Matrix.mulVec_sub, Matrix.mulVec_smul, hx.2 v hin hout, hc_bal]
      have hsub : Finset.univ.filter (fun e => 0 < y e) ⊆
          Finset.univ.filter (fun e => 0 < x e) := by
        intro e he
        have he' := (Finset.mem_filter.mp he).2
        rw [hcy] at he'
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          lt_of_lt_of_le he' (sub_le_self _ (mul_nonneg (hx.1 _) (Nat.cast_nonneg _)))⟩
      have hlt : (Finset.univ.filter (fun e => 0 < y e)).card < n := by
        rw [← hn]
        apply Finset.card_lt_card
        apply lt_of_le_of_ne hsub
        intro heq
        have hh : a ∈ Finset.univ.filter (fun e => 0 < y e) := heq ▸
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp a ha'⟩
        have hh' := (Finset.mem_filter.mp hh).2
        simp [hcy, hc, ha'] at hh'
      obtain ⟨k, p, w, hk, hw, he⟩ := ih _ hlt hy rfl
      refine ⟨k + 1, Fin.cons r p, Fin.cons (x a) w, by omega, ?_, ?_⟩
      · exact Fin.forall_fin_succ.mpr ⟨⟨hp a ha', hrne⟩, hw⟩
      · funext e
        have he' := congrFun he e
        simp only [edgeVolume, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
        change x a * c e + edgeVolume (fun i => (p i).edges) w e = x e
        rw [he', hcy]
        exact add_sub_cancel _ _
    · refine ⟨0, Fin.elim0, Fin.elim0, Nat.zero_le _, (fun i => Fin.elim0 i), ?_⟩
      funext e
      have hzero : x e = 0 := le_antisymm (le_of_not_gt (fun he => hpos ⟨e, he⟩)) (hx.1 e)
      simp [edgeVolume, hzero]

end MathlibExt.Combinatorics.Graph.ArcNetwork
