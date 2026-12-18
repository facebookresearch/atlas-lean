/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# DEGREE-BOUNDED CONNECTED SUBGRAPH belongs to NP

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the
Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT26]
DEGREE-BOUNDED CONNECTED SUBGRAPH.
-/
module

public import CSLibExt.Complexity.NPComplete.DegreeBoundedConnectedSubgraphDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Combinatorics.SimpleGraph.Metric

/-!
# DEGREE-BOUNDED CONNECTED SUBGRAPH belongs to NP

A certificate `(M, J, S, R)` for an instance `(n, E, d, K)` lists the selected edges `S` with their
positions `J` in `E`, which increase strictly and stay below the bound `M`, and one record
`(v, k, p, L)` for each vertex `v < n`, by increasing `v`: a depth `k`, a parent `p` and a list `L`
of edges. The check `check i C` asks that `d ≤ n`, `K ≠ 0` and `K ≤ |J|`; that each vertex other
than `0` has a record of its parent with a smaller depth and a selected edge joining it to the
parent, so that every vertex is reachable from `0`; and that each list `L` has at most `d` entries
and contains every selected edge at its vertex. The conditions of `WellFormed` on the edge list
alone are left to the GRAPH COLORING check
`MetaMathlibExt.Complexity.NPComplete.GraphColoring.Verification.gcCheck`, run on the instance
`(n, E, n)` with the edge list itself as the list of color pairs (`ok_self`).

* `check_sound`, `check_complete`: a passing certificate, on an edge list that the GRAPH COLORING
  check accepts, gives a well-formed feasible instance, and a well-formed feasible instance has a
  passing certificate, of at most `300 (|x| + 1)³` bits on an encoding `x`
  (`length_certificate_le`).
* `verify`: the check on bit strings, read on the raw input with the polynomial-time loops over
  frames of `Cslib.Complexity.PolynomialEncoding.FrameLoop` (`polyVerify`); `checkRaw_eq` relates
  it to `check`.
* `degreeBoundedConnectedSubgraph_mem_NP`: DEGREE-BOUNDED CONNECTED SUBGRAPH belongs to NP.

## Implementation notes

Strict increase (`ascending`) is checked on consecutive entries only, in one lockstep pass of a
list against its tail followed by the bound.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.DegreeBoundedConnectedSubgraph

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open Cslib.Complexity.Karp (edgeGraph)
open Cslib.Complexity.PolynomialEncoding.StreamScan (polyAppend polyDelimit polyPair)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)

/-! ### The check on decoded instances -/

/-- A vertex record `(v, k, p, L)`: the vertex `v`, its depth `k`, its parent `p`, and a list `L`
of edges. -/
private abbrev Rec := ℕ × ℕ × ℕ × List (ℕ × ℕ)

/-- A certificate `(M, J, S, R)`: a bound `M`, the positions `J` of the selected edges in the edge
list, the selected edges `S`, and the vertex records `R`. -/
private abbrev Certificate := ℕ × List ℕ × List (ℕ × ℕ) × List Rec

/-- The keys of `l` increase strictly, and the last key is below the key of `s`. -/
private def ascending {α : Type} (key : α → ℕ) (l : List α) (s : α) : Bool :=
  decide (l.length = (l.tail ++ [s]).length) &&
    (l.zip (l.tail ++ [s])).all fun p => decide (key p.1 < key p.2)

/-- The `j`-th selected edge is the edge at the `j`-th position of `J` in `E`. -/
private def aligned (E : List (ℕ × ℕ)) (J : List ℕ) (S : List (ℕ × ℕ)) : Bool :=
  decide (J.length = S.length) && (J.zip S).all fun p => decide (E[p.1]? = some p.2)

/-- A vertex record `r = (v, k, p, L)`: `v = 0`, or some record of `p` has a depth below `k` and
some selected edge joins `p` and `v`; `L` has at most `d` entries; and every selected edge at `v`
is listed in `L`. -/
private def recOk (R : List Rec) (S : List (ℕ × ℕ)) (d : ℕ) (r : Rec) : Bool :=
  (decide (r.1 = 0) ||
    (R.any (fun r' => decide (r'.1 = r.2.2.1) && decide (r'.2.1 < r.2.1)) &&
      S.any fun e => (decide (e.1 = r.2.2.1) && decide (e.2 = r.1)) ||
        (decide (e.1 = r.1) && decide (e.2 = r.2.2.1)))) &&
    !decide (d < r.2.2.2.length) &&
    S.all fun e => !(decide (e.1 = r.1) || decide (e.2 = r.1)) ||
      r.2.2.2.any fun l => decide (l.1 = e.1) && decide (l.2 = e.2)

/-- The check of a certificate against a decoded instance. -/
private def check (i : DegreeBoundedConnectedSubgraphInstance) (C : Certificate) : Bool :=
  !decide (i.1 < i.2.2.1) && !decide (i.2.2.2 = 0) && ascending id C.2.1 C.1 &&
    aligned i.2.1 C.2.1 C.2.2.1 && decide (i.2.2.2 < (C.2.1 ++ [C.1]).length) &&
    decide (C.2.2.2.length = i.1) && ascending (·.1) C.2.2.2 (i.1, 0, 0, []) &&
    C.2.2.2.all (recOk C.2.2.2 C.2.2.1 i.2.2.1)

/-! ### Facts about the decoded check -/

private theorem zip_all_iff {α : Type} (key : α → ℕ) (s : α) : ∀ (a : α) (t : List α),
    ((a :: t).zip (t ++ [s])).all (fun p => decide (key p.1 < key p.2)) = true ↔
      (a :: t ++ [s]).Pairwise fun x y => key x < key y
  | a, [] => by simp
  | a, b :: t => by
    have ih := zip_all_iff key s b t
    simp only [List.cons_append, List.zip_cons_cons, List.all_cons, Bool.and_eq_true,
      decide_eq_true_eq] at ih ⊢
    rw [ih, List.pairwise_cons (l := b :: (t ++ [s]))]
    constructor
    · rintro ⟨hab, hrest⟩
      refine ⟨fun y hy => ?_, hrest⟩
      rcases List.mem_cons.mp hy with rfl | hy
      · exact hab
      · exact hab.trans ((List.pairwise_cons.mp hrest).1 y hy)
    · rintro ⟨ha, hrest⟩
      exact ⟨ha b List.mem_cons_self, hrest⟩

private theorem ascending_iff {α : Type} (key : α → ℕ) (l : List α) (s : α) :
    ascending key l s = true ↔ l ≠ [] ∧ (l ++ [s]).Pairwise fun x y => key x < key y := by
  cases l with
  | nil => simp [ascending]
  | cons a t =>
    have hl : (a :: t).length = ((a :: t).tail ++ [s]).length := by simp
    simp only [ascending, hl, decide_true, Bool.true_and, ne_eq, reduceCtorEq, not_false_eq_true,
      true_and, List.tail_cons]
    exact zip_all_iff key s a t

/-- Selected edges at strictly increasing positions of `E` form a sublist of `E`. -/
private theorem sublist_of_aligned {E : List (ℕ × ℕ)} : ∀ {J : List ℕ} {S : List (ℕ × ℕ)},
    J.Pairwise (· < ·) → J.length = S.length → (∀ p ∈ J.zip S, E[p.1]? = some p.2) →
      ∀ k, (∀ j ∈ J, k ≤ j) → S.Sublist (E.drop k)
  | [], [], _, _, _, _, _ => List.nil_sublist _
  | [], _ :: _, _, h, _, _, _ => by simp at h
  | _ :: _, [], _, h, _, _, _ => by simp at h
  | j :: J, e :: S, hJ, hl, hz, k, hk => by
    have hj : E[j]? = some e := hz (j, e) (by simp)
    have hjl : j < E.length := (List.getElem?_eq_some_iff.mp hj).1
    have hej : E[j] = e := (List.getElem?_eq_some_iff.mp hj).2
    have hrest : S.Sublist (E.drop (j + 1)) :=
      sublist_of_aligned (List.pairwise_cons.mp hJ).2 (by simpa using hl)
        (fun p hp => hz p (by simp [hp])) (j + 1)
        (fun j' hj' => (List.pairwise_cons.mp hJ).1 j' hj')
    have hcons : (e :: S).Sublist (E.drop j) := by
      rw [List.drop_eq_getElem_cons hjl, hej]
      exact hrest.cons_cons e
    exact hcons.trans (List.drop_sublist_drop_left E (hk j (by simp)))

/-- The keys of records that increase strictly below `n`, `n` records in all, are all the
vertices below `n`. -/
private theorem keys_cover {R : List Rec} {n : ℕ}
    (hasc : (R ++ [(n, 0, 0, [])]).Pairwise fun x y : Rec => x.1 < y.1) (hlen : R.length = n)
    {u : ℕ} (hu : u < n) : ∃ r ∈ R, r.1 = u := by
  obtain ⟨hR, -, hlast⟩ := List.pairwise_append.mp hasc
  have hkeys : (R.map (·.1)).Pairwise (· < ·) := List.pairwise_map.mpr hR
  have hsub : R.map (·.1) ⊆ List.range n := by
    intro k hk
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hk
    exact List.mem_range.mpr (hlast r hr _ List.mem_cons_self)
  have hnd : (R.map (·.1)).Nodup := hkeys.imp Nat.ne_of_lt
  have hperm := (hnd.subperm hsub).perm_of_length_le (by simp [hlen])
  obtain ⟨r, hr, hru⟩ := List.mem_map.mp (hperm.mem_iff.mpr (List.mem_range.mpr hu))
  exact ⟨r, hr, hru⟩

/-- Every vertex with a record is reachable from `0`, by induction on its depth. -/
private theorem reach {n : ℕ} {R : List Rec} {S : List (ℕ × ℕ)} (hn : 0 < n)
    (hloop : ∀ e ∈ S, e.1 ≠ e.2) (hkey : ∀ r ∈ R, r.1 < n)
    (hR : ∀ r ∈ R, r.1 = 0 ∨ (∃ r' ∈ R, r'.1 = r.2.2.1 ∧ r'.2.1 < r.2.1) ∧
      ∃ e ∈ S, (e.1 = r.2.2.1 ∧ e.2 = r.1) ∨ (e.1 = r.1 ∧ e.2 = r.2.2.1))
    (r : Rec) (hr : r ∈ R) (h : r.1 < n) :
    (edgeGraph n S).Reachable ⟨0, hn⟩ ⟨r.1, h⟩ := by
  have key : ∀ k, ∀ r ∈ R, r.2.1 = k → ∀ h : r.1 < n,
      (edgeGraph n S).Reachable ⟨0, hn⟩ ⟨r.1, h⟩ := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro r hr hk h
      rcases hR r hr with h0 | ⟨⟨r', hr', hp, hlt⟩, e, he, hej⟩
      · have : (⟨r.1, h⟩ : Fin n) = ⟨0, hn⟩ := Fin.ext h0
        rw [this]
      · have hp' : r'.1 < n := hkey r' hr'
        have ih' := ih r'.2.1 (hk ▸ hlt) r' hr' rfl hp'
        have hadj : (edgeGraph n S).Adj ⟨r'.1, hp'⟩ ⟨r.1, h⟩ := by
          rw [edgeGraph, SimpleGraph.fromRel_adj]
          have hne := hloop e he
          rcases hej with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · refine ⟨fun hc => hne ?_, Or.inl ?_⟩
            · rw [h1, h2, ← hp]
              exact congrArg Fin.val hc
            · simpa [hp, ← h1, ← h2] using he
          · refine ⟨fun hc => hne ?_, Or.inr ?_⟩
            · rw [h1, h2, ← hp]
              exact (congrArg Fin.val hc).symm
            · simpa [hp, ← h1, ← h2] using he
        exact ih'.trans hadj.reachable
  exact key _ r hr rfl h

/-- A list of at most `d` edges that contains every edge of `S` at `v` bounds the degree of `v` by
`d`. -/
private theorem degree_le {n d : ℕ} {S L : List (ℕ × ℕ)} (v : Fin n)
    [Fintype ((edgeGraph n S).neighborSet v)] (hL : L.length ≤ d)
    (hcov : ∀ e ∈ S, (e.1 = v ∨ e.2 = v) → e ∈ L) : (edgeGraph n S).degree v ≤ d := by
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  let f : Fin n → ℕ × ℕ := fun u =>
    if ((v : ℕ), (u : ℕ)) ∈ S then ((v : ℕ), (u : ℕ)) else ((u : ℕ), (v : ℕ))
  have hadj : ∀ u, (edgeGraph n S).Adj v u ↔
      v ≠ u ∧ (((v : ℕ), (u : ℕ)) ∈ S ∨ ((u : ℕ), (v : ℕ)) ∈ S) := fun u => by
    rw [edgeGraph, SimpleGraph.fromRel_adj]
  calc ((edgeGraph n S).neighborFinset v).card ≤ L.toFinset.card := by
        refine Finset.card_le_card_of_injOn f (fun u hu => ?_) (fun u hu w hw huw => ?_)
        · have hu' := (hadj u).mp ((SimpleGraph.mem_neighborFinset _ _ _).mp hu)
          simp only [Finset.mem_coe, List.mem_toFinset]
          by_cases h : ((v : ℕ), (u : ℕ)) ∈ S
          · simp only [f, h, ite_true]
            exact hcov _ h (Or.inl rfl)
          · simp only [f, h, ite_false]
            exact hcov _ (hu'.2.resolve_left h) (Or.inr rfl)
        · have hu' := (hadj u).mp ((SimpleGraph.mem_neighborFinset _ _ _).mp hu)
          have hw' := (hadj w).mp ((SimpleGraph.mem_neighborFinset _ _ _).mp hw)
          have hvu : (v : ℕ) ≠ u := fun h => hu'.1 (Fin.ext h)
          have hvw : (v : ℕ) ≠ w := fun h => hw'.1 (Fin.ext h)
          apply Fin.ext
          simp only [f] at huw
          split_ifs at huw <;> simp only [Prod.mk.injEq] at huw <;> omega
    _ ≤ L.length := List.toFinset_card_le L
    _ ≤ d := hL

/-- **Soundness.** A passing certificate, on an edge list that the GRAPH COLORING check accepts,
gives a well-formed feasible instance. -/
private theorem check_sound {i : DegreeBoundedConnectedSubgraphInstance} {C : Certificate}
    (h : check i C = true) (hg : GraphColoring.WellFormed (i.1, i.2.1, i.1)) :
    WellFormed i ∧ DegreeBoundedConnectedSubgraphFeasible i := by
  obtain ⟨n, E, d, K⟩ := i
  obtain ⟨M, J, S, R⟩ := C
  obtain ⟨hnd, hE⟩ := hg
  simp only [check, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hdn, hK⟩, hJ⟩, hal⟩, hKJ⟩, hRn⟩, hRasc⟩, hR⟩ := h
  dsimp only at hdn hK hJ hal hKJ hRn hRasc hR hnd hE ⊢
  obtain ⟨-, hJasc⟩ := (ascending_iff _ _ _).mp hJ
  obtain ⟨hRne, hRasc'⟩ := (ascending_iff _ _ _).mp hRasc
  simp only [aligned, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hal
  have hJp : J.Pairwise (· < ·) := hJasc.sublist (List.sublist_append_left _ _)
  have hsub : S.Sublist E := by
    simpa using sublist_of_aligned hJp hal.1 hal.2 0 (fun j _ => Nat.zero_le j)
  have hSE : ∀ e ∈ S, e ∈ E := fun e he => hsub.subset he
  have hKS : K ≤ S.length := by
    simp only [List.length_append, List.length_singleton] at hKJ
    omega
  have hn : 0 < n := by
    rw [← hRn]
    exact List.length_pos_of_ne_nil hRne
  have hkey : ∀ r ∈ R, r.1 < n := fun r hr =>
    (List.pairwise_append.mp hRasc').2.2 r hr _ List.mem_cons_self
  have hcover : ∀ u < n, ∃ r ∈ R, r.1 = u := fun u hu => keys_cover hRasc' hRn hu
  have hloop : ∀ e ∈ S, e.1 ≠ e.2 := fun e he => (hE e (hSE e he)).2.2.1
  -- Read each record's conditions.
  have hR' : ∀ r ∈ R, (r.1 = 0 ∨ (∃ r' ∈ R, r'.1 = r.2.2.1 ∧ r'.2.1 < r.2.1) ∧
      ∃ e ∈ S, (e.1 = r.2.2.1 ∧ e.2 = r.1) ∨ (e.1 = r.1 ∧ e.2 = r.2.2.1)) ∧
      r.2.2.2.length ≤ d ∧ ∀ e ∈ S, (e.1 = r.1 ∨ e.2 = r.1) → e ∈ r.2.2.2 := by
    intro r hr
    have := hR r hr
    simp only [recOk, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true,
      Bool.not_eq_true', decide_eq_false_iff_not, not_lt, List.all_eq_true, Bool.not_or] at this
    obtain ⟨⟨hc, hL⟩, hcov⟩ := this
    refine ⟨?_, hL, fun e he hev => ?_⟩
    · rcases hc with hc | ⟨⟨r', hr', h1, h2⟩, e, he, he'⟩
      · exact Or.inl hc
      · refine Or.inr ⟨⟨r', hr', h1, h2⟩, e, he, ?_⟩
        simpa only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] using he'
    · rcases hcov e he with h | ⟨l, hl, h1, h2⟩
      · exact absurd hev (not_or.mpr h)
      · rwa [show e = l from Prod.ext h1.symm h2.symm]
  simp only [WellFormed, DegreeBoundedConnectedSubgraphFeasible]
  refine ⟨⟨⟨hnd, hE⟩, by omega, Nat.pos_of_ne_zero hK, hKS.trans hsub.length_le⟩,
    S, hsub, hKS, ?_, fun v => ?_⟩
  · have hreach : ∀ u : Fin n, (edgeGraph n S).Reachable ⟨0, hn⟩ u := by
      intro u
      obtain ⟨r, hr, hru⟩ := hcover u u.isLt
      have := reach hn hloop hkey (fun r hr => (hR' r hr).1) r hr (hru ▸ u.isLt)
      have hu : (⟨r.1, hru ▸ u.isLt⟩ : Fin n) = u := Fin.ext hru
      rwa [hu] at this
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    exact ⟨fun u w => (hreach u).symm.trans (hreach w)⟩
  · obtain ⟨r, hr, hrv⟩ := hcover v v.isLt
    obtain ⟨-, hL, hcov⟩ := hR' r hr
    classical
    exact degree_le v hL (fun e he hev => hcov e he (by rwa [hrv]))

/-- A vertex other than `v₀` of a connected graph has a neighbour closer to `v₀`. -/
private theorem exists_parent {V : Type} {G : SimpleGraph V} (hG : G.Connected) {v₀ u : V}
    (hu : u ≠ v₀) : ∃ w, G.Adj u w ∧ G.dist v₀ w < G.dist v₀ u := by
  obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist u v₀
  cases p with
  | nil => exact absurd rfl hu
  | cons h q =>
    refine ⟨_, h, ?_⟩
    rw [SimpleGraph.dist_comm, SimpleGraph.dist_comm (u := v₀)]
    calc G.dist _ v₀ ≤ q.length := SimpleGraph.dist_le q
      _ < (SimpleGraph.Walk.cons h q).length := by simp
      _ = G.dist u v₀ := hp

/-- In an edge list without repeated edges, reversed edges or loops, the edges at `u` are at most
as many as the neighbours of `u`. -/
private theorem length_filter_le_degree {n : ℕ} {es : List (ℕ × ℕ)} (hnd : es.Nodup)
    (hes : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ es) (u : Fin n)
    [Fintype ((edgeGraph n es).neighborSet u)] :
    (es.filter fun e => decide (e.1 = (u : ℕ)) || decide (e.2 = (u : ℕ))).length ≤
      (edgeGraph n es).degree u := by
  classical
  have hLnd := hnd.filter (fun e : ℕ × ℕ => decide (e.1 = (u : ℕ)) || decide (e.2 = (u : ℕ)))
  rw [← List.toFinset_card_of_nodup hLnd, ← SimpleGraph.card_neighborFinset_eq_degree,
    ← Finset.card_map Fin.valEmbedding]
  have hadj : ∀ w : Fin n, (edgeGraph n es).Adj u w ↔
      u ≠ w ∧ (((u : ℕ), (w : ℕ)) ∈ es ∨ ((w : ℕ), (u : ℕ)) ∈ es) := fun w => by
    rw [edgeGraph, SimpleGraph.fromRel_adj]
  refine Finset.card_le_card_of_injOn (fun e => if e.1 = u then e.2 else e.1)
    (fun e he => ?_) (fun e he e' he' hee => ?_)
  · simp only [Finset.mem_coe, List.mem_toFinset, List.mem_filter, Bool.or_eq_true,
      decide_eq_true_eq] at he
    obtain ⟨he, hu⟩ := he
    obtain ⟨h1, h2, hne, -⟩ := hes e he
    simp only [Finset.coe_map, Fin.valEmbedding_apply, Set.mem_image, Finset.mem_coe,
      SimpleGraph.mem_neighborFinset]
    by_cases heu : e.1 = u
    · refine ⟨⟨e.2, h2⟩, (hadj _).mpr ⟨fun h => hne ?_, Or.inl ?_⟩, by simp [heu]⟩
      · rw [heu]
        exact congrArg Fin.val h
      · simpa [← heu] using he
    · have heu2 : e.2 = u := hu.resolve_left heu
      refine ⟨⟨e.1, h1⟩, (hadj _).mpr ⟨fun h => heu ?_, Or.inr ?_⟩, by simp [heu]⟩
      · exact (congrArg Fin.val h).symm
      · simpa [← heu2] using he
  · simp only [Finset.mem_coe, List.mem_toFinset, List.mem_filter, Bool.or_eq_true,
      decide_eq_true_eq] at he he'
    obtain ⟨he, hu⟩ := he
    obtain ⟨he', hu'⟩ := he'
    have hrev := (hes e he).2.2.2
    have hrev' := (hes e' he').2.2.2
    dsimp only at hee
    obtain ⟨a, b⟩ := e
    obtain ⟨a', b'⟩ := e'
    dsimp only at hu hu' hee hrev hrev' ⊢
    by_cases ha : a = u <;> by_cases ha' : a' = u <;> simp only [ha, ha', ite_true, ite_false]
      at hee
    · rw [ha, ha', hee]
    · exact absurd (show (b, a) ∈ es by rw [hee, ha, ← hu'.resolve_left ha']; exact he') hrev
    · exact absurd (show (b', a') ∈ es by rw [← hee, ha', ← hu.resolve_left ha]; exact he) hrev'
    · rw [hee, hu.resolve_left ha, hu'.resolve_left ha']

/-- A connected spanning graph of an edge list `es` on `n` vertices has `n ≤ 2 |es| + 1`: with at
least two vertices, every vertex lies on an edge. -/
private theorem le_of_connected {n : ℕ} {es : List (ℕ × ℕ)} (h : (edgeGraph n es).Connected) :
    n ≤ 2 * es.length + 1 := by
  classical
  by_cases hn : n ≤ 1
  · omega
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr (by omega)
  have hcov : Finset.range n ⊆ (es.flatMap fun e => [e.1, e.2]).toFinset := by
    intro v hv
    obtain ⟨u, hu⟩ := h.preconnected.exists_adj_of_nontrivial ⟨v, Finset.mem_range.mp hv⟩
    rw [edgeGraph, SimpleGraph.fromRel_adj] at hu
    simp only [List.mem_toFinset, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
    rcases hu.2 with he | he
    · exact ⟨_, he, Or.inl rfl⟩
    · exact ⟨_, he, Or.inr rfl⟩
  have hlen : ∀ l : List (ℕ × ℕ), (l.flatMap fun e => [e.1, e.2]).length = 2 * l.length := by
    intro l
    induction l with
    | nil => rfl
    | cons e l ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil, ih]
      omega
  have h1 := Finset.card_le_card hcov
  have h2 := List.toFinset_card_le (es.flatMap fun e => [e.1, e.2])
  rw [Finset.card_range] at h1
  rw [hlen] at h2
  omega

/-- **Completeness.** A well-formed feasible instance has a passing certificate, with entries
bounded as the length bound needs. -/
private theorem check_complete {i : DegreeBoundedConnectedSubgraphInstance} (hw : WellFormed i)
    (hf : DegreeBoundedConnectedSubgraphFeasible i) :
    ∃ C : Certificate, check i C = true ∧ C.1 = i.2.1.length ∧
      (∀ j ∈ C.2.1, j < i.2.1.length) ∧ C.2.1.length ≤ i.2.1.length ∧ C.2.2.1.Sublist i.2.1 ∧
      C.2.2.2.length = i.1 ∧
      (∀ r ∈ C.2.2.2, r.1 < i.1 ∧ r.2.1 < i.1 ∧ r.2.2.1 < i.1 ∧ r.2.2.2.Sublist i.2.1) ∧
      i.1 ≤ 2 * i.2.1.length + 1 := by
  classical
  obtain ⟨n, E, d, K⟩ := i
  obtain ⟨⟨hnd, hE⟩, hdn, hK, hKE⟩ := hw
  obtain ⟨es, hsub, hKes, hconn, hdeg⟩ := hf
  dsimp only at hnd hE hdn hK hKE hsub hKes hconn hdeg ⊢
  have hn : 0 < n := Fin.pos_iff_nonempty.mpr hconn.nonempty
  have hesnd : es.Nodup := hnd.sublist hsub
  have hes : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ es := fun e he =>
    have h := hE e (hsub.subset he)
    ⟨h.1, h.2.1, h.2.2.1, fun h' => h.2.2.2 (hsub.subset h')⟩
  obtain ⟨is, hesis, hisp⟩ := List.sublist_eq_map_getElem hsub
  have hadj : ∀ u w : Fin n, (edgeGraph n es).Adj u w ↔
      u ≠ w ∧ (((u : ℕ), (w : ℕ)) ∈ es ∨ ((w : ℕ), (u : ℕ)) ∈ es) := fun u w => by
    rw [edgeGraph, SimpleGraph.fromRel_adj]
  let v₀ : Fin n := ⟨0, hn⟩
  let par : Fin n → Fin n := fun u =>
    if h : u = v₀ then v₀ else Classical.choose (exists_parent hconn h)
  let recOf : Fin n → Rec := fun u => ((u : ℕ), (edgeGraph n es).dist v₀ u, (par u : ℕ),
    es.filter fun e => decide (e.1 = u) || decide (e.2 = u))
  have hkeys : ((List.finRange n).map recOf).map (·.1) = List.range n := by
    rw [List.map_map]
    exact List.map_coe_finRange_eq_range
  have hdist : ∀ u : Fin n, (edgeGraph n es).dist v₀ u < n := fun u => by
    obtain ⟨p, hp, hpl⟩ := (hconn.preconnected v₀ u).exists_path_of_dist
    rw [← hpl]
    simpa using hp.length_lt
  have hlen : is.length = es.length := by simp [hesis]
  refine ⟨(E.length, is.map (·.val), es, (List.finRange n).map recOf), ?_, rfl,
    fun j hj => ?_, by simpa [hlen] using hsub.length_le, hsub, by simp, fun r hr => ?_,
    (le_of_connected hconn).trans (by have := hsub.length_le; omega)⟩
  · simp only [check, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, not_lt,
      decide_eq_true_eq, List.all_eq_true]
    refine ⟨⟨⟨⟨⟨⟨⟨hdn, by omega⟩, ?_⟩, ?_⟩, ?_⟩, by simp⟩, ?_⟩, fun r hr => ?_⟩
    · -- the positions increase and stay below `|E|`
      rw [ascending_iff]
      refine ⟨fun h => ?_, List.pairwise_append.mpr ⟨?_, by simp, ?_⟩⟩
      · have : es.length = 0 := by simpa [hesis] using h
        omega
      · exact List.pairwise_map.mpr hisp
      · intro a ha b hb
        obtain ⟨j, -, rfl⟩ := List.mem_map.mp ha
        rw [List.mem_singleton.mp hb]
        exact j.isLt
    · -- the selected edges are the edges at those positions
      simp only [aligned, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
      refine ⟨by simp [hesis], fun p hp => ?_⟩
      rw [hesis, List.zip_map'] at hp
      obtain ⟨j, -, rfl⟩ := List.mem_map.mp hp
      simp
    · simp only [List.length_append, List.length_map, List.length_singleton]
      omega
    · -- the records increase in their vertices, which stay below `n`
      rw [ascending_iff]
      refine ⟨List.ne_nil_of_length_pos (by simpa using hn), List.pairwise_map.mp ?_⟩
      rw [List.map_append, hkeys]
      exact List.pairwise_append.mpr ⟨List.pairwise_lt_range, by simp,
        fun a ha b hb => by rw [List.mem_singleton.mp hb]; exact List.mem_range.mp ha⟩
    · -- each record passes
      obtain ⟨u, -, rfl⟩ := List.mem_map.mp hr
      simp only [recOk, recOf, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
        List.any_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, not_lt, List.all_eq_true]
      refine ⟨⟨?_, ?_⟩, fun e he => ?_⟩
      · by_cases hu : u = v₀
        · exact Or.inl (by rw [hu])
        · right
          have hspec := Classical.choose_spec (exists_parent hconn hu)
          have hpar : par u = Classical.choose (exists_parent hconn hu) := by simp [par, hu]
          rw [hpar]
          refine ⟨⟨recOf (Classical.choose (exists_parent hconn hu)),
            List.mem_map.mpr ⟨_, List.mem_finRange _, rfl⟩, rfl, hspec.2⟩, ?_⟩
          obtain ⟨hne, hmem⟩ := (hadj _ _).mp hspec.1
          rcases hmem with hmem | hmem
          · exact ⟨_, hmem, Or.inr (by simp)⟩
          · exact ⟨_, hmem, Or.inl (by simp)⟩
      · exact (length_filter_le_degree hesnd hes u).trans (hdeg u)
      · by_cases hev : e.1 = u ∨ e.2 = u
        · right
          refine ⟨e, List.mem_filter.mpr ⟨he, by simpa using hev⟩, rfl, rfl⟩
        · left
          simpa using hev
  · obtain ⟨j', -, rfl⟩ := List.mem_map.mp hj
    exact j'.isLt
  · obtain ⟨u, -, rfl⟩ := List.mem_map.mp hr
    exact ⟨u.isLt, hdist u, (par u).isLt, List.filter_sublist.trans hsub⟩

-- Other membership proofs that leave the conditions on an edge list to the GRAPH COLORING verifier
-- need the same step; it stays private here so that it can move to one shared lemma later.
/-- On a well-formed edge list, the GRAPH COLORING check passes with each vertex colored by itself:
the edge list is its own list of color pairs. -/
private theorem ok_self {n : ℕ} {E : List (ℕ × ℕ)} (h : GraphColoring.WellFormed (n, E, n)) :
    GraphColoring.Verification.ok n n E E = true := by
  obtain ⟨hnd, hE⟩ := h
  dsimp only at hnd hE
  have hrecs : GraphColoring.Verification.recs E E = E.map fun e => (e.1, e.2, e.1, e.2) := by
    simp [GraphColoring.Verification.recs, List.zipWith_self]
  simp only [GraphColoring.Verification.ok, hrecs, beq_self_eq_true, Bool.true_and,
    Bool.and_eq_true, List.all_eq_true, List.mem_map]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · cases n <;> simp
  · rintro _ ⟨e, he, rfl⟩
    obtain ⟨h1, h2, hne, -⟩ := hE e he
    exact (GraphColoring.Verification.single_iff n n _).mpr ⟨h1, h2, h1, h2, hne, hne⟩
  · rw [GraphColoring.Verification.allPairs_iff, List.pairwise_map]
    refine hnd.imp_of_mem fun {e f} he hf hef => ?_
    rw [GraphColoring.Verification.pairOk_iff]
    refine ⟨fun h => hef (Prod.ext h.1 h.2), fun h => (hE e he).2.2.2 ?_, fun h => h, fun h => h,
      fun h => h, fun h => h⟩
    rw [show (e.2, e.1) = f from Prod.ext h.2 h.1]
    exact hf

/-! ### The check on raw bit strings -/

/-- `a < b` for binary naturals `a` and `b`, read on `delimit c ++ delimit a ++ b`. -/
private def ltRaw (_c a b : List Bool) : Bool :=
  decide (decodeNat a < decodeNat b)

/-- The vertex of the record `r` is below that of the record `r'`, read on
`delimit c ++ delimit r ++ r'`. -/
private def keyLtRaw (_c r r' : List Bool) : Bool :=
  decide (decodeNat (firstFrame r) < decodeNat (firstFrame r'))

/-- The edge `e` is the edge at position `j` of the edge list `E`, read on
`delimit E ++ delimit j ++ e`. -/
private def alignRaw (E j e : List Bool) : Bool :=
  frameLt j E && (decide (decodeNat (firstFrame e) = decodeNat (firstFrame (frameAt j E))) &&
    decide (decodeNat (afterFrame e) = decodeNat (afterFrame (frameAt j E))))

/-- A record `r'` of the vertex `p` with a depth below `k`, read on
`delimit (delimit p ++ k) ++ r'`. -/
private def lowerRaw (c r' : List Bool) : Bool :=
  decide (decodeNat (firstFrame r') = decodeNat (firstFrame c)) &&
    decide (decodeNat (firstFrame (afterFrame r')) < decodeNat (afterFrame c))

/-- An edge `e` that joins `p` and `v`, read on `delimit (delimit p ++ v) ++ e`. -/
private def joinsRaw (c e : List Bool) : Bool :=
  (decide (decodeNat (firstFrame e) = decodeNat (firstFrame c)) &&
      decide (decodeNat (afterFrame e) = decodeNat (afterFrame c))) ||
    (decide (decodeNat (firstFrame e) = decodeNat (afterFrame c)) &&
      decide (decodeNat (afterFrame e) = decodeNat (firstFrame c)))

/-- An edge `l` equal to the edge `e`, read on `delimit e ++ l`. -/
private def edgeEqRaw (e l : List Bool) : Bool :=
  decide (decodeNat (firstFrame l) = decodeNat (firstFrame e)) &&
    decide (decodeNat (afterFrame l) = decodeNat (afterFrame e))

/-- An edge `e` that, if it touches `v`, is listed in `L`, read on
`delimit (delimit v ++ L) ++ e`. -/
private def coveredRaw (c e : List Bool) : Bool :=
  !(decide (decodeNat (firstFrame e) = decodeNat (firstFrame c)) ||
      decide (decodeNat (afterFrame e) = decodeNat (firstFrame c))) ||
    anyF edgeEqRaw e (afterFrame c)

/-- A vertex record `r`, read on `delimit (delimit R ++ delimit S ++ d) ++ r`. -/
private def recOkRaw (c r : List Bool) : Bool :=
  ((firstFrame r).isEmpty ||
    (anyF lowerRaw (delimit (firstFrame (afterFrame (afterFrame r))) ++ firstFrame (afterFrame r))
        (firstFrame c) &&
      anyF joinsRaw (delimit (firstFrame (afterFrame (afterFrame r))) ++ firstFrame r)
        (firstFrame (afterFrame c)))) &&
    !frameLt (afterFrame (afterFrame c)) (afterFrame (afterFrame (afterFrame r))) &&
    allF coveredRaw (delimit (firstFrame r) ++ afterFrame (afterFrame (afterFrame r)))
      (firstFrame (afterFrame c))

/-- The check on a raw instance `x` and a raw certificate `w`. -/
private def checkRaw (x w : List Bool) : Bool :=
  !decide (decodeNat (firstFrame x) < decodeNat (firstFrame (afterFrame (afterFrame x)))) &&
    !(afterFrame (afterFrame (afterFrame x))).isEmpty &&
    all2 ltRaw [] (firstFrame (afterFrame w))
      (afterFrame (firstFrame (afterFrame w)) ++ delimit (firstFrame w)) &&
    all2 alignRaw (firstFrame (afterFrame x)) (firstFrame (afterFrame w))
      (firstFrame (afterFrame (afterFrame w))) &&
    frameLt (afterFrame (afterFrame (afterFrame x)))
      (firstFrame (afterFrame w) ++ delimit (firstFrame w)) &&
    frameCountEq (firstFrame x) (afterFrame (afterFrame (afterFrame w))) &&
    all2 keyLtRaw [] (afterFrame (afterFrame (afterFrame w)))
      (afterFrame (afterFrame (afterFrame (afterFrame w))) ++
        delimit (delimit (firstFrame x) ++ (delimit [] ++ (delimit [] ++ [])))) &&
    allF recOkRaw (delimit (afterFrame (afterFrame (afterFrame w))) ++
        (delimit (firstFrame (afterFrame (afterFrame w))) ++
          firstFrame (afterFrame (afterFrame x))))
      (afterFrame (afterFrame (afterFrame w)))

/-- The GRAPH COLORING instance `(n, E, n)` of a raw instance `x`. -/
private def gcRaw (x : List Bool) : List Bool :=
  delimit (firstFrame x) ++ (delimit (firstFrame (afterFrame x)) ++ firstFrame x)

/-- **The verifier.** The instance and the certificate decode, the check passes, and the GRAPH
COLORING check accepts the edge list on the instance `(n, E, n)`, with the edge list as colors. -/
private def verify (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := DegreeBoundedConnectedSubgraphInstance) q.1).isSome &&
    (bitDecode (α := Certificate) q.2).isSome && checkRaw q.1 q.2 &&
    GraphColoring.Verification.gcCheck (gcRaw q.1) (firstFrame (afterFrame q.1))

/-! ### The raw check reads the decoded instance -/

private theorem decodeNat_eq_of_decode {p : List Bool} {n : ℕ}
    (h : bitDecode (α := ℕ) p = some n) : decodeNat p = n :=
  Option.some.inj h

private theorem isEmpty_eq (p : List Bool) : p.isEmpty = decide (decodeNat p = 0) := by
  rw [Bool.eq_iff_iff, decide_eq_true_eq, decodeNat_eq_zero_iff, List.isEmpty_iff]

private theorem decode_pack {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {p r : List Bool} {a : α} {b : β} (hp : bitDecode p = some a) (hr : bitDecode r = some b) :
    bitDecode (α := α × β) (delimit p ++ r) = some (a, b) := by
  change (match undelimit (delimit p ++ r) with
    | none => none
    | some (block, rest) => match bitDecode (α := α) block, bitDecode (α := β) rest with
      | some a, some b => some (a, b)
      | _, _ => none) = _
  rw [undelimit_delimit]
  simp [hp, hr]

private theorem decode_tail {α : Type} [BitstringEncoding α] {x : List Bool} {l : List α}
    (h : bitDecode (α := List α) x = some l) :
    bitDecode (α := List α) (afterFrame x) = some l.tail := by
  change (undelimitBlocks x).bind (List.mapM bitDecode) = some l at h
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp h
  have hx := Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hb
  have hf := List.mapM_eq_some_iff_forall₂.mp hm
  change (undelimitBlocks (afterFrame x)).bind (List.mapM bitDecode) = some l.tail
  cases hf with
  | nil =>
    rw [hx]
    rfl
  | cons hba hrest =>
    rw [hx, List.map_cons, List.flatten_cons, afterFrame_delimit, undelimitBlocks_flatten_delimit]
    exact List.mapM_eq_some_iff_forall₂.mpr hrest

private theorem decode_snoc {α : Type} [BitstringEncoding α] {x p : List Bool} {l : List α}
    {a : α} (h : bitDecode (α := List α) x = some l) (hp : bitDecode (α := α) p = some a) :
    bitDecode (α := List α) (x ++ delimit p) = some (l ++ [a]) := by
  change (undelimitBlocks x).bind (List.mapM bitDecode) = some l at h
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp h
  have hx := Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hb
  change (undelimitBlocks (x ++ delimit p)).bind (List.mapM bitDecode) = some (l ++ [a])
  have he : x ++ delimit p = ((bs ++ [p]).map delimit).flatten := by simp [hx]
  rw [he, undelimitBlocks_flatten_delimit]
  simp [List.mapM_append, hm, hp]

private theorem ltRaw_decode {J : List ℕ} {M : ℕ} {Jr Mr : List Bool}
    (hJ : bitDecode Jr = some J) (hM : bitDecode (α := ℕ) Mr = some M) :
    all2 ltRaw [] Jr (afterFrame Jr ++ delimit Mr) = ascending id J M := by
  rw [all2_decode hJ (decode_snoc (decode_tail hJ) hM) (Q := fun a b => decide (id a < id b))]
  · rfl
  · intro a b j j' ha hb
    simp [ltRaw, decodeNat_eq_of_decode ha, decodeNat_eq_of_decode hb]

private theorem alignRaw_eq {Er j e : List Bool} {E : List (ℕ × ℕ)} {j' : ℕ} {e' : ℕ × ℕ}
    (hE : bitDecode Er = some E) (hj : bitDecode (α := ℕ) j = some j')
    (he : bitDecode e = some e') : alignRaw Er j e = decide (E[j']? = some e') := by
  obtain ⟨he₁, he₂⟩ := decode_pair_fields (a := e'.1) (b := e'.2) he
  have hjj := decodeNat_eq_of_decode hj
  subst hjj
  simp only [alignRaw, frameLt_decode hE, decodeNat_eq_of_decode he₁, decodeNat_eq_of_decode he₂]
  by_cases hlt : decodeNat j < E.length
  · have hfa := frameAt_decode hE hlt
    obtain ⟨hf₁, hf₂⟩ := decode_pair_fields (a := E[decodeNat j].1) (b := E[decodeNat j].2) hfa
    rw [decodeNat_eq_of_decode hf₁, decodeNat_eq_of_decode hf₂, List.getElem?_eq_getElem hlt]
    simp only [hlt, decide_true, Bool.true_and, Option.some.injEq]
    rw [Bool.eq_iff_iff]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨h1, h2⟩
      exact Prod.ext h1.symm h2.symm
    · rintro rfl
      exact ⟨rfl, rfl⟩
  · simp [hlt]

private theorem recOkRaw_eq {Rr Sr D r : List Bool} {R : List Rec} {S : List (ℕ × ℕ)} {d : ℕ}
    {rec : Rec} (hR : bitDecode Rr = some R) (hS : bitDecode Sr = some S)
    (hD : bitDecode (α := ℕ) D = some d) (hr : bitDecode r = some rec) :
    recOkRaw (delimit Rr ++ (delimit Sr ++ D)) r = recOk R S d rec := by
  obtain ⟨v, k, p, L⟩ := rec
  obtain ⟨hv, hr₁⟩ := decode_pair_fields hr
  obtain ⟨hk, hr₂⟩ := decode_pair_fields hr₁
  obtain ⟨hp, hL⟩ := decode_pair_fields hr₂
  simp only [recOkRaw, firstFrame_delimit, afterFrame_delimit, recOk, isEmpty_eq,
    decodeNat_eq_of_decode hv, frameLt_decode hL, decodeNat_eq_of_decode hD]
  rw [anyF_decode hR (Q := fun r' => decide (r'.1 = p) && decide (r'.2.1 < k)),
    anyF_decode hS (Q := fun e => (decide (e.1 = p) && decide (e.2 = v)) ||
      (decide (e.1 = v) && decide (e.2 = p))),
    allF_decode hS (Q := fun e => !(decide (e.1 = v) || decide (e.2 = v)) ||
      L.any fun l => decide (l.1 = e.1) && decide (l.2 = e.2))]
  · intro e e' he
    obtain ⟨he₁, he₂⟩ := decode_pair_fields (a := e'.1) (b := e'.2) he
    simp only [coveredRaw, firstFrame_delimit, afterFrame_delimit, decodeNat_eq_of_decode he₁,
      decodeNat_eq_of_decode he₂, decodeNat_eq_of_decode hv]
    rw [anyF_decode hL (Q := fun l => decide (l.1 = e'.1) && decide (l.2 = e'.2))]
    intro l l' hl
    obtain ⟨hl₁, hl₂⟩ := decode_pair_fields (a := l'.1) (b := l'.2) hl
    simp only [edgeEqRaw, decodeNat_eq_of_decode hl₁, decodeNat_eq_of_decode hl₂,
      decodeNat_eq_of_decode he₁, decodeNat_eq_of_decode he₂]
  · intro e e' he
    obtain ⟨he₁, he₂⟩ := decode_pair_fields (a := e'.1) (b := e'.2) he
    simp only [joinsRaw, firstFrame_delimit, afterFrame_delimit, decodeNat_eq_of_decode he₁,
      decodeNat_eq_of_decode he₂, decodeNat_eq_of_decode hv, decodeNat_eq_of_decode hp]
  · intro r' rec' hr'
    obtain ⟨v', k', p', L'⟩ := rec'
    obtain ⟨hv', hr'₁⟩ := decode_pair_fields hr'
    obtain ⟨hk', -⟩ := decode_pair_fields hr'₁
    simp only [lowerRaw, firstFrame_delimit, afterFrame_delimit, decodeNat_eq_of_decode hv',
      decodeNat_eq_of_decode hk', decodeNat_eq_of_decode hp, decodeNat_eq_of_decode hk]

/-- On a decoded instance and certificate, the raw check is the check. -/
private theorem checkRaw_eq {x w : List Bool} {i : DegreeBoundedConnectedSubgraphInstance}
    {C : Certificate} (hx : bitDecode x = some i) (hw : bitDecode w = some C) :
    checkRaw x w = check i C := by
  obtain ⟨n, E, d, K⟩ := i
  obtain ⟨M, J, S, R⟩ := C
  obtain ⟨hN, hx₁⟩ := decode_pair_fields hx
  obtain ⟨hE, hx₂⟩ := decode_pair_fields hx₁
  obtain ⟨hD, hK⟩ := decode_pair_fields hx₂
  obtain ⟨hM, hw₁⟩ := decode_pair_fields hw
  obtain ⟨hJ, hw₂⟩ := decode_pair_fields hw₁
  obtain ⟨hS, hR⟩ := decode_pair_fields hw₂
  have hsent : bitDecode (α := Rec) (delimit (firstFrame x) ++ (delimit [] ++ (delimit [] ++ [])))
      = some (n, 0, 0, []) :=
    decode_pack hN (decode_pack rfl (decode_pack rfl rfl))
  simp only [checkRaw, check, isEmpty_eq, decodeNat_eq_of_decode hN, decodeNat_eq_of_decode hD,
    decodeNat_eq_of_decode hK, ltRaw_decode hJ hM, frameLt_decode (decode_snoc hJ hM),
    frameCountEq_decode hR]
  rw [all2_decode hJ hS (Q := fun (j : ℕ) (e : ℕ × ℕ) => decide (E[j]? = some e))
      (fun j e j' e' hj he => alignRaw_eq hE hj he),
    all2_decode hR (decode_snoc (decode_tail hR) hsent) (Q := fun r r' => decide (r.1 < r'.1))
      (fun r r' a b hr hr' => by
        simp [keyLtRaw, decodeNat_eq_of_decode (decode_pair_fields (a := a.1) (b := a.2) hr).1,
          decodeNat_eq_of_decode (decode_pair_fields (a := b.1) (b := b.2) hr').1]),
    allF_decode hR (fun r rec hr => recOkRaw_eq hR hS hD hr)]
  rfl

/-- On a decoded instance, the GRAPH COLORING check reads the instance `(n, E, n)` with the edge
list as colors. -/
private theorem gcCheck_eq {x : List Bool} {i : DegreeBoundedConnectedSubgraphInstance}
    (hx : bitDecode x = some i) :
    GraphColoring.Verification.gcCheck (gcRaw x) (firstFrame (afterFrame x)) =
      GraphColoring.Verification.ok i.1 i.1 i.2.1 i.2.1 := by
  obtain ⟨n, E, d, K⟩ := i
  obtain ⟨hN, hx₁⟩ := decode_pair_fields hx
  obtain ⟨hE, -⟩ := decode_pair_fields hx₁
  have hg : bitDecode (α := GraphColoring.GraphColoringInstance) (gcRaw x) = some (n, E, n) :=
    decode_pack hN (decode_pack hE hN)
  simp [GraphColoring.Verification.gcCheck, hg, hE]

private theorem verify_of_decode {x w : List Bool} {i : DegreeBoundedConnectedSubgraphInstance}
    {C : Certificate} (hx : bitDecode x = some i) (hw : bitDecode w = some C) :
    verify (x, w) = (check i C && GraphColoring.Verification.ok i.1 i.1 i.2.1 i.2.1) := by
  simp [verify, hx, hw, checkRaw_eq hx hw, gcCheck_eq hx]

private theorem verify_of_decode_none_left {x : List Bool}
    (hx : bitDecode (α := DegreeBoundedConnectedSubgraphInstance) x = none) (w : List Bool) :
    verify (x, w) = false := by
  simp [verify, hx]

private theorem verify_of_decode_none_right {w : List Bool}
    (hw : bitDecode (α := Certificate) w = none) (x : List Bool) : verify (x, w) = false := by
  simp [verify, hw]

/-! ### The verifier is polynomial-time -/

private theorem polyCheckRaw {X W : List Bool → List Bool} (hX : IsPolyTime X)
    (hW : IsPolyTime W) : IsPolyTime fun s => checkRaw (X s) (W s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hLt : IsPolyTime fun s => ltRaw (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    polyNatLt (hA.comp hF) (hA.comp hA)
  have hKeyLt : IsPolyTime fun s => keyLtRaw (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    polyNatLt ((hA.comp hF).comp hF) ((hA.comp hA).comp hF)
  have hfa := polyFrameAt (hA.comp hF) hF
  have hAlign : IsPolyTime fun s => alignRaw (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    combine Bool.and (polyFrameLt (hA.comp hF) hF)
      (combine Bool.and (polyNatEq ((hA.comp hA).comp hF) (hfa.comp hF))
        (polyNatEq ((hA.comp hA).comp hA) (hfa.comp hA)))
  have hLower : IsPolyTime fun s => lowerRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyNatEq (hA.comp hF) (hF.comp hF))
      (polyNatLt ((hA.comp hA).comp hF) (hF.comp hA))
  have hJoins : IsPolyTime fun s => joinsRaw (firstFrame s) (afterFrame s) :=
    combine Bool.or
      (combine Bool.and (polyNatEq (hA.comp hF) (hF.comp hF))
        (polyNatEq (hA.comp hA) (hF.comp hA)))
      (combine Bool.and (polyNatEq (hA.comp hF) (hF.comp hA))
        (polyNatEq (hA.comp hA) (hF.comp hF)))
  have hEdge : IsPolyTime fun s => edgeEqRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyNatEq (hA.comp hF) (hF.comp hF)) (polyNatEq (hA.comp hA) (hF.comp hA))
  have hCovered : IsPolyTime fun s => coveredRaw (firstFrame s) (afterFrame s) :=
    combine Bool.or
      (polyNotB (combine Bool.or (polyNatEq (hA.comp hF) (hF.comp hF))
        (polyNatEq (hA.comp hA) (hF.comp hF))))
      (polyAnyF hEdge hA (hF.comp hA))
  -- The fields of a record `afterFrame s` read in `recOkRaw`.
  have hv := hA.comp hF
  have hk := (hA.comp hA).comp hF
  have hp := ((hA.comp hA).comp hA).comp hF
  have hL := ((hA.comp hA).comp hA).comp hA
  have hRec : IsPolyTime fun s => recOkRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (combine Bool.and
      (combine Bool.or (hv.comp polyIsEmpty)
        (combine Bool.and (polyAnyF hLower (polyPack hp hk) (hF.comp hF))
          (polyAnyF hJoins (polyPack hp hv) ((hF.comp hA).comp hF))))
      (polyNotB (polyFrameLt ((hF.comp hA).comp hA) hL)))
      (polyAllF hCovered (polyPack hv hL) ((hF.comp hA).comp hF))
  have hN := hX.comp hF
  have hE := (hX.comp hA).comp hF
  have hD := ((hX.comp hA).comp hA).comp hF
  have hK := ((hX.comp hA).comp hA).comp hA
  have hM := hW.comp hF
  have hJ := (hW.comp hA).comp hF
  have hS := ((hW.comp hA).comp hA).comp hF
  have hR := ((hW.comp hA).comp hA).comp hA
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and (combine Bool.and
      (polyNotB (polyNatLt hN hD))
      (polyNotB (hK.comp polyIsEmpty)))
      (polyAll2 hLt (polyConst []) hJ (polyAppend (hJ.comp hA) (hM.comp polyDelimit))))
      (polyAll2 hAlign hE hJ hS))
      (polyFrameLt hK (polyAppend hJ (hM.comp polyDelimit))))
      (polyFrameCountEq hN hR))
      (polyAll2 hKeyLt (polyConst []) hR (polyAppend (hR.comp hA)
        ((polyPack hN (polyConst (delimit [] ++ (delimit [] ++ [])))).comp polyDelimit))))
      (polyAllF hRec (polyPack hR (polyPack hS hD)) hR)

private theorem polyGc {X : List Bool → List Bool} (hX : IsPolyTime X) :
    IsPolyTime fun s =>
      GraphColoring.Verification.gcCheck (gcRaw (X s)) (firstFrame (afterFrame (X s))) := by
  have hN := hX.comp polyFirstFrame
  have hE := (hX.comp polyAfterFrame).comp polyFirstFrame
  exact (polyPair (polyPack hN (polyPack hE hN)) hE).comp
    GraphColoring.Verification.isPolyTime_gcCheck

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits :=
    Cslib.Complexity.PolynomialEncoding.StreamScan.polyBlocks _ _ _
  have hX := polyFirstFrame.comp hu
  have hW := polyAfterFrame.comp hu
  have hpair : PolyDecodable (ℕ × ℕ) := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  have hinst : PolyDecodable DegreeBoundedConnectedSubgraphInstance :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod (polyDecodable_list hpair) hpair)
  have hcert : PolyDecodable Certificate :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod (polyDecodable_list polyDecodable_nat)
      (polyDecodable_prod (polyDecodable_list hpair) (polyDecodable_list
        (polyDecodable_prod polyDecodable_nat (polyDecodable_prod polyDecodable_nat
          (polyDecodable_prod polyDecodable_nat (polyDecodable_list hpair)))))))
  have h := combine Bool.and (combine Bool.and (combine Bool.and (hinst _ hX) (hcert _ hW))
    (polyCheckRaw hX hW)) (polyGc hX)
  refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw h fun q => ?_
  obtain ⟨x, w⟩ := q
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits_encode, verify]

/-! ### The certificate is short -/

private theorem length_encode_pair {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    (a : α) (b : β) :
    (bitEncode (a, b)).length = 2 * (bitEncode a).length + 1 + (bitEncode b).length := by
  change (delimit (bitEncode a) ++ bitEncode b).length = _
  rw [List.length_append, length_delimit]

private theorem length_encode_list_le {α : Type} [BitstringEncoding α] (l : List α) (B : ℕ)
    (h : ∀ a ∈ l, (bitEncode a).length ≤ B) :
    (bitEncode l).length ≤ l.length * (2 * B + 1) := by
  induction l with
  | nil =>
    change (0 : ℕ) ≤ _
    exact Nat.zero_le _
  | cons a l ih =>
    have ha := h a List.mem_cons_self
    have hl := ih fun b hb => h b (List.mem_cons_of_mem a hb)
    change (delimit (bitEncode a) ++ bitEncode l).length ≤ _
    rw [List.length_append, length_delimit, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

private theorem length_encode_nat_le (a : ℕ) : (bitEncode a).length ≤ a := by
  rw [BinaryNatEncoding.length_bitEncode]
  exact Nat.size_le.mpr Nat.lt_two_pow_self

/-- **The certificate is short.** A certificate whose numbers and lists are bounded as
`check_complete` gives them has at most `300 (|x| + 1)³` bits on an encoding `x`. -/
private theorem length_certificate_le {x : List Bool} {i : DegreeBoundedConnectedSubgraphInstance}
    (hx : bitDecode x = some i) (hE : ∀ e ∈ i.2.1, e.1 < i.1 ∧ e.2 < i.1) {C : Certificate}
    (h₁ : C.1 = i.2.1.length) (h₂ : ∀ j ∈ C.2.1, j < i.2.1.length)
    (h₃ : C.2.1.length ≤ i.2.1.length) (h₄ : C.2.2.1.Sublist i.2.1) (h₅ : C.2.2.2.length = i.1)
    (h₆ : ∀ r ∈ C.2.2.2, r.1 < i.1 ∧ r.2.1 < i.1 ∧ r.2.2.1 < i.1 ∧ r.2.2.2.Sublist i.2.1)
    (h₇ : i.1 ≤ 2 * i.2.1.length + 1) :
    (bitEncode C).length ≤ 300 * (x.length + 1) ^ 3 := by
  obtain ⟨n, E, d, K⟩ := i
  obtain ⟨M, J, S, R⟩ := C
  dsimp only at hE h₁ h₂ h₃ h₄ h₅ h₆ h₇
  have hEx : E.length ≤ x.length :=
    Cslib.Complexity.PolynomialEncoding.decoded_middle_list_length_le hx
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = x.length + 1 := ⟨_, rfl⟩
  rw [← hZ]
  have hnum : ∀ a : ℕ, a ≤ 2 * Z → (bitEncode a).length ≤ 2 * Z :=
    fun a ha => (length_encode_nat_le a).trans ha
  have hedge : ∀ e ∈ E, (bitEncode e).length ≤ 6 * Z + 1 := by
    intro e he
    have := hE e he
    rw [length_encode_pair]
    have h1 := hnum e.1 (by omega)
    have h2 := hnum e.2 (by omega)
    omega
  have hlist : ∀ L : List (ℕ × ℕ), L.Sublist E → (bitEncode L).length ≤ 2 * Z * (12 * Z + 3) := by
    intro L hL
    have := length_encode_list_le L (6 * Z + 1) (fun e he => hedge e (hL.subset he))
    have hl : L.length ≤ 2 * Z := by have := hL.length_le; omega
    calc (bitEncode L).length ≤ L.length * (2 * (6 * Z + 1) + 1) := this
      _ ≤ 2 * Z * (12 * Z + 3) := Nat.mul_le_mul hl (by omega)
  have hM : (bitEncode M).length ≤ 2 * Z := hnum M (by omega)
  have hJ : (bitEncode J).length ≤ 2 * Z * (4 * Z + 1) := by
    have := length_encode_list_le J (2 * Z) (fun j hj => hnum j (by have := h₂ j hj; omega))
    calc _ ≤ J.length * (2 * (2 * Z) + 1) := this
      _ ≤ 2 * Z * (4 * Z + 1) := Nat.mul_le_mul (by omega) (by omega)
  have hS := hlist S h₄
  have hrec : ∀ r ∈ R, (bitEncode r).length ≤ 2 * Z * (12 * Z + 3) + 12 * Z + 3 := by
    intro r hr
    obtain ⟨v, k, p, L⟩ := r
    obtain ⟨hv, hk, hp, hL⟩ := h₆ _ hr
    dsimp only at hv hk hp hL
    rw [length_encode_pair, length_encode_pair, length_encode_pair]
    have h1 := hnum v (by omega)
    have h2 := hnum k (by omega)
    have h3 := hnum p (by omega)
    have h4 := hlist L hL
    omega
  have hR : (bitEncode R).length ≤
      2 * Z * (2 * (2 * Z * (12 * Z + 3) + 12 * Z + 3) + 1) := by
    calc _ ≤ R.length * (2 * (2 * Z * (12 * Z + 3) + 12 * Z + 3) + 1) :=
          length_encode_list_le R _ hrec
      _ ≤ _ := Nat.mul_le_mul (by omega) le_rfl
  rw [length_encode_pair, length_encode_pair, length_encode_pair]
  have hZ1 : 1 ≤ Z := by omega
  nlinarith [hM, hJ, hS, hR, hZ1, Nat.mul_le_mul hZ1 hZ1]

/-- **DEGREE-BOUNDED CONNECTED SUBGRAPH belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem degreeBoundedConnectedSubgraph_mem_NP :
    degreeBoundedConnectedSubgraphDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 300 * (Polynomial.X + 1) ^ 3, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := DegreeBoundedConnectedSubgraphInstance) x with
  | none =>
    simp [degreeBoundedConnectedSubgraphDec, hx, verify_of_decode_none_left hx]
  | some i =>
    simp only [degreeBoundedConnectedSubgraphDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨C, hc, h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := check_complete hw hf
      refine ⟨bitEncode C, ?_, ?_⟩
      · simpa using length_certificate_le hx
          (fun e he => ⟨(hw.1.2 e he).1, (hw.1.2 e he).2.1⟩) h₁ h₂ h₃ h₄ h₅ h₆ h₇
      · rw [verify_of_decode hx (bitDecode_bitEncode _), hc, ok_self hw.1]
        rfl
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Certificate) w with
      | none => simp [verify_of_decode_none_right hw] at hv
      | some C =>
        rw [verify_of_decode hx hw, Bool.and_eq_true] at hv
        exact check_sound hv.1 (GraphColoring.Verification.sound hv.2).1

end MetaMathlibExt.Complexity.NPComplete.DegreeBoundedConnectedSubgraph
