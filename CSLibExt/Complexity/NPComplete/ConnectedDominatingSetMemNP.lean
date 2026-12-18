/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ConnectedDominatingSetDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListParts
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.Paths

/-!
# CONNECTED DOMINATING SET belongs to NP

A certificate for an instance `(n, E, K)` has two parts.

* A list of colors that the verifier of GRAPH COLORING accepts for the instance `(n, E, n)`
  (`GraphColoring.Verification.gcCheck`). Every graph on `n` vertices is `n`-colorable, so such a
  list exists exactly when `(n, E, K)` is well formed.
* A list of member entries `(m, d, p)`, and two lists `v₀, …, v_{k-1}` and `j₀, …, j_{k-1}`. The
  vertices `m` of the member entries form the set `S`, which has at most `K` elements because
  there are at most `K` member entries. A member entry of depth `d = 0` names the vertex of the
  first member entry, the root; any other one names, by its index `p`, a member entry of smaller
  depth whose vertex an edge joins to `m`, so every member reaches the root inside `S`. The list
  `v₀ < v₁ < ⋯ < v_{k-1} < n` has `k = n` entries, so it lists every vertex, and each `jᵢ` indexes
  a member entry whose vertex is `vᵢ` or is joined to `vᵢ` by an edge, so `S` dominates the graph.

For `n ≥ 2`, a feasible instance has no isolated vertex, so `n ≤ 2 |E|` and the certificate is
short (`le_of_feasible`).

* `check_sound`, `check_complete`: on a well-formed instance, the check on decoded data passes
  only if the instance is feasible, and every feasible instance passes it with some certificate.
* `verify`: the verifier on bit strings, built from the polynomial-time loops over frames of
  `Cslib.Complexity.PolynomialEncoding.FrameLoop` (`polyVerify`).
* `connectedDominatingSet_mem_NP`: CONNECTED DOMINATING SET belongs to NP.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.ConnectedDominatingSet

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

/-! ### The check on decoded instances -/

/-- The second part of a certificate: the vertex list, the list of indices into the member
entries, and the member entries `(m, d, p)`. -/
private abbrev Witness := List ℕ × List ℕ × List (ℕ × ℕ × ℕ)

/-- Some edge of `E` joins `a` and `b`. -/
private def joins (E : List (ℕ × ℕ)) (a b : ℕ) : Bool :=
  E.any fun e => (decide (e.1 = a) && decide (e.2 = b)) || (decide (e.1 = b) && decide (e.2 = a))

/-- A member entry `(m, d, p)` of `ms` when the root is `r`: depth `0` only at `r`; otherwise `p`
indexes a member entry of smaller depth whose vertex an edge joins to `m`. -/
private def memberOk (E : List (ℕ × ℕ)) (ms : List (ℕ × ℕ × ℕ)) (r : ℕ) (e : ℕ × ℕ × ℕ) :
    Bool :=
  if e.2.1 = 0 then decide (e.1 = r) else
    decide (e.2.2 < ms.length) && decide ((ms.getD e.2.2 (0, 0, 0)).2.1 < e.2.1) &&
      joins E (ms.getD e.2.2 (0, 0, 0)).1 e.1

/-- The member entry at index `j` names `v` or a vertex that an edge joins to `v`. -/
private def dominated (E : List (ℕ × ℕ)) (ms : List (ℕ × ℕ × ℕ)) (v j : ℕ) : Bool :=
  decide (j < ms.length) &&
    (decide ((ms.getD j (0, 0, 0)).1 = v) || joins E (ms.getD j (0, 0, 0)).1 v)

/-- The entries of `vs`, followed by `n`, increase. -/
private def increasing (n : ℕ) (vs : List ℕ) : Bool :=
  decide (vs.length = (vs.tail ++ [n]).length) &&
    (vs.zip (vs.tail ++ [n])).all fun q => decide (q.1 < q.2)

/-- The check of the second part of a certificate against a decoded instance. -/
private def check (i : ConnectedDominatingSetInstance) (c : Witness) : Bool :=
  decide (0 < c.2.2.length) && !decide (i.2.2 < c.2.2.length) &&
    c.2.2.all (fun e => decide (e.1 < i.1)) &&
    c.2.2.all (memberOk i.2.1 c.2.2 (c.2.2.headD (0, 0, 0)).1) &&
    decide (c.1.length = i.1) && increasing i.1 c.1 &&
    (decide (c.1.length = c.2.1.length) &&
      (c.1.zip c.2.1).all fun q => dominated i.2.1 c.2.2 q.1 q.2)

/-! ### The check on decoded instances is sound -/

private theorem joins_iff {E : List (ℕ × ℕ)} {a b : ℕ} :
    joins E a b = true ↔ (a, b) ∈ E ∨ (b, a) ∈ E := by
  simp only [joins, List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨x, y⟩, he, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact Or.inl he
    · exact Or.inr he
  · rintro (h | h)
    · exact ⟨_, h, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨_, h, Or.inr ⟨rfl, rfl⟩⟩

private theorem adj_iff {i : ConnectedDominatingSetInstance} {u v : Fin i.1} :
    (Graph i).Adj u v ↔ u ≠ v ∧ ((u.val, v.val) ∈ i.2.1 ∨ (v.val, u.val) ∈ i.2.1) :=
  Iff.rfl

private theorem adj_of_joins {i : ConnectedDominatingSetInstance} (hw : WellFormed i)
    {u v : Fin i.1} (h : joins i.2.1 u v = true) : (Graph i).Adj u v := by
  rw [adj_iff]
  refine ⟨fun huv => ?_, joins_iff.mp h⟩
  rcases joins_iff.mp h with he | he
  · exact (hw.2 _ he).2.2.1 (congrArg Fin.val huv)
  · exact (hw.2 _ he).2.2.1 (congrArg Fin.val huv.symm)

private theorem joins_of_adj {i : ConnectedDominatingSetInstance} {u v : Fin i.1}
    (h : (Graph i).Adj u v) : joins i.2.1 u v = true :=
  joins_iff.mpr (adj_iff.mp h).2

/-- The zip test of `increasing` says that `vs` followed by `n` increases. -/
private theorem zip_iff_pairwise (n : ℕ) : ∀ vs : List ℕ,
    (vs.zip (vs.tail ++ [n])).all (fun q => decide (q.1 < q.2)) = true ↔
      (vs ++ [n]).Pairwise (· < ·)
  | [] => by simp
  | [a] => by simp
  | a :: b :: vs => by
    have ih := zip_iff_pairwise n (b :: vs)
    simp only [List.tail_cons, List.cons_append, List.zip_cons_cons, List.all_cons,
      Bool.and_eq_true, decide_eq_true_eq] at ih ⊢
    rw [ih, List.pairwise_cons (l := b :: (vs ++ [n]))]
    constructor
    · rintro ⟨hab, hp⟩
      refine ⟨fun x hx => ?_, hp⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hab
      · exact hab.trans ((List.pairwise_cons.mp hp).1 x hx)
    · rintro ⟨h, hp⟩
      exact ⟨h b List.mem_cons_self, hp⟩

/-- A list of `n` entries that increase and stay below `n` contains every number below `n`. -/
private theorem mem_of_increasing {n : ℕ} {vs : List ℕ} (hl : vs.length = n)
    (h : increasing n vs = true) {v : ℕ} (hv : v < n) : v ∈ vs := by
  simp only [increasing, Bool.and_eq_true] at h
  have hp := (zip_iff_pairwise n vs).mp h.2
  rw [List.pairwise_append] at hp
  obtain ⟨hp₁, -, hp₃⟩ := hp
  have hnd : vs.Nodup := hp₁.imp (fun h => ne_of_lt h)
  have hsub : vs.toFinset ⊆ Finset.range n := by
    intro x hx
    rw [List.mem_toFinset] at hx
    exact Finset.mem_range.mpr (hp₃ x hx n (List.mem_singleton_self n))
  have heq : vs.toFinset = Finset.range n :=
    Finset.eq_of_subset_of_card_le hsub
      (by rw [List.toFinset_card_of_nodup hnd, hl, Finset.card_range])
  have hmem : v ∈ vs.toFinset := heq ▸ Finset.mem_range.mpr hv
  exact List.mem_toFinset.mp hmem

/-- **Soundness.** For a well-formed instance, a passing certificate gives a dominating set of at
most `K` vertices whose induced subgraph is connected. -/
private theorem check_sound {i : ConnectedDominatingSetInstance} {c : Witness}
    (hw : WellFormed i) (h : check i c = true) : ConnectedDominatingSetFeasible i := by
  classical
  obtain ⟨n, E, K⟩ := i
  obtain ⟨vs, js, ms⟩ := c
  simp only [check, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    decide_eq_false_iff_not, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hpos, hK⟩, hlt⟩, hmem⟩, hlen⟩, hinc⟩, hzl, hdom⟩ := h
  -- The set of vertices of the member entries.
  let S : Finset (Fin n) := Finset.univ.filter fun v => ∃ e ∈ ms, e.1 = v.val
  have hS : ∀ e (he : e ∈ ms), (⟨e.1, by simpa using hlt e he⟩ : Fin n) ∈ S := fun e he => by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨e, he, rfl⟩
  have hcard : S.card ≤ ms.length := by
    calc S.card ≤ (ms.map Prod.fst).toFinset.card := by
          refine Finset.card_le_card_of_injOn (fun v => v.val) (fun v hv => ?_)
            (fun a _ b _ hab => Fin.ext hab)
          have hv' : ∃ e ∈ ms, e.1 = v.val := by simpa [S] using hv
          obtain ⟨e, he, hev⟩ := hv'
          simp only [Finset.mem_coe, List.mem_toFinset, List.mem_map]
          exact ⟨e, he, hev⟩
      _ ≤ (ms.map Prod.fst).length := List.toFinset_card_le _
      _ = ms.length := List.length_map _
  have hpar : ∀ e ∈ ms, e.2.1 ≠ 0 → ∃ e' ∈ ms, e'.2.1 < e.2.1 ∧ joins E e'.1 e.1 = true := by
    intro e he h0
    have hm := hmem e he
    simp only [memberOk, h0, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hm
    obtain ⟨⟨hp, hd⟩, hj⟩ := hm
    rw [List.getD_eq_getElem _ _ hp] at hd hj
    exact ⟨_, List.getElem_mem hp, hd, hj⟩
  have hroot : ∀ e ∈ ms, e.2.1 = 0 → e.1 = (ms.headD (0, 0, 0)).1 := by
    intro e he h0
    have hm := hmem e he
    simpa [memberOk, h0] using hm
  refine ⟨S, hcard.trans (Nat.le_of_not_lt hK), fun v => ?_, ?_⟩
  · -- Every vertex is dominated.
    have hv : v.val ∈ vs := mem_of_increasing hlen hinc v.isLt
    obtain ⟨k, hk, hkv⟩ := List.getElem_of_mem hv
    have hk' : k < (vs.zip js).length := by rw [List.length_zip, ← hzl, Nat.min_self]; exact hk
    have hd := hdom _ (List.getElem_mem hk')
    simp only [List.getElem_zip, dominated, Bool.and_eq_true, Bool.or_eq_true,
      decide_eq_true_eq] at hd
    obtain ⟨hj, hd⟩ := hd
    rw [List.getD_eq_getElem _ _ hj, hkv] at hd
    have hu := hS _ (List.getElem_mem hj)
    rcases hd with hd | hd
    · left
      convert hu using 1
      exact Fin.ext hd.symm
    · right
      exact ⟨_, hu, adj_of_joins hw hd⟩
  · -- The subgraph induced by `S` is connected.
    obtain ⟨e₀, ms', hms⟩ : ∃ e₀ ms', ms = e₀ :: ms' := List.exists_cons_of_length_pos hpos
    have he₀ : e₀ ∈ ms := hms ▸ List.mem_cons_self
    have hhead : (ms.headD (0, 0, 0)).1 = e₀.1 := by rw [hms]; rfl
    let root : ↥(↑S : Set (Fin n)) := ⟨⟨e₀.1, by simpa using hlt e₀ he₀⟩, hS e₀ he₀⟩
    have reach : ∀ d, ∀ e (he : e ∈ ms), e.2.1 = d →
        ((Graph (n, E, K)).induce (↑S : Set (Fin n))).Reachable root
          ⟨⟨e.1, by simpa using hlt e he⟩, hS e he⟩ := by
      intro d
      induction d using Nat.strong_induction_on with
      | _ d ih =>
        intro e he hd
        by_cases h0 : e.2.1 = 0
        · have he1 : e.1 = e₀.1 := (hroot e he h0).trans hhead
          have : (⟨⟨e.1, by simpa using hlt e he⟩, hS e he⟩ : ↥(↑S : Set (Fin n))) = root :=
            Subtype.ext (Fin.ext he1)
          rw [this]
        · obtain ⟨e', he', hd', hj⟩ := hpar e he h0
          refine (ih _ (hd ▸ hd') e' he' rfl).trans (SimpleGraph.Adj.reachable ?_)
          exact adj_of_joins hw hj
    have hall : ∀ x : ↥(↑S : Set (Fin n)),
        ((Graph (n, E, K)).induce (↑S : Set (Fin n))).Reachable root x := by
      rintro ⟨x, hx⟩
      have hx' : ∃ e ∈ ms, e.1 = x.val := by
        simpa [S] using hx
      obtain ⟨e, he, hex⟩ := hx'
      have : (⟨x, hx⟩ : ↥(↑S : Set (Fin n))) = ⟨⟨e.1, by simpa using hlt e he⟩, hS e he⟩ :=
        Subtype.ext (Fin.ext hex.symm)
      rw [this]
      exact reach _ e he rfl
    have : Nonempty ↥(↑S : Set (Fin n)) := ⟨root⟩
    exact (SimpleGraph.connected_iff _).mpr
      ⟨fun x y => (hall x).symm.trans (hall y), inferInstance⟩

/-! ### The check on decoded instances is complete -/

/-- In a connected graph, a vertex `u ≠ w` has a neighbor closer to `w`. -/
private theorem exists_adj_dist_lt {V : Type*} {G : SimpleGraph V} (hG : G.Connected) {u w : V}
    (h : u ≠ w) : ∃ t, G.Adj u t ∧ G.dist t w < G.dist u w := by
  obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist u w
  cases p with
  | nil => exact absurd rfl h
  | cons hadj q =>
    refine ⟨_, hadj, (SimpleGraph.dist_le q).trans_lt ?_⟩
    rw [← hp, SimpleGraph.Walk.length_cons]
    omega

/-- The numbers below `n`, followed by `n`, increase. -/
private theorem increasing_range {n : ℕ} (hn : 0 < n) : increasing n (List.range n) = true := by
  simp only [increasing, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨by simp only [List.length_append, List.length_tail, List.length_range,
    List.length_singleton]; omega, (zip_iff_pairwise n _).mpr ?_⟩
  rw [← List.range_succ]
  exact List.pairwise_lt_range

/-- **Completeness.** A feasible instance passes the check with some certificate whose vertex list
and index list have `n` entries, whose member entries number at most `n`, and whose numbers are all
below `n`. -/
private theorem check_complete {i : ConnectedDominatingSetInstance}
    (hf : ConnectedDominatingSetFeasible i) :
    ∃ c : Witness, check i c = true ∧ c.1.length = i.1 ∧ c.2.1.length = i.1 ∧
      c.2.2.length ≤ i.1 ∧ (∀ v ∈ c.1, v < i.1) ∧ (∀ j ∈ c.2.1, j < i.1) ∧
      ∀ e ∈ c.2.2, e.1 < i.1 ∧ e.2.1 < i.1 ∧ e.2.2 < i.1 := by
  classical
  obtain ⟨n, E, K⟩ := i
  obtain ⟨S, hcard, hdom, hconn⟩ := hf
  -- The vertices of `S` in some order, starting with the root `r`.
  obtain ⟨x₀⟩ := hconn.nonempty
  have hSne : S.toList ≠ [] := by
    intro h
    rw [Finset.toList_eq_nil] at h
    have hx₀ := x₀.2
    simp [h] at hx₀
  obtain ⟨r, rest, hrl⟩ := List.exists_cons_of_ne_nil hSne
  have hrS : r ∈ S := Finset.mem_toList.mp (hrl ▸ List.mem_cons_self)
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) r.isLt
  have : Nonempty (Fin n) := ⟨r⟩
  have hSn : S.card ≤ n := by simpa using S.card_le_univ
  let root : ↥(↑S : Set (Fin n)) := ⟨r, hrS⟩
  -- Depths are distances to the root inside `S`; parents are closer to the root.
  let depth : Fin n → ℕ := fun v =>
    if hv : v ∈ S then ((Graph (n, E, K)).induce (↑S : Set (Fin n))).dist ⟨v, hv⟩ root else 0
  have hdepth : ∀ v (hv : v ∈ S),
      depth v = ((Graph (n, E, K)).induce (↑S : Set (Fin n))).dist ⟨v, hv⟩ root :=
    fun v hv => by simp only [depth, hv, dite_true]
  have hdepth0 : ∀ v (hv : v ∈ S), depth v = 0 → v = r := by
    intro v hv h0
    rw [hdepth v hv, hconn.dist_eq_zero_iff] at h0
    exact congrArg Subtype.val h0
  have hdepth_lt : ∀ v, depth v < n := by
    intro v
    by_cases hv : v ∈ S
    · rw [hdepth v hv]
      obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist ⟨v, hv⟩ root
      have h₁ := (p.isPath_of_length_eq_dist hp).length_lt_natCard
      rw [Nat.card_coe_set_eq, Set.ncard_coe_finset] at h₁
      omega
    · simp only [depth, hv, dite_false]
      exact hn
  have hpar : ∀ v, ∃ t, t ∈ S ∧
      (v ∈ S → v ≠ r → (Graph (n, E, K)).Adj t v ∧ depth t < depth v) := by
    intro v
    by_cases hc : v ∈ S ∧ v ≠ r
    · obtain ⟨t, ht, hlt⟩ := exists_adj_dist_lt hconn (u := ⟨v, hc.1⟩) (w := root)
        (fun h => hc.2 (congrArg Subtype.val h))
      refine ⟨t.1, t.2, fun _ _ => ⟨(SimpleGraph.induce_adj.mp ht).symm, ?_⟩⟩
      rw [hdepth _ t.2, hdepth _ hc.1]
      exact hlt
    · exact ⟨r, hrS, fun hv hvr => absurd ⟨hv, hvr⟩ hc⟩
  choose pa hpaS hpaOk using hpar
  have hdomEx : ∀ v : Fin n, ∃ u, u ∈ S ∧ (u = v ∨ (Graph (n, E, K)).Adj u v) := by
    intro v
    rcases hdom v with hv | ⟨u, hu, huv⟩
    · exact ⟨v, hv, Or.inl rfl⟩
    · exact ⟨u, hu, Or.inr huv⟩
  choose dm hdmS hdmOk using hdomEx
  -- The certificate.
  set sl := S.toList with hsl
  have hmem : ∀ v, v ∈ sl ↔ v ∈ S := fun v => Finset.mem_toList
  have hlen : sl.length = S.card := Finset.length_toList S
  let ms : List (ℕ × ℕ × ℕ) := sl.map fun v => (v.val, depth v, sl.idxOf (pa v))
  let jf : ℕ → ℕ := fun v => if hv : v < n then sl.idxOf (dm ⟨v, hv⟩) else 0
  have hms : ms.length = S.card := by simp [ms, hlen]
  have hidx : ∀ v ∈ S, sl.idxOf v < ms.length := fun v hv => by
    rw [hms, ← hlen]
    exact List.idxOf_lt_length_of_mem ((hmem v).mpr hv)
  have hget : ∀ v ∈ S, ms.getD (sl.idxOf v) (0, 0, 0) = (v.val, depth v, sl.idxOf (pa v)) :=
    fun v hv => by
      rw [List.getD_eq_getElem _ _ (hidx v hv)]
      simp only [ms, List.getElem_map, List.getElem_idxOf]
  have hhead : (ms.headD (0, 0, 0)).1 = r.val := by simp [ms, hrl]
  refine ⟨(List.range n, (List.range n).map jf, ms), ?_, by simp, by simp, hms ▸ hSn,
    fun v hv => List.mem_range.mp hv, fun j hj => ?_, fun e he => ?_⟩
  · simp only [check, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
      decide_eq_false_iff_not, List.all_eq_true, not_lt]
    refine ⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, by simp⟩, increasing_range hn⟩, by simp, ?_⟩
    · rw [hms]
      exact Finset.card_pos.mpr ⟨r, hrS⟩
    · rw [hms]
      exact hcard
    · intro e he
      obtain ⟨v, -, rfl⟩ := List.mem_map.mp he
      exact v.isLt
    · intro e he
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp he
      have hvS := (hmem v).mp hv
      rw [hhead]
      simp only [memberOk]
      split_ifs with h0
      · exact decide_eq_true (congrArg Fin.val (hdepth0 v hvS h0))
      · have hvr : v ≠ r := fun h => h0 (by
          have hroot : (⟨v, hvS⟩ : ↥(↑S : Set (Fin n))) = root := Subtype.ext h
          rw [hdepth v hvS, hroot]
          exact SimpleGraph.dist_self)
        obtain ⟨hadj, hlt⟩ := hpaOk v hvS hvr
        rw [hget _ (hpaS v)]
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨⟨hidx _ (hpaS v), hlt⟩, joins_of_adj hadj⟩
    · intro q hq
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hq
      have hk' : k < n := by simpa using hk
      simp only [List.getElem_zip, List.getElem_range, List.getElem_map, jf, hk', dite_true]
      have hdS := hdmS ⟨k, hk'⟩
      simp only [dominated, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
      refine ⟨hidx _ hdS, ?_⟩
      rw [hget _ hdS]
      rcases hdmOk ⟨k, hk'⟩ with h | h
      · exact Or.inl (congrArg Fin.val h)
      · exact Or.inr (joins_of_adj h)
  · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hj
    simp only [jf, List.mem_range.mp hv, dite_true]
    have := hidx _ (hdmS ⟨v, List.mem_range.mp hv⟩)
    omega
  · obtain ⟨v, -, rfl⟩ := List.mem_map.mp he
    refine ⟨v.isLt, hdepth_lt v, ?_⟩
    change sl.idxOf (pa v) < n
    have := hidx _ (hpaS v)
    omega

/-- **Feasible instances are small.** For `n ≥ 2`, a feasible instance has no isolated vertex, so
`n ≤ 2 |E| + 1`. -/
private theorem le_of_feasible {i : ConnectedDominatingSetInstance}
    (hf : ConnectedDominatingSetFeasible i) : i.1 ≤ 2 * i.2.1.length + 1 := by
  classical
  obtain ⟨n, E, K⟩ := i
  obtain ⟨S, -, hdom, hconn⟩ := hf
  by_cases hn : n ≤ 1
  · exact hn.trans (by omega)
  have hon : ∀ a b : ℕ, (a, b) ∈ E →
      a ∈ E.map Prod.fst ++ E.map Prod.snd ∧ b ∈ E.map Prod.fst ++ E.map Prod.snd := by
    intro a b hab
    exact ⟨List.mem_append_left _ (List.mem_map.mpr ⟨_, hab, rfl⟩),
      List.mem_append_right _ (List.mem_map.mpr ⟨_, hab, rfl⟩)⟩
  have hcover : ∀ v : Fin n, v.val ∈ E.map Prod.fst ++ E.map Prod.snd := by
    intro v
    by_contra hv
    have hiso : ∀ u, ¬ (Graph (n, E, K)).Adj u v ∧ ¬ (Graph (n, E, K)).Adj v u := by
      intro u
      constructor
      · intro h
        rcases (adj_iff.mp h).2 with he | he
        · exact hv (hon _ _ he).2
        · exact hv (hon _ _ he).1
      · intro h
        rcases (adj_iff.mp h).2 with he | he
        · exact hv (hon _ _ he).1
        · exact hv (hon _ _ he).2
    have hvS : v ∈ S := by
      rcases hdom v with h | ⟨u, -, hu⟩
      · exact h
      · exact absurd hu (hiso u).1
    obtain ⟨w, hwv⟩ : ∃ w : Fin n, w ≠ v := by
      by_cases h0 : v.val = 0
      · exact ⟨⟨1, by omega⟩, fun h => by simp [Fin.ext_iff] at h; omega⟩
      · exact ⟨⟨0, by omega⟩, fun h => by simp [Fin.ext_iff] at h; omega⟩
    obtain ⟨x, hxS, hxv⟩ : ∃ x ∈ S, x ≠ v := by
      rcases hdom w with h | ⟨u, hu, huw⟩
      · exact ⟨w, h, hwv⟩
      · exact ⟨u, hu, fun h => (hiso w).2 (h ▸ huw)⟩
    obtain ⟨t, ht, -⟩ := exists_adj_dist_lt hconn (u := ⟨v, hvS⟩) (w := ⟨x, hxS⟩)
      (fun h => hxv (congrArg Subtype.val h).symm)
    exact (hiso t.1).2 (SimpleGraph.induce_adj.mp ht)
  have hsub : Finset.range n ⊆ (E.map Prod.fst ++ E.map Prod.snd).toFinset := by
    intro v hv
    rw [List.mem_toFinset]
    exact hcover ⟨v, Finset.mem_range.mp hv⟩
  have h₁ := Finset.card_le_card hsub
  have h₂ := List.toFinset_card_le (E.map Prod.fst ++ E.map Prod.snd)
  simp only [Finset.card_range, List.length_append, List.length_map] at h₁ h₂
  change n ≤ 2 * E.length + 1
  omega

/-- The encoding of a list of triples of numbers below `M`. -/
private theorem length_encode_triples_le (ms : List (ℕ × ℕ × ℕ)) (M : ℕ)
    (h : ∀ e ∈ ms, e.1 < M ∧ e.2.1 < M ∧ e.2.2 < M) :
    (bitEncode ms).length ≤ ms.length * (10 * M + 5) := by
  induction ms with
  | nil =>
    change (0 : ℕ) ≤ _
    exact Nat.zero_le _
  | cons e ms ih =>
    have he := h e List.mem_cons_self
    have hrest := ih fun e' he' => h e' (List.mem_cons_of_mem _ he')
    have h₁ : e.1.size ≤ M := Nat.size_le.2 (he.1.trans Nat.lt_two_pow_self)
    have h₂ : e.2.1.size ≤ M := Nat.size_le.2 (he.2.1.trans Nat.lt_two_pow_self)
    have h₃ : e.2.2.size ≤ M := Nat.size_le.2 (he.2.2.trans Nat.lt_two_pow_self)
    change (delimit (delimit (bitEncode e.1) ++ bitEncode e.2) ++ bitEncode ms).length ≤ _
    rw [List.length_append, length_delimit, List.length_append, length_delimit,
      BinaryNatEncoding.bitEncode_pair_nat_length, BinaryNatEncoding.length_bitEncode]
    simp only [List.length_cons]
    nlinarith

/-! ### The check on raw bit strings -/

/-- An edge `e` joins `a` and `b`, read on `c = delimit a ++ b`. -/
private def joinsRaw (c e : List Bool) : Bool :=
  (decide (decodeNat (firstFrame e) = decodeNat (firstFrame c)) &&
      decide (decodeNat (afterFrame e) = decodeNat (afterFrame c))) ||
    (decide (decodeNat (firstFrame e) = decodeNat (afterFrame c)) &&
      decide (decodeNat (afterFrame e) = decodeNat (firstFrame c)))

/-- A member entry `e`, read on `c = delimit Es ++ delimit R ++ M` for the edges `Es`, the root `R`
and the member entries `M`. -/
private def memberOkRaw (c e : List Bool) : Bool :=
  if (firstFrame (afterFrame e)).isEmpty then
    decide (decodeNat (firstFrame e) = decodeNat (firstFrame (afterFrame c)))
  else
    frameLt (afterFrame (afterFrame e)) (afterFrame (afterFrame c)) &&
      decide (decodeNat (firstFrame (afterFrame
          (frameAt (afterFrame (afterFrame e)) (afterFrame (afterFrame c))))) <
        decodeNat (firstFrame (afterFrame e))) &&
      anyF joinsRaw (delimit (firstFrame
          (frameAt (afterFrame (afterFrame e)) (afterFrame (afterFrame c)))) ++ firstFrame e)
        (firstFrame c)

/-- An index `j` for a vertex `v`, read on `c = delimit Es ++ M`. -/
private def dominatedRaw (c v j : List Bool) : Bool :=
  frameLt j (afterFrame c) &&
    (decide (decodeNat (firstFrame (frameAt j (afterFrame c))) = decodeNat v) ||
      anyF joinsRaw (delimit (firstFrame (frameAt j (afterFrame c))) ++ v) (firstFrame c))

/-- Two consecutive vertices increase. -/
private def ltRaw (_ a b : List Bool) : Bool :=
  decide (decodeNat a < decodeNat b)

/-- The check on a raw instance `x` and the raw second part `W` of a certificate. -/
private def checkRaw (x W : List Bool) : Bool :=
  frameLt [] (afterFrame (afterFrame W)) &&
    !frameLt (afterFrame (afterFrame x)) (afterFrame (afterFrame W)) &&
    allF (fun N e => decide (decodeNat (firstFrame e) < decodeNat N)) (firstFrame x)
      (afterFrame (afterFrame W)) &&
    allF memberOkRaw (delimit (firstFrame (afterFrame x)) ++
        (delimit (firstFrame (firstFrame (afterFrame (afterFrame W)))) ++
          afterFrame (afterFrame W)))
      (afterFrame (afterFrame W)) &&
    frameCountEq (firstFrame x) (firstFrame W) &&
    all2 ltRaw [] (firstFrame W) (afterFrame (firstFrame W) ++ delimit (firstFrame x)) &&
    all2 dominatedRaw (delimit (firstFrame (afterFrame x)) ++ afterFrame (afterFrame W))
      (firstFrame W) (firstFrame (afterFrame W))

/-! ### The raw check reads the decoded instance -/

/-- A bit string that decodes as a list is empty, or a frame followed by the rest of the list. -/
private theorem list_decode_cases {α : Type} [BitstringEncoding α] {x : List Bool}
    {as : List α} (h : bitDecode (α := List α) x = some as) :
    (x = [] ∧ as = []) ∨ ∃ p r a as', x = delimit p ++ r ∧ as = a :: as' ∧
      bitDecode (α := α) p = some a ∧ bitDecode (α := List α) r = some as' := by
  cases hu : undelimit x with
  | none =>
    by_cases hx : x = []
    · subst hx
      have h₀ : bitDecode (α := List α) ([] : List Bool) = some [] := rfl
      rw [h₀] at h
      exact Or.inl ⟨rfl, (Option.some.inj h).symm⟩
    · rw [decode_list_none_of_undelimit_none hx hu] at h
      cases h
  | some pr =>
    obtain ⟨p, r⟩ := pr
    obtain rfl := (Cslib.CookLevin.undelimit_eq_some_iff x p r).mp hu
    rw [decode_list_delimit] at h
    cases hp : bitDecode (α := α) p with
    | none => simp [hp] at h
    | some a =>
      cases hr : bitDecode (α := List α) r with
      | none => simp [hp, hr] at h
      | some as' =>
        simp only [hp, hr, Option.bind_some, Option.map_some, Option.some.injEq] at h
        exact Or.inr ⟨p, r, a, as', rfl, h.symm, hp, hr⟩

private theorem decode_afterFrame_list {α : Type} [BitstringEncoding α] {x : List Bool}
    {as : List α} (h : bitDecode (α := List α) x = some as) :
    bitDecode (α := List α) (afterFrame x) = some as.tail := by
  rcases list_decode_cases h with ⟨rfl, rfl⟩ | ⟨p, r, a, as', rfl, rfl, -, hr⟩
  · rfl
  · rw [afterFrame_delimit]
    exact hr

private theorem decode_append_delimit {α : Type} [BitstringEncoding α] {y : List Bool} {b : α}
    (hy : bitDecode (α := α) y = some b) {x : List Bool} {as : List α}
    (h : bitDecode (α := List α) x = some as) :
    bitDecode (α := List α) (x ++ delimit y) = some (as ++ [b]) := by
  induction as generalizing x with
  | nil =>
    rcases list_decode_cases h with ⟨rfl, -⟩ | ⟨p, r, a, as', -, h', -, -⟩
    · have hd := decode_list_delimit (α := α) y []
      rw [List.append_nil] at hd
      rw [List.nil_append, hd, hy]
      rfl
    · cases h'
  | cons a as ih =>
    rcases list_decode_cases h with ⟨-, h'⟩ | ⟨p, r, a', as', rfl, h', hp, hr⟩
    · cases h'
    · obtain ⟨rfl, rfl⟩ := List.cons.inj h'
      rw [List.append_assoc, decode_list_delimit, hp, ih hr]
      rfl

-- A special case of `MultipleKnapsack.Verify.decode_delimit_append`, whose module this file
-- does not import.
private theorem decode_pair_of_fields {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {p r : List Bool} {a : α} {b : β} (hp : bitDecode p = some a) (hr : bitDecode r = some b) :
    bitDecode (α := α × β) (delimit p ++ r) = some (a, b) := by
  have hs := decode_pair_isSome (α := α) (β := β) (delimit p ++ r)
  rw [undelimit_delimit, firstFrame_delimit, afterFrame_delimit, hp, hr] at hs
  obtain ⟨⟨a', b'⟩, h⟩ := Option.isSome_iff_exists.mp (by simpa using hs)
  obtain ⟨ha, hb⟩ := decode_pair_fields h
  rw [firstFrame_delimit, hp] at ha
  rw [afterFrame_delimit, hr] at hb
  rw [h, Option.some.inj ha, Option.some.inj hb]

private theorem joinsRaw_eq {Es : List Bool} {E : List (ℕ × ℕ)} (hE : bitDecode Es = some E)
    (A B : List Bool) :
    anyF joinsRaw (delimit A ++ B) Es = joins E (decodeNat A) (decodeNat B) := by
  rw [joins, anyF_decode hE]
  intro e ed he
  obtain ⟨u, w⟩ := ed
  obtain ⟨hu, hw⟩ := decode_pair_fields he
  have eu : decodeNat (firstFrame e) = u := Option.some.inj hu
  have ew : decodeNat (afterFrame e) = w := Option.some.inj hw
  simp only [joinsRaw, firstFrame_delimit, afterFrame_delimit, eu, ew]

private theorem memberOkRaw_eq {Es R M e : List Bool} {E : List (ℕ × ℕ)}
    {ms : List (ℕ × ℕ × ℕ)} {en : ℕ × ℕ × ℕ} (hE : bitDecode Es = some E)
    (hM : bitDecode M = some ms) (he : bitDecode e = some en) :
    memberOkRaw (delimit Es ++ (delimit R ++ M)) e = memberOk E ms (decodeNat R) en := by
  obtain ⟨m, d, p⟩ := en
  obtain ⟨hm, hdp⟩ := decode_pair_fields he
  obtain ⟨hd, hp⟩ := decode_pair_fields hdp
  have em : decodeNat (firstFrame e) = m := Option.some.inj hm
  have ed : decodeNat (firstFrame (afterFrame e)) = d := Option.some.inj hd
  have ep : decodeNat (afterFrame (afterFrame e)) = p := Option.some.inj hp
  have hz : (firstFrame (afterFrame e)).isEmpty = decide (d = 0) := by
    rw [← ed, Bool.eq_iff_iff, List.isEmpty_iff, decide_eq_true_eq, decodeNat_eq_zero_iff]
  simp only [memberOkRaw, memberOk, firstFrame_delimit, afterFrame_delimit, hz, em,
    decide_eq_true_eq]
  by_cases h0 : d = 0
  · simp [h0]
  · simp only [h0, ↓reduceIte]
    rw [frameLt_decode hM, ← ep]
    by_cases hlt : decodeNat (afterFrame (afterFrame e)) < ms.length
    · have hf := frameAt_decode hM hlt
      rw [List.getD_eq_getElem _ _ hlt]
      generalize ms[decodeNat (afterFrame (afterFrame e))] = q at hf ⊢
      obtain ⟨m', d', p'⟩ := q
      obtain ⟨hm', hdp'⟩ := decode_pair_fields hf
      obtain ⟨hd', -⟩ := decode_pair_fields hdp'
      have em' : decodeNat (firstFrame (frameAt (afterFrame (afterFrame e)) M)) = m' :=
        Option.some.inj hm'
      have ed' : decodeNat (firstFrame (afterFrame (frameAt (afterFrame (afterFrame e)) M))) = d' :=
        Option.some.inj hd'
      rw [joinsRaw_eq hE, em', ed', em, ed]
    · simp [hlt]

private theorem dominatedRaw_eq {Es M v j : List Bool} {E : List (ℕ × ℕ)}
    {ms : List (ℕ × ℕ × ℕ)} (hE : bitDecode Es = some E) (hM : bitDecode M = some ms) :
    dominatedRaw (delimit Es ++ M) v j = dominated E ms (decodeNat v) (decodeNat j) := by
  simp only [dominatedRaw, dominated, firstFrame_delimit, afterFrame_delimit, frameLt_decode hM]
  by_cases hlt : decodeNat j < ms.length
  · have hf := frameAt_decode hM hlt
    rw [List.getD_eq_getElem _ _ hlt]
    generalize ms[decodeNat j] = q at hf ⊢
    obtain ⟨m', d', p'⟩ := q
    obtain ⟨hm', -⟩ := decode_pair_fields hf
    have em' : decodeNat (firstFrame (frameAt j M)) = m' := Option.some.inj hm'
    rw [joinsRaw_eq hE, em']
  · simp [hlt]

/-- On a decoded instance and certificate, the raw check is the check. -/
private theorem checkRaw_eq {x W : List Bool} {i : ConnectedDominatingSetInstance}
    {c : Witness} (hx : bitDecode x = some i) (hW : bitDecode W = some c) :
    checkRaw x W = check i c := by
  obtain ⟨n, E, K⟩ := i
  obtain ⟨vs, js, ms⟩ := c
  obtain ⟨hN, hx₁⟩ := decode_pair_fields hx
  obtain ⟨hE, hK⟩ := decode_pair_fields hx₁
  obtain ⟨hL, hW₁⟩ := decode_pair_fields hW
  obtain ⟨hJ, hM⟩ := decode_pair_fields hW₁
  have en : decodeNat (firstFrame x) = n := Option.some.inj hN
  have eK : decodeNat (afterFrame (afterFrame x)) = K := Option.some.inj hK
  have h₀ : decodeNat ([] : List Bool) = 0 := rfl
  have hroot : ms.all (memberOk E ms (decodeNat (firstFrame (firstFrame
      (afterFrame (afterFrame W)))))) = ms.all (memberOk E ms (ms.headD (0, 0, 0)).1) := by
    rcases list_decode_cases hM with ⟨-, rfl⟩ | ⟨p, r, a, as', hpr, rfl, hp, -⟩
    · rfl
    · rw [hpr, firstFrame_delimit]
      obtain ⟨a₁, a₂⟩ := a
      obtain ⟨ha₁, -⟩ := decode_pair_fields hp
      rw [show decodeNat (firstFrame p) = a₁ from Option.some.inj ha₁]
      rfl
  have h₁ : allF (fun N e => decide (decodeNat (firstFrame e) < decodeNat N)) (firstFrame x)
      (afterFrame (afterFrame W)) = ms.all fun e => decide (e.1 < n) := by
    refine allF_decode hM fun b a hb => ?_
    obtain ⟨a₁, a₂⟩ := a
    obtain ⟨ha₁, -⟩ := decode_pair_fields hb
    rw [show decodeNat (firstFrame b) = a₁ from Option.some.inj ha₁, en]
  have h₂ : allF memberOkRaw (delimit (firstFrame (afterFrame x)) ++
        (delimit (firstFrame (firstFrame (afterFrame (afterFrame W)))) ++
          afterFrame (afterFrame W)))
      (afterFrame (afterFrame W)) = ms.all (memberOk E ms (ms.headD (0, 0, 0)).1) := by
    rw [allF_decode hM fun b a hb => memberOkRaw_eq hE hM hb, hroot]
  have hys : bitDecode (α := List ℕ) (afterFrame (firstFrame W) ++ delimit (firstFrame x)) =
      some (vs.tail ++ [n]) :=
    decode_append_delimit (b := n) (by rw [← en]; rfl) (decode_afterFrame_list hL)
  have h₃ : all2 ltRaw [] (firstFrame W) (afterFrame (firstFrame W) ++ delimit (firstFrame x)) =
      increasing n vs := by
    rw [all2_decode (Q := fun a b => decide (a < b)) hL hys fun a b a' b' ha hb => by
      simp only [ltRaw, show decodeNat a = a' from Option.some.inj ha,
        show decodeNat b = b' from Option.some.inj hb]]
    rfl
  have h₄ : all2 dominatedRaw (delimit (firstFrame (afterFrame x)) ++ afterFrame (afterFrame W))
      (firstFrame W) (firstFrame (afterFrame W)) =
      (decide (vs.length = js.length) && (vs.zip js).all fun q => dominated E ms q.1 q.2) := by
    refine all2_decode hL hJ fun a b a' b' ha hb => ?_
    rw [dominatedRaw_eq hE hM, show decodeNat a = a' from Option.some.inj ha,
      show decodeNat b = b' from Option.some.inj hb]
  unfold checkRaw check
  rw [h₁, h₂, h₃, h₄, frameLt_decode hM, frameLt_decode hM, frameCountEq_decode hL, en, eK, h₀]

/-! ### The verifier -/

-- The glue below, the map `coloringInput` from an instance `(n, E, K)` to the instance
-- `(n, E, n)` of GRAPH COLORING and the fact `graphColoringDec_coloringInput` that GRAPH COLORING
-- accepts it exactly when `(n, E, K)` is well formed, is the same in other membership proofs that
-- read well-formedness off the GRAPH COLORING verifier; it can become one shared lemma.

/-- The instance `(n, E, n)` of GRAPH COLORING, read on the raw instance `(n, E, K)`. -/
private def coloringInput (x : List Bool) : List Bool :=
  delimit (firstFrame x) ++ (delimit (firstFrame (afterFrame x)) ++ firstFrame x)

private theorem polyColoringInput : IsPolyTime coloringInput :=
  polyPack polyFirstFrame (polyPack (polyAfterFrame.comp polyFirstFrame) polyFirstFrame)

private theorem decode_coloringInput {x : List Bool} {i : ConnectedDominatingSetInstance}
    (hx : bitDecode x = some i) :
    bitDecode (α := GraphColoring.GraphColoringInstance) (coloringInput x) =
      some (i.1, i.2.1, i.1) := by
  obtain ⟨n, E, K⟩ := i
  obtain ⟨hN, hx₁⟩ := decode_pair_fields hx
  obtain ⟨hE, -⟩ := decode_pair_fields hx₁
  exact decode_pair_of_fields hN (decode_pair_of_fields hE hN)

private theorem length_coloringInput_le {x : List Bool} {i : ConnectedDominatingSetInstance}
    (hx : bitDecode x = some i) : (coloringInput x).length ≤ 2 * x.length := by
  obtain ⟨n, E, K⟩ := i
  obtain ⟨Np, r, rfl, -, hr⟩ := decoded_pair_parts hx
  obtain ⟨Ep, Kp, rfl, -, -⟩ := decoded_pair_parts hr
  simp only [coloringInput, firstFrame_delimit, afterFrame_delimit, List.length_append,
    length_delimit]
  omega

/-- GRAPH COLORING accepts `(n, E, n)` exactly when `(n, E, K)` is well formed: every graph on `n`
vertices is `n`-colorable. -/
private theorem graphColoringDec_coloringInput {x : List Bool}
    {i : ConnectedDominatingSetInstance} (hx : bitDecode x = some i) :
    GraphColoring.graphColoringDec (coloringInput x) = true ↔ WellFormed i := by
  classical
  obtain ⟨n, E, K⟩ := i
  have hc : (GraphColoring.Graph (n, E, n)).Colorable n := by
    simpa using (GraphColoring.Graph (n, E, n)).colorable_of_fintype
  unfold GraphColoring.graphColoringDec
  rw [decode_coloringInput hx, decide_eq_true_iff]
  exact ⟨fun h => h.1, fun h => ⟨h, hc⟩⟩

/-- **The verifier.** The instance and the second part of the certificate decode, the first part
passes the GRAPH COLORING check for `(n, E, n)`, and the second part passes the raw check. -/
private def verify (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := ConnectedDominatingSetInstance) q.1).isSome &&
    (bitDecode (α := Witness) (afterFrame q.2)).isSome &&
    GraphColoring.Verification.gcCheck (coloringInput q.1) (firstFrame q.2) &&
    checkRaw q.1 (afterFrame q.2)

/-! ### The verifier is polynomial-time -/

private theorem polyCheckRaw {X W : List Bool → List Bool} (hX : IsPolyTime X)
    (hW : IsPolyTime W) : IsPolyTime fun s => checkRaw (X s) (W s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hJoin : IsPolyTime fun s => joinsRaw (firstFrame s) (afterFrame s) :=
    combine Bool.or
      (combine Bool.and (polyNatEq (hA.comp hF) (hF.comp hF)) (polyNatEq (hA.comp hA) (hF.comp hA)))
      (combine Bool.and (polyNatEq (hA.comp hF) (hF.comp hA)) (polyNatEq (hA.comp hA) (hF.comp hF)))
  have hMc : IsPolyTime fun s => afterFrame (afterFrame (firstFrame s)) := (hF.comp hA).comp hA
  have hPc : IsPolyTime fun s => afterFrame (afterFrame (afterFrame s)) := (hA.comp hA).comp hA
  have hPar := polyFrameAt hPc hMc
  have hMember : IsPolyTime fun s => memberOkRaw (firstFrame s) (afterFrame s) :=
    polyIteB (((hA.comp hA).comp hF).comp polyIsEmpty)
      (polyNatEq (hA.comp hF) ((hF.comp hA).comp hF))
      (combine Bool.and (combine Bool.and (polyFrameLt hPc hMc)
        (polyNatLt ((hPar.comp hA).comp hF) ((hA.comp hA).comp hF)))
        (polyAnyF hJoin (polyPack (hPar.comp hF) (hA.comp hF)) (hF.comp hF)))
  have hQ := polyFrameAt (hA.comp hA) (hF.comp hA)
  have hDom : IsPolyTime fun s => dominatedRaw (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    combine Bool.and (polyFrameLt (hA.comp hA) (hF.comp hA))
      (combine Bool.or (polyNatEq (hQ.comp hF) (hA.comp hF))
        (polyAnyF hJoin (polyPack (hQ.comp hF) (hA.comp hF)) (hF.comp hF)))
  have hLt : IsPolyTime fun s => ltRaw (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    polyNatLt (hA.comp hF) (hA.comp hA)
  have hBound : IsPolyTime fun s => decide (decodeNat (firstFrame (afterFrame s)) <
      decodeNat (firstFrame s)) :=
    polyNatLt (hA.comp hF) hF
  have hN := hX.comp hF
  have hEs := (hX.comp hA).comp hF
  have hKb := (hX.comp hA).comp hA
  have hL := hW.comp hF
  have hJ := (hW.comp hA).comp hF
  have hM := (hW.comp hA).comp hA
  have hR := (hM.comp hF).comp hF
  have p₁ := polyFrameLt (MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst []) hM
  have p₂ := polyNotB (polyFrameLt hKb hM)
  have p₃ := polyAllF (P := fun N e => decide (decodeNat (firstFrame e) < decodeNat N))
    hBound hN hM
  have p₄ := polyAllF hMember (polyPack hEs (polyPack hR hM)) hM
  have p₅ := polyFrameCountEq hN hL
  have p₆ := polyAll2 hLt (MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst [])
    hL (Cslib.Complexity.PolynomialEncoding.StreamScan.polyAppend (hL.comp hA)
      (hN.comp Cslib.Complexity.PolynomialEncoding.StreamScan.polyDelimit))
  have p₇ := polyAll2 hDom (polyPack hEs hM) hL hJ
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and (combine Bool.and p₁ p₂) p₃) p₄) p₅) p₆) p₇

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits :=
    Cslib.Complexity.PolynomialEncoding.StreamScan.polyBlocks _ _ _
  have hX := polyFirstFrame.comp hu
  have hW := polyAfterFrame.comp hu
  have hinst : PolyDecodable ConnectedDominatingSetInstance :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod
      (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
      polyDecodable_nat)
  have hwit : PolyDecodable Witness :=
    polyDecodable_prod (polyDecodable_list polyDecodable_nat) (polyDecodable_prod
      (polyDecodable_list polyDecodable_nat) (polyDecodable_list (polyDecodable_prod
        polyDecodable_nat (polyDecodable_prod polyDecodable_nat polyDecodable_nat))))
  have hgc := (Cslib.Complexity.PolynomialEncoding.StreamScan.polyPair
    (hX.comp polyColoringInput) (hW.comp polyFirstFrame)).comp
      GraphColoring.Verification.isPolyTime_gcCheck
  have h := combine Bool.and (combine Bool.and (combine Bool.and (hinst _ hX)
    (hwit _ (hW.comp polyAfterFrame))) hgc) (polyCheckRaw hX (hW.comp polyAfterFrame))
  refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw h fun q => ?_
  obtain ⟨x, w⟩ := q
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits_encode, verify]

/-! ### Membership in NP -/

/-- **CONNECTED DOMINATING SET belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem connectedDominatingSet_mem_NP :
    connectedDominatingSetDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 300 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_one]
  cases hx : bitDecode (α := ConnectedDominatingSetInstance) x with
  | none =>
    simp [connectedDominatingSetDec, hx, verify]
  | some i =>
    simp only [connectedDominatingSetDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨w₁, hw₁, hc₁⟩ := (GraphColoring.Verification.graphColoringDec_iff
        (coloringInput x)).mp ((graphColoringDec_coloringInput hx).mpr hw)
      obtain ⟨c, hc, hvs, hjs, hms, hvb, hjb, hmsb⟩ := check_complete hf
      refine ⟨delimit w₁ ++ bitEncode c, ?_, ?_⟩
      · obtain ⟨n, E, K⟩ := i
        obtain ⟨vs, js, ms⟩ := c
        dsimp only at hvs hjs hms hvb hjb hmsb
        rw [GraphColoring.Verification.eval_witnessBound] at hw₁
        have hr := length_coloringInput_le hx
        have hnE : n ≤ 2 * E.length + 1 := le_of_feasible hf
        have hEx : E.length ≤ x.length := decoded_middle_list_length_le hx
        have h₁ : (bitEncode vs).length ≤ n * (2 * n + 1) :=
          bounded_nat_list_encode_length_le vs n hvs.le hvb
        have h₂ : (bitEncode js).length ≤ n * (2 * n + 1) :=
          bounded_nat_list_encode_length_le js n hjs.le hjb
        have h₃ : (bitEncode ms).length ≤ n * (10 * n + 5) :=
          (length_encode_triples_le ms n hmsb).trans (Nat.mul_le_mul_right _ hms)
        have hlen : (delimit w₁ ++ bitEncode (vs, js, ms)).length =
            2 * w₁.length + 1 + (2 * (bitEncode vs).length + 1 +
              (2 * (bitEncode js).length + 1 + (bitEncode ms).length)) := by
          change (delimit w₁ ++ (delimit (bitEncode vs) ++
            (delimit (bitEncode js) ++ bitEncode ms))).length = _
          simp only [List.length_append, length_delimit]
        rw [hlen]
        have hn : n ≤ 2 * x.length + 1 := by omega
        have hw₁' : w₁.length ≤ 15 * (2 * x.length + 1) ^ 2 :=
          hw₁.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2))
        have hnn : n * (2 * n + 1) ≤ (2 * x.length + 1) * (4 * x.length + 3) :=
          Nat.mul_le_mul hn (by omega)
        have hnn' : n * (10 * n + 5) ≤ (2 * x.length + 1) * (20 * x.length + 15) :=
          Nat.mul_le_mul hn (by omega)
        nlinarith
      · simp only [verify, hx, Option.isSome_some, afterFrame_delimit, bitDecode_bitEncode,
          firstFrame_delimit, hc₁, checkRaw_eq hx (bitDecode_bitEncode c), hc, Bool.and_self]
    · rintro ⟨w, -, hv⟩
      simp only [verify, Bool.and_eq_true] at hv
      obtain ⟨⟨⟨-, hW⟩, hgc⟩, hck⟩ := hv
      obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp hW
      have hw : WellFormed i := by
        obtain ⟨n, E, K⟩ := i
        unfold GraphColoring.Verification.gcCheck at hgc
        rw [decode_coloringInput hx] at hgc
        cases hcs : bitDecode (α := List (ℕ × ℕ)) (firstFrame w) with
        | none =>
          rw [hcs] at hgc
          cases hgc
        | some cs =>
          rw [hcs] at hgc
          exact (GraphColoring.Verification.sound hgc).1
      exact ⟨hw, check_sound hw (by rwa [checkRaw_eq hx hc] at hck)⟩

end MetaMathlibExt.Complexity.NPComplete.ConnectedDominatingSet
