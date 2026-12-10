/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`theories/proof/contract.v` in https://github.com/math-comp/fourcolor:
(c) Copyright 2006-2018 Microsoft Corporation and Inria.
Distributed under the terms of the CeCILL-B license.
Authors: Georges Gonthier
-/

module

public import MathlibExt.Combinatorics.FourColor.Birkhoff
public import MathlibExt.Combinatorics.FourColor.Patch
public import MathlibExt.Combinatorics.FourColor.Kempe

/-!
# Contract colourings

Ported from G. Gonthier's formal proof of the four colour theorem (math-comp/fourcolor, file
`contract.v`).

A *contract ring* for a contract `cc` is a proper ring whose darts other than the first lie in
the edge closure of `cc`. In a minimal counterexample satisfying Birkhoff's theorem, a valid
contract has no contract ring: a contract ring of a sparse contract has faces on both sides
(`sparse_contractRing`), it has at most one more dart than the contract (`contractRing_length_le`),
so Birkhoff's theorem excludes it for contracts of at most three edges, and a triad excludes it for
contracts of four edges. Deleting the edges of such a contract one at a time by two Walkup
transforms (`contractEdgeMap`) then yields a contract colouring by induction.

## Main definitions

* `Hypermap.contractRing`: Gonthier's `contract_ring`.
* `Hypermap.contractEdgeMap`: the map with the edge `{x, edge x}` deleted.

## Main statements

* `Hypermap.contractRing_length_le`: Gonthier's `contract_ring_max`.
* `Hypermap.MinimalCounterExample.sparse_contractRing`: Gonthier's `sparse_contract_ring`.
* `Hypermap.MinimalCounterExample.contract3_valid`, `Hypermap.MinimalCounterExample.triad_valid`.
* `Hypermap.MinimalCounterExample.contract_coloring_of_birkhoff`: a valid contract of a minimal
  counterexample has a contract colouring (Gonthier's `contract_coloring`).

Birkhoff's theorem enters as the hypothesis `Hypermap.BirkhoffProperty`.

## References

* math-comp/fourcolor, `theories/proof/contract.v`.
-/

@[expose] public section

namespace MetaMathlibExt.FourColor

namespace Hypermap

variable {G : Hypermap}

/-- Gonthier's `contract_ring cc r`: `r` is a proper ring (a face-simple `rlink` cycle) whose
darts other than the first lie in the edge closure of `cc`, so that contracting `cc` collapses
`r` to its first dart. -/
def contractRing (cc r : List G.Dart) : Prop :=
  G.SCycle G.rlink r ∧ G.properRing r ∧ ∀ y ∈ r.tail, y ∈ G.insertE cc

/-! ### Lists -/

/-- A list that is not an `S`-chain has two consecutive entries not related by `S`. -/
lemma exists_split_of_not_isChain {α : Type*} {S : α → α → Prop} :
    ∀ (L : List α) (a : α), ¬ List.IsChain S (a :: L) →
      ∃ u b c v, a :: L = u ++ b :: c :: v ∧ ¬ S b c
  | [], _, h => absurd (List.isChain_singleton _) h
  | c :: L, a, h => by
    rw [List.isChain_cons_cons] at h
    by_cases hac : S a c
    · obtain ⟨u, b, d, v, e, hbd⟩ := exists_split_of_not_isChain L c fun h' => h ⟨hac, h'⟩
      exact ⟨a :: u, b, d, v, by rw [e]; rfl, hbd⟩
    · exact ⟨[], a, c, L, rfl, hac⟩

/-- A cycle of length at least two whose links are all in `R` but not all in `S` can be rotated
so that its last link `a → b` is not in `S`. -/
lemma exists_rotate_of_not_cyclePath {α : Type*} {R S : α → α → Prop} {l : List α}
    (hl : 2 ≤ l.length) (hR : CyclePath R l) (hS : ¬ CyclePath S l) :
    ∃ n a b m, l.rotate n = b :: (m ++ [a]) ∧ List.IsChain R (b :: (m ++ [a])) ∧ R a b ∧
      ¬ S a b := by
  obtain ⟨n, a, b, m, e, hab⟩ : ∃ n a b m, l.rotate n = b :: (m ++ [a]) ∧ ¬ S a b := by
    match l, hl, hS with
    | c :: l', hl, hS =>
      change ¬ List.IsChain S (c :: l' ++ [c]) at hS
      obtain ⟨u, a, b, v, e, hab⟩ := exists_split_of_not_isChain _ c hS
      rcases List.eq_nil_or_concat v with rfl | ⟨v', c', rfl⟩
      · have e' : c :: l' ++ [c] = (u ++ [a]) ++ [b] := by simpa using e
        obtain ⟨e1, e2⟩ := List.append_inj' e' rfl
        cases e2
        rcases u with _ | ⟨d, u'⟩
        · simp only [List.nil_append, List.cons.injEq] at e1
          obtain ⟨rfl, rfl⟩ := e1
          simp at hl
        · simp only [List.cons_append, List.cons.injEq] at e1
          obtain ⟨rfl, rfl⟩ := e1
          exact ⟨0, a, c, u', by simp, hab⟩
      · have e' : c :: l' ++ [c] = (u ++ a :: b :: v') ++ [c'] := by simpa using e
        obtain ⟨e1, -⟩ := List.append_inj' e' rfl
        refine ⟨(u ++ [a]).length, a, b, v' ++ u, ?_, hab⟩
        rw [e1, show u ++ a :: b :: v' = (u ++ [a]) ++ (b :: v') by simp,
          List.rotate_append_length_eq]
        simp
  have hc := MetaMathlibExt.FourColor.cyclePath_rotate hR n
  rw [e] at hc
  change List.IsChain R (b :: (m ++ [a]) ++ [b]) at hc
  rw [List.isChain_append] at hc
  refine ⟨n, a, b, m, e, hc.1, ?_, hab⟩
  exact hc.2.2 a (by rw [← List.cons_append, List.getLast?_concat]; rfl) b rfl

/-- Maps a chain to a chain, given the target property on all entries but the first. -/
lemma isChain_map_of_mem {α β : Type*} {R : α → α → Prop} {S : β → β → Prop} (f : α → β)
    {P : α → Prop} (hRS : ∀ a c, R a c → P c → S (f a) (f c)) :
    ∀ (l : List α) (b : α), List.IsChain R (b :: l) → (∀ c ∈ l, P c) →
      List.IsChain S ((b :: l).map f)
  | [], _, _, _ => List.isChain_singleton _
  | c :: l, b, h, hP => by
    rw [List.isChain_cons_cons] at h
    rw [List.map_cons, List.map_cons, List.isChain_cons_cons]
    exact ⟨hRS b c h.1 (hP c List.mem_cons_self),
      isChain_map_of_mem f hRS l c h.2 fun d hd => hP d (List.mem_cons_of_mem _ hd)⟩

/-- Two distinct entries of a pairwise-related list are related one way or the other. -/
lemma pairwise_rel_or {α : Type*} {R : α → α → Prop} :
    ∀ {l : List α}, l.Pairwise R → ∀ {a b : α}, a ∈ l → b ∈ l → a ≠ b → R a b ∨ R b a
  | [], _, _, _, ha, _, _ => absurd ha List.not_mem_nil
  | c :: l, h, a, b, ha, hb, hab => by
    rw [List.pairwise_cons] at h
    rcases List.mem_cons.1 ha with ha' | ha' <;> rcases List.mem_cons.1 hb with hb' | hb'
    · exact absurd (ha'.trans hb'.symm) hab
    · subst ha'
      exact Or.inl (h.1 b hb')
    · subst hb'
      exact Or.inr (h.1 a ha')
    · exact pairwise_rel_or h.2 ha' hb' hab

/-! ### Skipping a dart in `edge` and `node` -/

section WalkupF

variable {z : G.Dart}

lemma walkupF_edge_val (u : (G.WalkupF z).Dart) :
    ((G.WalkupF z).edge u : G.Dart) = if G.edge u = z then G.edge z else G.edge u :=
  skipPerm_apply G.permF.nodePerm z u

lemma walkupF_cnode (u v : (G.WalkupF z).Dart) : (G.WalkupF z).cnode u v ↔ G.cnode u v :=
  WalkupE_cface G.permF z u v

lemma walkupF_cface_of_not {u : (G.WalkupF z).Dart}
    (hu : ¬ (G.cface u z ∨ G.cface u (G.edge z))) (v : (G.WalkupF z).Dart) :
    (G.WalkupF z).cface u v ↔ G.cface u v :=
  same_cskip_edge G.permF z hu v

lemma walkupF_cface_merge (hz : ¬ G.cface z (G.edge z)) {u : (G.WalkupF z).Dart}
    (hu : G.cface u z ∨ G.cface u (G.edge z)) (v : (G.WalkupF z).Dart) :
    (G.WalkupF z).cface u v ↔ (G.cface v z ∨ G.cface v (G.edge z)) :=
  cskip_edge_merge G.permF z hz hu v

/-- When `edge z = z`, the faces of `WalkupF z` are those of `G` with `z` skipped. -/
lemma walkupF_cface_of_edge_eq (hz : G.edge z = z) (u v : (G.WalkupF z).Dart) :
    (G.WalkupF z).cface u v ↔ G.cface u v := by
  have hfix : G.permF.glink z z := Or.inr (Or.inl hz)
  have hperm : (G.WalkupF z).facePerm = skipPerm G.facePerm z := by
    ext w
    exact congrArg Subtype.val (glink_fp_skip_edge G.permF z hfix w)
  change (G.WalkupF z).facePerm.SameCycle u v ↔ _
  rw [hperm]
  exact sameCycle_skipPerm G.facePerm z u v

end WalkupF

/-! ### Precubic maps -/

/-- An injective map that sends node cycles into node cycles reflects precubicity. -/
theorem precubic_of_cnode {H : Hypermap} (h : H.Dart → G.Dart) (hinj : Function.Injective h)
    (hn : ∀ u v, H.cnode u v → G.cnode (h u) (h v)) (hG : G.Precubic) : H.Precubic := by
  intro u
  have hn0 : 0 < Function.minimalPeriod G.node (h u) :=
    Function.minimalPeriod_pos_of_mem_periodicPts (mem_periodicPts_node _)
  have key : ∀ j, ∃ i < Function.minimalPeriod G.node (h u),
      G.node^[i] (h u) = h (H.node^[j] u) := by
    intro j
    have hc : H.cnode u (H.node^[j] u) := sameCycle_of_pow_eq j (H.nodePerm_pow_apply j u)
    obtain ⟨i, hi⟩ := (hn _ _ hc).exists_nat_pow_eq
    rw [nodePerm_pow_apply] at hi
    exact ⟨i % _, Nat.mod_lt _ hn0, by rw [Function.iterate_mod_minimalPeriod_eq, hi]⟩
  choose f hf1 hf2 using key
  have hcard : (Finset.range (Function.minimalPeriod H.node u)).card ≤
      (Finset.range (Function.minimalPeriod G.node (h u))).card := by
    refine Finset.card_le_card_of_injOn f (fun j _ => by simpa using hf1 j) ?_
    intro a ha b hb e
    have h1 := hf2 a
    rw [e, hf2 b] at h1
    exact Function.iterate_injOn_Iio_minimalPeriod (by simpa using hb) (by simpa using ha)
      (hinj h1) |>.symm
  simp only [Finset.card_range] at hcard
  exact hcard.trans (hG (h u))

/-- `y` lies in the face of `x` or in the face of `edge x`. -/
def edgeFaces (x y : G.Dart) : Prop := G.cface y x ∨ G.cface y (G.edge x)

lemma edgeFaces_cases {x y : G.Dart} (h : G.edgeFaces x y) :
    ∃ x₀, (x₀ = x ∨ x₀ = G.edge x) ∧ G.cface y x₀ := by
  rcases h with h | h
  exacts [⟨x, Or.inl rfl, h⟩, ⟨G.edge x, Or.inr rfl, h⟩]

lemma edgeFaces_of_cface {x x₀ y : G.Dart} (hx₀ : x₀ = x ∨ x₀ = G.edge x)
    (h : G.cface y x₀) : G.edgeFaces x y := by
  rcases hx₀ with rfl | rfl
  exacts [Or.inl h, Or.inr h]

lemma edgeFaces_other (hp : G.Plain) {x x₀ y : G.Dart} (hx₀ : x₀ = x ∨ x₀ = G.edge x)
    (h : G.edgeFaces x y) (hn : ¬ G.cface y x₀) : G.cface y (G.edge x₀) := by
  rcases hx₀ with rfl | rfl
  · exact h.resolve_left hn
  · rw [hp.edge_edge]
    exact h.resolve_right hn

lemma properRing_length {r : List G.Dart} (h : G.properRing r) : 2 ≤ r.length := by
  match r, h with
  | [], h => exact h.elim
  | [_], h => exact h.elim
  | [_, _], _ => exact le_rfl
  | _ :: _ :: _ :: _, _ => simp

lemma ccColorable_nil (h : G.FourColorable) : G.CcColorable [] := by
  obtain ⟨k, hk⟩ := (fourColorable_iff_exists_coloring G).1 h
  exact ⟨k, fun y => iff_of_false (hk.1 y) (by simp [insertE]), hk.2⟩

/-! ### Deleting an edge

Gonthier's `contract_coloring` removes an edge `{x, edge x}` of a plain map by two Walkup
transforms: `WalkupF x` skips `x` in `edge` and `node`, which makes `edge x` a fixed point of
`edge`, and a second `WalkupF` skips `edge x`. The faces of `x` and `edge x` merge. -/

section ContractEdge

variable (x : G.Dart) (hx : G.edge x ≠ x)

/-- The dart `edge x` of `WalkupF x`. -/
def contractEdgeDart : (G.WalkupF x).Dart := ⟨G.edge x, hx⟩

/-- The map obtained from `G` by deleting the edge `{x, edge x}`: the faces on its two sides
merge. -/
noncomputable abbrev contractEdgeMap : Hypermap :=
  (G.WalkupF x).WalkupF (contractEdgeDart x hx)

/-- The dart of `G` underlying a dart of `contractEdgeMap x hx`. -/
def contractEdgeVal (w : (contractEdgeMap x hx).Dart) : G.Dart := w.1.1

variable {x hx}

lemma contractEdgeVal_ne (w : (contractEdgeMap x hx).Dart) : contractEdgeVal x hx w ≠ x :=
  w.1.2

lemma contractEdgeVal_ne_edge (w : (contractEdgeMap x hx).Dart) :
    contractEdgeVal x hx w ≠ G.edge x :=
  fun e => w.2 (Subtype.ext e)

lemma contractEdgeVal_injective : Function.Injective (contractEdgeVal x hx) :=
  fun _ _ e => Subtype.ext (Subtype.ext e)

lemma exists_contractEdgeVal {y : G.Dart} (h₁ : y ≠ x) (h₂ : y ≠ G.edge x) :
    ∃ w, contractEdgeVal x hx w = y :=
  ⟨⟨⟨y, h₁⟩, fun e => h₂ (congrArg Subtype.val e)⟩, rfl⟩

lemma contractEdgeVal_mem_range (y : G.Dart) :
    (∃ w, contractEdgeVal x hx w = y) ↔ y ≠ x ∧ y ≠ G.edge x :=
  ⟨fun ⟨w, hw⟩ => hw ▸ ⟨contractEdgeVal_ne w, contractEdgeVal_ne_edge w⟩,
    fun h => exists_contractEdgeVal h.1 h.2⟩

lemma card_contractEdgeMap :
    Fintype.card (contractEdgeMap x hx).Dart + 2 = Fintype.card G.Dart := by
  have h1 := card_S_Walkup G.permF x
  have h2 := card_S_Walkup (G.WalkupF x).permF (contractEdgeDart x hx)
  change Fintype.card G.Dart = Fintype.card (G.WalkupF x).Dart + 1 at h1
  change Fintype.card (G.WalkupF x).Dart = Fintype.card (contractEdgeMap x hx).Dart + 1 at h2
  omega

lemma walkupF_edge_contractEdgeDart (hp : G.Plain) :
    (G.WalkupF x).edge (contractEdgeDart x hx) = contractEdgeDart x hx := by
  apply Subtype.ext
  rw [walkupF_edge_val]
  simp [contractEdgeDart, hp.edge_edge]

lemma contractEdgeVal_edge (hp : G.Plain) (w : (contractEdgeMap x hx).Dart) :
    contractEdgeVal x hx ((contractEdgeMap x hx).edge w) = G.edge (contractEdgeVal x hx w) := by
  have hfix := walkupF_edge_contractEdgeDart (hx := hx) hp
  have h1 : (G.WalkupF x).edge w.1 ≠ contractEdgeDart x hx := by
    intro e
    exact w.2 ((G.WalkupF x).edge_injective (e.trans hfix.symm))
  have h2 : G.edge (contractEdgeVal x hx w) ≠ x := by
    intro e
    apply contractEdgeVal_ne_edge w
    have := congrArg G.edge e
    rwa [hp.edge_edge] at this
  change ((((G.WalkupF x).WalkupF (contractEdgeDart x hx)).edge w : (G.WalkupF x).Dart) :
    G.Dart) = _
  rw [walkupF_edge_val, ite_eq_right h1, walkupF_edge_val]
  exact ite_eq_right h2

lemma contractEdge_cnode (u v : (contractEdgeMap x hx).Dart) :
    (contractEdgeMap x hx).cnode u v ↔ G.cnode (contractEdgeVal x hx u) (contractEdgeVal x hx v) :=
  (walkupF_cnode u v).trans (walkupF_cnode u.1 v.1)

lemma contractEdge_cface_iff (hp : G.Plain) (u v : (contractEdgeMap x hx).Dart) :
    (contractEdgeMap x hx).cface u v ↔ (G.WalkupF x).cface u.1 v.1 :=
  walkupF_cface_of_edge_eq (walkupF_edge_contractEdgeDart hp) u v

/-- In `contractEdgeMap x hx`, the faces of `x` and `edge x` merge. -/
lemma contractEdge_cface_in (hp : G.Plain) (hb : G.Bridgeless) {u : (contractEdgeMap x hx).Dart}
    (hu : G.cface (contractEdgeVal x hx u) x ∨ G.cface (contractEdgeVal x hx u) (G.edge x))
    (v : (contractEdgeMap x hx).Dart) :
    (contractEdgeMap x hx).cface u v ↔
      (G.cface (contractEdgeVal x hx v) x ∨ G.cface (contractEdgeVal x hx v) (G.edge x)) :=
  (contractEdge_cface_iff hp u v).trans (walkupF_cface_merge (hb x) hu v.1)

/-- In `contractEdgeMap x hx`, the faces away from `x` and `edge x` are those of `G`. -/
lemma contractEdge_cface_out (hp : G.Plain) {u : (contractEdgeMap x hx).Dart}
    (hu : ¬ (G.cface (contractEdgeVal x hx u) x ∨ G.cface (contractEdgeVal x hx u) (G.edge x)))
    (v : (contractEdgeMap x hx).Dart) :
    (contractEdgeMap x hx).cface u v ↔ G.cface (contractEdgeVal x hx u) (contractEdgeVal x hx v) :=
  (contractEdge_cface_iff hp u v).trans (walkupF_cface_of_not hu v.1)

lemma contractEdge_plain (hp : G.Plain) : (contractEdgeMap x hx).Plain := by
  intro w
  refine ⟨contractEdgeVal_injective ?_, fun e => (hp (contractEdgeVal x hx w)).2 ?_⟩
  · rw [contractEdgeVal_edge hp, contractEdgeVal_edge hp, hp.edge_edge]
  · rw [← contractEdgeVal_edge hp, e]

lemma contractEdge_planar (hpl : G.Planar) : (contractEdgeMap x hx).Planar :=
  planar_WalkupF _ _ (planar_WalkupF _ _ hpl)

lemma contractEdge_precubic (hc : G.Precubic) : (contractEdgeMap x hx).Precubic :=
  precubic_of_cnode (contractEdgeVal x hx) contractEdgeVal_injective
    (fun u v h => (contractEdge_cnode u v).1 h) hc

lemma contractEdge_cface_of (hp : G.Plain) (hb : G.Bridgeless) {u v : (contractEdgeMap x hx).Dart}
    (h : G.cface (contractEdgeVal x hx u) (contractEdgeVal x hx v)) :
    (contractEdgeMap x hx).cface u v := by
  by_cases hu : G.edgeFaces x (contractEdgeVal x hx u)
  · refine (contractEdge_cface_in hp hb hu v).2 ?_
    rcases hu with h1 | h1
    exacts [Or.inl (cface_trans (cface_symm h) h1), Or.inr (cface_trans (cface_symm h) h1)]
  · exact (contractEdge_cface_out hp hu v).2 h

lemma contractEdge_simple (hp : G.Plain) (hb : G.Bridgeless)
    {p : List (contractEdgeMap x hx).Dart} (hs : (contractEdgeMap x hx).Simple p) :
    G.Simple (p.map (contractEdgeVal x hx)) := by
  unfold Simple at *
  rw [List.pairwise_map]
  exact hs.imp fun hn hc => hn (contractEdge_cface_of hp hb hc)

lemma contractEdge_rlink_of (hp : G.Plain) {a b : (contractEdgeMap x hx).Dart}
    (hab : (contractEdgeMap x hx).rlink a b) (hb : ¬ G.edgeFaces x (contractEdgeVal x hx b)) :
    G.rlink (contractEdgeVal x hx a) (contractEdgeVal x hx b) := by
  have := (contractEdge_cface_out hp hb ((contractEdgeMap x hx).edge a)).1 (cface_symm hab)
  rw [contractEdgeVal_edge hp] at this
  exact cface_symm this

lemma contractEdge_bad_link (hp : G.Plain) {a b : (contractEdgeMap x hx).Dart}
    (hab : (contractEdgeMap x hx).rlink a b)
    (hn : ¬ G.rlink (contractEdgeVal x hx a) (contractEdgeVal x hx b)) :
    G.edgeFaces x (G.edge (contractEdgeVal x hx a)) ∧ G.edgeFaces x (contractEdgeVal x hx b) := by
  have hb : G.edgeFaces x (contractEdgeVal x hx b) := by
    by_contra hc
    exact hn (contractEdge_rlink_of hp hab hc)
  refine ⟨?_, hb⟩
  by_contra hc
  rw [← contractEdgeVal_edge hp] at hc
  have := (contractEdge_cface_out hp hc b).1 hab
  rw [contractEdgeVal_edge hp] at this
  exact hn this

lemma contractEdge_properRing (hp : G.Plain) {p : List (contractEdgeMap x hx).Dart}
    (h : (contractEdgeMap x hx).properRing p) : G.properRing (p.map (contractEdgeVal x hx)) := by
  match p, h with
  | [], h => exact h.elim
  | [_], h => exact h.elim
  | [a, b], h =>
    change G.edge (contractEdgeVal x hx a) ≠ contractEdgeVal x hx b
    intro e
    apply h
    apply contractEdgeVal_injective
    rw [contractEdgeVal_edge hp, e]
  | _ :: _ :: _ :: _, _ => exact properRing_of_three_le (by simp)

/-- A cycle through `x₀` closed by a chain from `b` to `a`. -/
lemma cyclePath_cons_of_isChain {α : Type*} {R : α → α → Prop} {x₀ a b : α} {m : List α}
    (h₁ : R x₀ b) (h₂ : List.IsChain R (b :: (m ++ [a]))) (h₃ : R a x₀) :
    CyclePath R (x₀ :: b :: (m ++ [a])) := by
  change List.IsChain R (x₀ :: b :: (m ++ [a]) ++ [x₀])
  rw [List.cons_append, List.cons_append, List.isChain_cons_cons]
  refine ⟨h₁, ?_⟩
  rw [← List.cons_append, List.isChain_append]
  refine ⟨h₂, List.isChain_singleton _, fun y hy z hz => ?_⟩
  rw [← List.cons_append, List.getLast?_concat] at hy
  cases hy
  cases hz
  exact h₃

/-- Contract rings of the map with the edge `{x, edge x}` deleted give contract rings of `G`, for
a contract containing that edge (the ring part of Gonthier's `contract_coloring`). -/
theorem contractEdge_not_contractRing (hp : G.Plain) (hb : G.Bridgeless) {cc : List G.Dart}
    {cc₂ : List (contractEdgeMap x hx).Dart}
    (hC : ∀ w ∈ (contractEdgeMap x hx).insertE cc₂, contractEdgeVal x hx w ∈ G.insertE cc)
    (hxC : x ∈ G.insertE cc) (hexC : G.edge x ∈ G.insertE cc)
    (hring : ∀ q, ¬ G.contractRing cc q) (p : List (contractEdgeMap x hx).Dart) :
    ¬ (contractEdgeMap x hx).contractRing cc₂ p := by
  rintro ⟨⟨hcyc, hsim⟩, hpr, hcon⟩
  have hsimG := contractEdge_simple hp hb hsim
  have hlen := properRing_length hpr
  obtain ⟨w₀, p₀, rfl⟩ : ∃ w₀ p₀, p = w₀ :: p₀ := by
    rcases p with _ | ⟨w₀, p₀⟩
    · simp at hlen
    · exact ⟨w₀, p₀, rfl⟩
  by_cases hcycG : CyclePath G.rlink ((w₀ :: p₀).map (contractEdgeVal x hx))
  · refine hring _ ⟨⟨hcycG, hsimG⟩, contractEdge_properRing hp hpr, fun y hy => ?_⟩
    simp only [List.map_cons, List.tail_cons] at hy
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hy
    exact hC w (hcon w hw)
  have hS : ¬ CyclePath (fun u v => G.rlink (contractEdgeVal x hx u) (contractEdgeVal x hx v))
      (w₀ :: p₀) :=
    fun hc => hcycG (cyclePath_map_iff _ |>.2 hc)
  obtain ⟨n, a, b, m, e, hch, hab, hnab⟩ := exists_rotate_of_not_cyclePath hlen hcyc hS
  obtain ⟨hxa, hxb⟩ := contractEdge_bad_link hp hab hnab
  obtain ⟨x₀, hx₀, hax₀⟩ := edgeFaces_cases hxa
  have hbx₀ : G.cface (contractEdgeVal x hx b) (G.edge x₀) :=
    edgeFaces_other hp hx₀ hxb fun hc => hnab (cface_trans hax₀ (cface_symm hc))
  have hsimR : (contractEdgeMap x hx).Simple (b :: (m ++ [a])) := by
    rw [← e, simple_rotate]
    exact hsim
  have hout : ∀ w ∈ m ++ [a], ¬ G.edgeFaces x (contractEdgeVal x hx w) := by
    intro w hw hxw
    exact (List.pairwise_cons.1 hsimR).1 w hw ((contractEdge_cface_in hp hb hxb w).2 hxw)
  have hchG : List.IsChain G.rlink ((b :: (m ++ [a])).map (contractEdgeVal x hx)) :=
    isChain_map_of_mem (contractEdgeVal x hx)
      (P := fun c => ¬ G.edgeFaces x (contractEdgeVal x hx c))
      (fun u v huv hv => contractEdge_rlink_of hp huv hv) _ b hch hout
  have emap : (b :: (m ++ [a])).map (contractEdgeVal x hx) =
      contractEdgeVal x hx b :: (m.map (contractEdgeVal x hx) ++ [contractEdgeVal x hx a]) := by
    simp
  rw [emap] at hchG
  set q₁ := x₀ :: (b :: (m ++ [a])).map (contractEdgeVal x hx) with hq₁
  have hcycq : CyclePath G.rlink q₁ := by
    rw [hq₁, emap]
    exact cyclePath_cons_of_isChain (cface_symm hbx₀) hchG hax₀
  have hsimq : G.Simple q₁ := by
    rw [hq₁, simple_cons]
    refine ⟨?_, contractEdge_simple hp hb hsimR⟩
    rintro ⟨y, hy, hxy⟩
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hy
    rcases List.mem_cons.1 hw with rfl | hw
    · exact hb x₀ (cface_trans hxy hbx₀)
    · exact hout w hw (edgeFaces_of_cface hx₀ (cface_symm hxy))
  have hw₀ : contractEdgeVal x hx w₀ ∈ q₁ := by
    rw [hq₁]
    refine List.mem_cons_of_mem _ (List.mem_map_of_mem ?_)
    rw [← e, List.mem_rotate]
    exact List.mem_cons_self
  obtain ⟨i₂, q₂, hq₂⟩ := exists_rotate_eq_cons hw₀
  have hsimR₂ : G.Simple (contractEdgeVal x hx w₀ :: q₂) := by
    rw [← hq₂, simple_rotate]
    exact hsimq
  refine hring _ ⟨⟨hq₂ ▸ (cyclePath_rotate _ _ i₂).2 hcycq, hsimR₂⟩, properRing_of_three_le ?_, ?_⟩
  · have h1 := congrArg List.length hq₂
    have h2 := congrArg List.length e
    rw [List.length_rotate] at h1 h2
    simp only [hq₁, List.length_cons, List.length_map, List.length_append] at h1 h2 hlen ⊢
    omega
  · intro y hy
    have hyw : y ≠ contractEdgeVal x hx w₀ := by
      rintro rfl
      exact (List.nodup_cons.1 hsimR₂.nodup).1 hy
    have hyq : y ∈ q₁ := by
      rw [← List.mem_rotate (n := i₂), hq₂]
      exact List.mem_cons_of_mem _ hy
    rw [hq₁] at hyq
    rcases List.mem_cons.1 hyq with rfl | hyq
    · rcases hx₀ with rfl | rfl
      exacts [hxC, hexC]
    · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hyq
      rw [← e, List.mem_rotate] at hu
      rcases List.mem_cons.1 hu with rfl | hu
      · exact absurd rfl hyw
      · exact hC u (hcon u hu)

/-- Deleting an edge of a contract keeps a map bridgeless when `G` has no contract ring. -/
theorem contractEdge_bridgeless (hp : G.Plain) (hb : G.Bridgeless) {cc : List G.Dart}
    (hxC : x ∈ G.insertE cc) (hexC : G.edge x ∈ G.insertE cc)
    (hring : ∀ q, ¬ G.contractRing cc q) : (contractEdgeMap x hx).Bridgeless := by
  intro w hw
  by_cases hxw : G.edgeFaces x (contractEdgeVal x hx w)
  · have hxe := (contractEdge_cface_in hp hb hxw _).1 hw
    rw [contractEdgeVal_edge hp] at hxe
    obtain ⟨x₀, hx₀, hwx₀⟩ := edgeFaces_cases hxw
    have hex₀ : G.cface (G.edge (contractEdgeVal x hx w)) (G.edge x₀) :=
      edgeFaces_other hp hx₀ hxe fun hc => hb _ (cface_trans hwx₀ (cface_symm hc))
    refine hring [contractEdgeVal x hx w, G.edge x₀] ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · change List.IsChain G.rlink [contractEdgeVal x hx w, G.edge x₀, contractEdgeVal x hx w]
      simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
      refine ⟨hex₀, ?_⟩
      unfold rlink
      rw [hp.edge_edge]
      exact cface_symm hwx₀
    · rw [Simple, List.pairwise_pair]
      exact fun hc => hb x₀ (cface_trans (cface_symm hwx₀) hc)
    · change G.edge (contractEdgeVal x hx w) ≠ G.edge x₀
      intro e
      have := G.edge_injective e
      rcases hx₀ with rfl | rfl
      exacts [contractEdgeVal_ne w this, contractEdgeVal_ne_edge w this]
    · intro y hy
      simp only [List.tail_cons, List.mem_singleton] at hy
      subst hy
      rcases hx₀ with rfl | rfl
      · exact hexC
      · rw [hp.edge_edge]
        exact hxC
  · have := (contractEdge_cface_out hp hxw _).1 hw
    rw [contractEdgeVal_edge hp] at this
    exact hb _ this

/-- If no dart of the deleted-edge map lies in the face of `y`, none lies in the face of
`edge y` (Gonthier's `ae0`). -/
lemma contractEdge_face_trivial (hp : G.Plain) (hb : G.Bridgeless) (hpc : G.Precubic)
    {y : G.Dart} (hy : ¬ ∃ w, G.cface y (contractEdgeVal x hx w)) :
    ¬ ∃ w, G.cface (G.edge y) (contractEdgeVal x hx w) := by
  have hmem : ∀ z, G.cface y z → z = x ∨ z = G.edge x := fun z hz => by
    by_contra hc
    push Not at hc
    obtain ⟨w, hw⟩ := exists_contractEdgeVal (hx := hx) hc.1 hc.2
    exact hy ⟨w, hw ▸ hz⟩
  have hy₁ := hmem y (G.cface_refl y)
  have hy₂ := hmem (G.face y) (G.cface_face y)
  have hne : G.face y ≠ G.edge y := fun e => hb y (e ▸ G.cface_face y)
  have hfy : G.face y = y := by
    rcases hy₁ with rfl | rfl <;> rcases hy₂ with h2 | h2
    · exact h2
    · exact absurd h2 hne
    · rw [hp.edge_edge] at hne
      exact absurd h2 hne
    · exact h2
  have hny : G.node y = G.edge y := by
    have := hp.node_face y
    rwa [hfy] at this
  have hey : G.edge y = x ∨ G.edge y = G.edge x := by
    rcases hy₁ with rfl | rfl
    · exact Or.inr rfl
    · exact Or.inl (hp.edge_edge x)
  have hpos : 0 < Function.minimalPeriod G.node y :=
    Function.minimalPeriod_pos_of_mem_periodicPts (mem_periodicPts_node y)
  have hit := Function.iterate_minimalPeriod (f := G.node) (x := y)
  obtain h | h | h : Function.minimalPeriod G.node y = 1 ∨ Function.minimalPeriod G.node y = 2 ∨
      Function.minimalPeriod G.node y = 3 := by
    have := hpc y
    omega
  · rw [h] at hit
    exact absurd (hny.symm.trans hit) (hp y).2
  · rw [h] at hit
    change G.node (G.node y) = y at hit
    rw [hny] at hit
    have hfe : G.face (G.edge y) = G.edge y :=
      G.node_injective (by rw [G.node_face_edge, hit])
    rintro ⟨w, hw⟩
    obtain ⟨i, hi⟩ := hw
    rw [Equiv.Perm.zpow_apply_eq_self_of_apply_eq_self hfe] at hi
    rcases hey with h' | h'
    · exact contractEdgeVal_ne w (hi.symm.trans h')
    · exact contractEdgeVal_ne_edge w (hi.symm.trans h')
  · rw [h] at hit
    change G.node (G.node (G.node y)) = y at hit
    exfalso
    set z := G.node (G.edge y) with hz
    have hnz : G.node z = y := by rw [hz, ← hny, hit]
    have h1 : G.face (G.edge z) = G.edge y := G.face_edge_node (G.edge y)
    have h2 : G.face (G.edge y) = z := G.node_injective (by rw [G.node_face_edge, hnz])
    have h3 : G.cface (G.edge z) z := by
      refine cface_trans (G.cface_face _) ?_
      rw [h1]
      have := G.cface_face (G.edge y)
      rwa [h2] at this
    exact hb z (cface_symm h3)

/-- A contract colouring of the deleted-edge map lifts to `G` (the colouring part of Gonthier's
`contract_coloring`). -/
theorem contractEdge_ccColorable (hp : G.Plain) (hb : G.Bridgeless) (hpc : G.Precubic)
    {cc : List G.Dart} {cc₂ : List (contractEdgeMap x hx).Dart}
    (hC : ∀ w, w ∈ (contractEdgeMap x hx).insertE cc₂ ↔ contractEdgeVal x hx w ∈ G.insertE cc)
    (hxC : x ∈ G.insertE cc) (hexC : G.edge x ∈ G.insertE cc)
    {k : (contractEdgeMap x hx).Dart → Color} (hk : (contractEdgeMap x hx).CcColoring cc₂ k) :
    G.CcColorable cc := by
  have hkH : ∀ a b : (contractEdgeMap x hx).Dart, (contractEdgeMap x hx).cface a b → k a = k b :=
    fun a b hab => Equiv.Perm.SameCycle.eq_of_invariant (σ := (contractEdgeMap x hx).facePerm) k
      (fun c => hk.2 c) hab
  have hkF : ∀ a b, G.cface (contractEdgeVal x hx a) (contractEdgeVal x hx b) → k a = k b :=
    fun a b hab => hkH a b (contractEdge_cface_of hp hb hab)
  have k0v : ∀ w, pickColor (contractEdgeVal x hx) k (contractEdgeVal x hx w) = k w :=
    fun w => pickColor_eq hkF (G.cface_refl _)
  have k0e : pickColor (contractEdgeVal x hx) k (G.edge x) =
      pickColor (contractEdgeVal x hx) k x := by
    by_cases h1 : ∃ w, G.cface x (contractEdgeVal x hx w)
    · obtain ⟨w, hw⟩ := h1
      by_cases h2 : ∃ w, G.cface (G.edge x) (contractEdgeVal x hx w)
      · obtain ⟨w₁, hw₁⟩ := h2
        rw [pickColor_eq hkF hw, pickColor_eq hkF hw₁]
        exact (hkH w w₁ ((contractEdge_cface_in hp hb (Or.inl (cface_symm hw)) w₁).2
          (Or.inr (cface_symm hw₁)))).symm
      · refine absurd ⟨w, ?_⟩ (contractEdge_face_trivial hp hb hpc h2)
        rw [hp.edge_edge]
        exact hw
    · have h2 := contractEdge_face_trivial hp hb hpc h1
      unfold pickColor
      simp only [h1, h2, ↓reduceDIte]
  refine ⟨pickColor (contractEdgeVal x hx) k, fun y => ?_,
    fun y => pickColor_congr hkF (cface_symm (G.cface_face y))⟩
  by_cases hy₁ : y = x
  · subst hy₁
    exact iff_of_true k0e hxC
  by_cases hy₂ : y = G.edge x
  · subst hy₂
    rw [hp.edge_edge]
    exact iff_of_true k0e.symm hexC
  obtain ⟨w, rfl⟩ := exists_contractEdgeVal (hx := hx) hy₁ hy₂
  rw [← contractEdgeVal_edge hp, k0v, k0v, ← hC]
  exact hk.1 w

variable (x hx) in
/-- The contract `cc` read in the deleted-edge map: the entries of `cc` other than `x` and
`edge x`. -/
def contractEdgeList (cc : List G.Dart) : List (contractEdgeMap x hx).Dart :=
  cc.filterMap fun y =>
    if h : y ≠ x ∧ y ≠ G.edge x then some ⟨⟨y, h.1⟩, fun e => h.2 (congrArg Subtype.val e)⟩
    else none

lemma mem_contractEdgeList {cc : List G.Dart} (w : (contractEdgeMap x hx).Dart) :
    w ∈ contractEdgeList x hx cc ↔ contractEdgeVal x hx w ∈ cc := by
  rw [contractEdgeList, List.mem_filterMap]
  constructor
  · rintro ⟨y, hy, hw⟩
    split_ifs at hw with h
    obtain rfl := Option.some.inj hw
    exact hy
  · intro hw
    refine ⟨contractEdgeVal x hx w, hw, ?_⟩
    rw [dite_eq_left ⟨contractEdgeVal_ne w, contractEdgeVal_ne_edge w⟩]
    rfl

lemma length_contractEdgeList (cc : List G.Dart) : (contractEdgeList x hx cc).length ≤ cc.length :=
  List.length_filterMap_le _ _

lemma mem_insertE_contractEdgeList (hp : G.Plain) {cc : List G.Dart}
    (w : (contractEdgeMap x hx).Dart) :
    w ∈ (contractEdgeMap x hx).insertE (contractEdgeList x hx cc) ↔
      contractEdgeVal x hx w ∈ G.insertE (x :: cc) := by
  have hpH := contractEdge_plain (hx := hx) hp
  rw [mem_insertE hpH, mem_insertE hp]
  constructor
  · rintro ⟨v, hv, hwv⟩
    rw [mem_contractEdgeList] at hv
    refine ⟨contractEdgeVal x hx v, List.mem_cons_of_mem _ hv, ?_⟩
    rcases (hpH.cedge_iff w v).1 hwv with rfl | rfl
    · exact G.cedge_refl _
    · rw [contractEdgeVal_edge hp]
      exact G.cedge_edge _
  · rintro ⟨y, hy, hwy⟩
    rcases (hp.cedge_iff _ y).1 hwy with rfl | rfl
    · refine ⟨w, ?_, (contractEdgeMap x hx).cedge_refl _⟩
      rw [mem_contractEdgeList]
      rcases List.mem_cons.1 hy with h | h
      · exact absurd h (contractEdgeVal_ne w)
      · exact h
    · refine ⟨(contractEdgeMap x hx).edge w, ?_, (contractEdgeMap x hx).cedge_edge _⟩
      rw [mem_contractEdgeList, contractEdgeVal_edge hp]
      rcases List.mem_cons.1 hy with h | h
      · refine absurd ?_ (contractEdgeVal_ne_edge w)
        have := congrArg G.edge h
        rwa [hp.edge_edge] at this
      · exact h

end ContractEdge

/-! ### Contract rings -/

/-- Gonthier's `contract_ring_max`: a contract ring has at most one more dart than the
contract. -/
theorem contractRing_length_le (geo : G.PlanarBridgelessPlainConnected) {cc p : List G.Dart}
    (h : G.contractRing cc p) : p.length ≤ cc.length + 1 := by
  obtain ⟨hr, hpr, hcon⟩ := h
  obtain ⟨x, p', rfl⟩ : ∃ x p', p = x :: p' := by
    rcases p with _ | ⟨x, p'⟩
    · exact hpr.elim
    · exact ⟨x, p', rfl⟩
  have hnd : (x :: p').Nodup := hr.2.nodup
  have hf : ∀ t ∈ p', ∃ z ∈ cc, G.cedge t z := fun t ht =>
    (mem_insertE geo.plain cc t).1 (hcon t ht)
  choose! f hf₁ hf₂ using hf
  have hinj : Set.InjOn f p'.toFinset := by
    intro a ha b hb e
    rw [Finset.mem_coe, List.mem_toFinset] at ha hb
    have hab : G.cedge a b := cedge_trans (hf₂ a ha) (cedge_symm (e ▸ hf₂ b hb))
    rcases (geo.plain.cedge_iff a b).1 hab with h | h
    · exact h.symm
    · exact absurd (h ▸ mem_diskN_of_mem (List.mem_cons_of_mem _ hb))
        (diskN_edge_ring geo hr hpr (List.mem_cons_of_mem _ ha))
  have h1 := Finset.card_le_card_of_injOn f
    (fun a ha => List.mem_toFinset.2 (hf₁ a (List.mem_toFinset.1 ha))) hinj
  rw [List.toFinset_card_of_nodup (List.nodup_cons.1 hnd).2] at h1
  have h2 := List.toFinset_card_le cc
  simp only [List.length_cons]
  omega

/-- One step of Gonthier's `sparse_contract_ring`: a dart `node u` strictly inside a contract
ring `p` without inner faces, whose face meets `p`, gives a chord of `p` and a smaller contract
ring, whose inner faces would be inner faces of `p`. -/
private lemma contractRing_chord_step (geo : G.PlanarBridgelessPlainConnected)
    {cc p : List G.Dart} {x u w : G.Dart}
    (IH : ∀ q : List G.Dart, q.length < p.length → G.contractRing cc q → ∃ y, G.diskF q y)
    (hr : G.SCycle G.rlink p) (hpr : G.properRing p)
    (hcc : ∀ t ∈ p, t ≠ x → t ∈ G.insertE cc) (dF0 : ∀ y, ¬ G.diskF p y)
    (hu : u ∈ p) (hw : w ∈ p) (huw : G.rlink u w) (hxuw : x = u ∨ x = w)
    (hv : G.diskE p (G.node u)) (hfv : G.fband p (G.node u))
    (hfw : G.fproj p (G.node u) ≠ w) : False := by
  have hpl := geo.plain
  set z := G.edge (G.node u) with hz
  have hez : G.edge z = G.node u := hpl.edge_edge _
  have hzu : G.cface z u := by
    have := G.cface_face z
    rwa [hz, G.face_edge_node] at this
  have rFz : G.fband p z := ⟨u, hu, hzu⟩
  have rFez : G.fband p (G.edge z) := by
    rw [hez]
    exact hfv
  have dEz : G.diskE p z := (diskE_edge geo.planar hr _).2 hv
  obtain ⟨p1, p2, h1, -, hmem, hdisj, i, hrot⟩ := chord_split hpl geo.bridgeless hr rFz rFez
  have hfz : G.fproj p z = u := (fproj_cface p hzu).trans (fproj_of_mem hr.2 hu)
  rw [hfz, hez] at hrot hdisj hmem
  rw [hez] at h1
  have huniq : ∀ t ∈ p, G.rlink u t → t = w := fun t ht hut =>
    hr.2.eq_of_cface ht hw (cface_trans (cface_symm hut) huw)
  have hcyc := (cyclePath_rotate G.rlink p i).2 hr.1
  rw [hrot] at hcyc
  have hfp : G.fproj p (G.node u) ∈ p := (fproj_spec hfv).1
  obtain ⟨p1', rfl⟩ : ∃ p1', p1 = w :: p1' := by
    rcases p1 with _ | ⟨t, p1'⟩
    · exfalso
      apply hfw
      apply huniq _ hfp
      change List.IsChain G.rlink (u :: G.fproj p (G.node u) :: (p2 ++ [u])) at hcyc
      exact (List.isChain_cons_cons.1 hcyc).1
    · refine ⟨p1', ?_⟩
      have ht : t ∈ p := (hmem t).2 (Or.inl (List.mem_cons_of_mem _ List.mem_cons_self))
      change List.IsChain G.rlink (u :: t :: (p1' ++ G.fproj p (G.node u) :: p2 ++ [u])) at hcyc
      rw [huniq t ht (List.isChain_cons_cons.1 hcyc).1]
  have hlen : (G.chordRing p z).length < p.length := by
    have := congrArg List.length hrot
    rw [List.length_rotate] at this
    rw [h1, this]
    simp
  have hcr : G.contractRing cc (G.chordRing p z) := by
    refine ⟨scycle_chordRing geo.bridgeless hr rFz rFez,
      properRing_chordRing geo hr dEz rFz rFez, fun t ht => ?_⟩
    rw [h1] at ht
    have htp : t ∈ p := (hmem t).2 (Or.inr ht)
    refine hcc t htp ?_
    rintro rfl
    refine hdisj t ?_ ht
    rcases hxuw with rfl | rfl
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ List.mem_cons_self
  obtain ⟨y, hy⟩ := IH _ hlen hcr
  exact dF0 y ((diskF_chordRing geo hr hpr dEz rFz rFez y).1 hy).1

/-- The core of Gonthier's `sparse_contract_ring`: a contract ring of a sparse contract in a
minimal counterexample has a face strictly inside. -/
theorem MinimalCounterExample.contractRing_exists_diskF (hG : G.MinimalCounterExample)
    {cc : List G.Dart} (hsp : Sparse (G.insertE cc)) :
    ∀ (n : ℕ) (p : List G.Dart), p.length = n → G.contractRing cc p → ∃ y, G.diskF p y := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro p hn hcr
  by_contra hne
  push Not at hne
  have geo := hG.toPlanarBridgelessPlainConnected
  have hcub := hG.cubic
  have hb := hG.bridgeless
  obtain ⟨hr, hpr, hcon⟩ := hcr
  obtain ⟨x, x1, p0, rfl⟩ : ∃ x x1 p0, p = x :: x1 :: p0 := by
    have := properRing_length hpr
    rcases p with _ | ⟨x, _ | ⟨x1, p0⟩⟩
    · simp at this
    · simp at this
    · exact ⟨x, x1, p0, rfl⟩
  have IH : ∀ q : List G.Dart, q.length < (x :: x1 :: p0).length → G.contractRing cc q →
      ∃ y, G.diskF q y := fun q hq hc => ih _ (hn ▸ hq) q rfl hc
  have hcc : ∀ t ∈ x :: x1 :: p0, t ≠ x → t ∈ G.insertE cc := fun t ht htx =>
    hcon t ((List.mem_cons.1 ht).resolve_left htx)
  have hx : x ∈ x :: x1 :: p0 := List.mem_cons_self
  have dNx := mem_diskN_of_mem hx
  have dNnx := (diskN_node x).2 dNx
  have dNnnx := (diskN_node (G.node x)).2 dNnx
  have hfb : ∀ y, G.diskN (x :: x1 :: p0) y → G.fband (x :: x1 :: p0) y := fun y hy => by
    by_contra h
    exact hne y ⟨hy, h⟩
  have hx1 : G.rlink x x1 := by
    have := hr.1
    change List.IsChain G.rlink (x :: x1 :: (p0 ++ [x])) at this
    exact (List.isChain_cons_cons.1 this).1
  have h4 : G.cface (G.edge x) (G.node (G.node x)) := by
    rw [hcub.node_node]
    exact G.cface_face _
  have hnx : G.node x ∈ x :: x1 :: p0 := by
    by_contra hnx
    refine contractRing_chord_step geo IH hr hpr hcc hne hx
      (List.mem_cons_of_mem _ List.mem_cons_self) hx1 (Or.inl rfl) ⟨dNnx, hnx⟩
      (hfb _ dNnx) fun e => ?_
    have h1 : G.cface (G.node x) x1 := e ▸ (fproj_spec (hfb _ dNnx)).2
    have h3 : G.cface (G.edge (G.node (G.node x))) (G.node x) := by
      have := G.cface_face (G.edge (G.node (G.node x)))
      rwa [G.face_edge_node] at this
    exact hb _ (cface_symm (cface_trans h3 (cface_trans (cface_trans h1 (cface_symm hx1)) h4)))
  have hnnx : G.node (G.node x) ∈ x :: x1 :: p0 := by
    by_contra hnnx
    have hrl : G.rlink (G.node x) x := by
      have := G.cface_face (G.edge (G.node x))
      rwa [G.face_edge_node] at this
    refine contractRing_chord_step geo IH hr hpr hcc hne hnx hx hrl (Or.inr rfl)
      ⟨dNnnx, hnnx⟩ (hfb _ dNnnx) fun e => ?_
    have h1 : G.cface (G.node (G.node x)) x := by
      have := (fproj_spec (hfb _ dNnnx)).2
      rwa [e] at this
    exact hb x (cface_symm (cface_trans h4 h1))
  have hnx_ne : G.node x ≠ x := (hcub x).2
  have hnnx_ne : G.node (G.node x) ≠ x := fun e => hnx_ne (by
    have := hcub.node_node_node x
    rwa [e] at this)
  have hne' : G.node x ≠ G.node (G.node x) := fun e => hnx_ne (G.node_injective e.symm)
  rcases pairwise_rel_or hsp (hcc _ hnx hnx_ne) (hcc _ hnnx hnnx_ne) hne' with h | h
  · exact h (G.cnode_node _)
  · exact h (cnode_symm (G.cnode_node _))

/-- Gonthier's `sparse_contract_ring`: a contract ring of a sparse contract in a minimal
counterexample has faces strictly on both sides. -/
theorem MinimalCounterExample.sparse_contractRing (hG : G.MinimalCounterExample)
    {cc p : List G.Dart} (hsp : Sparse (G.insertE cc)) (h : G.contractRing cc p) :
    G.nontrivialRing 0 p := by
  have geo := hG.toPlanarBridgelessPlainConnected
  have hpl := geo.plain
  rw [nontrivialRing_zero_iff]
  refine ⟨hG.contractRing_exists_diskF hsp _ p rfl h, ?_⟩
  obtain ⟨hr, hpr, hcon⟩ := h
  have hr1 : G.SCycle G.rlink (p.rotate 1) :=
    ⟨(cyclePath_rotate _ _ _).2 hr.1, (simple_rotate p 1).2 hr.2⟩
  have hpr1 : G.properRing (p.rotate 1) := (properRing_rotate hpl 1 p).2 hpr
  have hq : G.contractRing cc (G.revRing (p.rotate 1)) := by
    refine ⟨scycle_revRing hpl hr1, (properRing_revRing hpl _).2 hpr1, fun t ht => ?_⟩
    obtain ⟨x, p', rfl⟩ : ∃ x p', p = x :: p' := by
      rcases p with _ | ⟨x, p'⟩
      · exact hpr.elim
      · exact ⟨x, p', rfl⟩
    rw [List.rotate_cons_succ, List.rotate_zero, revRing, List.map_append, List.reverse_append]
      at ht
    simp only [List.map_cons, List.map_nil, List.reverse_cons, List.reverse_nil, List.nil_append,
      List.singleton_append, List.tail_cons, List.mem_reverse, List.mem_map] at ht
    obtain ⟨y, hy, rfl⟩ := ht
    obtain ⟨z, hz, hyz⟩ := (mem_insertE hpl cc y).1 (hcon y hy)
    exact (mem_insertE hpl cc _).2 ⟨z, hz, cedge_edge_left.2 hyz⟩
  obtain ⟨y, hy⟩ := hG.contractRing_exists_diskF hsp _ _ rfl hq
  rw [diskF_revRing geo hr1 hpr1] at hy
  exact ⟨y, (diskFC_rotate 1 y).1 hy⟩

/-! ### Valid contracts have no contract rings -/

/-- Gonthier's `contract3_valid`: a sparse contract of at most three edges has no contract
ring, by Birkhoff's theorem. -/
theorem MinimalCounterExample.contract3_valid (hG : G.MinimalCounterExample)
    (hB : G.BirkhoffProperty) {cc : List G.Dart} (hsp : Sparse (G.insertE cc))
    (hlen : cc.length ≤ 3) (p : List G.Dart) : ¬ G.contractRing cc p := by
  intro h
  have hl := contractRing_length_le hG.toPlanarBridgelessPlainConnected h
  exact hB.not_nontrivialRing_zero (by omega) h.1 (hG.sparse_contractRing hsp h)

/-! ### Counting faces -/

lemma fcard_mono {A B : G.Dart → Prop} (h : ∀ x, A x → B x) : G.fcard A ≤ G.fcard B := by
  unfold fcard nComp
  exact Nat.card_le_card_of_injective
    (fun q => ⟨q.1, q.2.elim fun x hx => ⟨x, h x hx.1, hx.2⟩⟩)
    (fun a b e => by
      have := congrArg Subtype.val e
      exact Subtype.ext this)

lemma fcard_lt {A B : G.Dart → Prop} (h : ∀ x, A x → B x)
    (hA : ∀ x y, G.cface x y → A x → A y) {x : G.Dart} (hx : B x) (hnx : ¬ A x) :
    G.fcard A < G.fcard B := by
  unfold fcard nComp
  let f : Option {q : Quotient (Relation.EqvGen.setoid fun x y => G.face x = y) //
      ∃ y, A y ∧ Quotient.mk _ y = q} →
      {q : Quotient (Relation.EqvGen.setoid fun x y => G.face x = y) //
        ∃ y, B y ∧ Quotient.mk _ y = q} := fun o =>
    match o with
    | none => ⟨Quotient.mk _ x, x, hx, rfl⟩
    | some q => ⟨q.1, q.2.elim fun y hy => ⟨y, h y hy.1, hy.2⟩⟩
  have hnone : ∀ q : {q : Quotient (Relation.EqvGen.setoid fun x y => G.face x = y) //
      ∃ y, A y ∧ Quotient.mk _ y = q}, Quotient.mk _ x ≠ q.1 := by
    rintro ⟨q, y, hy, rfl⟩ e
    have h' : Relation.EqvGen (fun u v => G.face u = v) x y := Quotient.exact e
    exact hnx (hA y x (cface_symm (cface_iff_eqvGen.mpr h')) hy)
  have hf : Function.Injective f := by
    rintro (_ | a) (_ | b) e
    · rfl
    · exact absurd (congrArg Subtype.val e) (hnone b)
    · exact absurd (congrArg Subtype.val e).symm (hnone a)
    · have := congrArg Subtype.val e
      exact congrArg some (Subtype.ext this)
  have := Nat.card_le_card_of_injective f hf
  rw [Finite.card_option] at this
  omega

lemma card_le_fcard {α : Type*} [Finite α] (g : α → G.Dart) {A : G.Dart → Prop}
    (hA : ∀ a, A (g a)) (hinj : ∀ a b, G.cface (g a) (g b) → a = b) :
    Nat.card α ≤ G.fcard A := by
  unfold fcard nComp
  refine Nat.card_le_card_of_injective (fun a => ⟨Quotient.mk _ (g a), g a, hA a, rfl⟩) ?_
  intro a b e
  have h' : Relation.EqvGen (fun u v => G.face u = v) (g a) (g b) :=
    Quotient.exact (congrArg Subtype.val e)
  exact hinj a b (cface_iff_eqvGen.mpr h')

/-- In a minimal counterexample, a face has at least as many neighbouring faces as darts. -/
lemma MinimalCounterExample.arity_le_fcard_adj (hG : G.MinimalCounterExample)
    (hB : G.BirkhoffProperty) (y : G.Dart) : G.arity y ≤ G.fcard (G.adj y) := by
  have := card_le_fcard (α := Fin (G.arity y)) (fun i => G.edge (G.face^[i] y))
    (A := G.adj y) (fun i => ⟨G.face^[i] y, G.cface_face_iterate y i, G.rlink_edge _⟩)
    (fun i j hij => Fin.ext (Function.iterate_injOn_Iio_minimalPeriod i.2 j.2
      (double_dart hG hB (cface_trans (cface_symm (G.cface_face_iterate y i))
        (G.cface_face_iterate y j)) hij)))
  rwa [Nat.card_eq_fintype_card, Fintype.card_fin] at this

/-- Gonthier's `triad_valid`, with the pentagonality of `G` and Gonthier's `fcard_adj_max`
(two distinct faces have at most two common neighbours) as hypotheses: a sparse contract of
four edges with a triad has no contract ring. -/
theorem MinimalCounterExample.triad_valid_of (hG : G.MinimalCounterExample)
    (hB : G.BirkhoffProperty) (hpenta : G.Pentagonal)
    (hadj : ∀ x y, ¬ G.cface x y → G.fcard (fun z => G.adj y z ∧ G.adj x z) ≤ 2)
    {cc : List G.Dart} {x₀ : G.Dart} (hsp : Sparse (G.insertE cc)) (h4 : cc.length = 4)
    (htr : Triad (G.insertE cc) x₀) (p : List G.Dart) : ¬ G.contractRing cc p := by
  intro hcr
  have geo := hG.toPlanarBridgelessPlainConnected
  have hpl := geo.plain
  have hb := hG.bridgeless
  have hp5 : p.length ≤ 5 := by
    have := contractRing_length_le geo hcr
    omega
  have hnt0 := hG.sparse_contractRing hsp hcr
  obtain ⟨hr, hpr, hcon⟩ := hcr
  have hlen5 : p.length = 5 := by
    by_contra hne
    exact hB.not_nontrivialRing_zero (by omega) hr hnt0
  have triv1 : ¬ G.nontrivialRing 1 p := by
    have := hB p (by omega) hr
    simpa [hlen5] using this
  -- A face all of whose neighbours lie on the ring.
  obtain ⟨y₀, hy₀⟩ : ∃ y₀, ∀ z, G.adj y₀ z → G.fband p z := by
    by_contra hno
    push Not at hno
    apply triv1
    rw [nontrivialRing_one_iff]
    obtain ⟨⟨y₀, dFy₀⟩, ⟨y₁, dFCy₁⟩⟩ := (nontrivialRing_zero_iff p).1 hnt0
    constructor
    · obtain ⟨y, ⟨z, hy₀z, hzy⟩, hpy⟩ := hno y₀
      have dFz : G.diskF p z :=
        mem_of_cface_of_face_closed (A := {x | G.diskF p x}) (fun x => diskF_face x) hy₀z dFy₀
      refine ⟨y₀, dFy₀, G.face (G.edge z), ⟨?_, ?_⟩, ?_⟩
      · rw [← diskN_node, G.node_face_edge]
        exact dFz.1
      · rw [fband_face]
        exact fun h => hpy ((fband_of_cface hzy).1 h)
      · exact fun h => hb z (cface_trans (cface_trans (cface_symm hy₀z) h)
          (cface_symm (G.cface_face _)))
    · obtain ⟨y, ⟨z, hy₁z, hzy⟩, hpy⟩ := hno y₁
      have dFCz : G.diskFC p z :=
        mem_of_cface_of_face_closed (A := {x | G.diskFC p x}) (fun x => diskFC_face x) hy₁z
          dFCy₁
      refine ⟨y₁, dFCy₁, G.face (G.edge z), ⟨?_, ?_⟩, ?_⟩
      · rw [← diskN_node, G.node_face_edge]
        exact dFCz.1
      · rw [fband_face]
        exact fun h => hpy ((fband_of_cface hzy).1 h)
      · exact fun h => hb z (cface_trans (cface_trans (cface_symm hy₁z) h)
          (cface_symm (G.cface_face _)))
  -- Every face of the ring is a neighbour of `y₀`.
  have hsF : ∀ x, G.fband p x → G.adj y₀ x := by
    intro x hx
    by_contra hnx
    have h1 : G.fcard (G.adj y₀) < G.fcard (G.fband p) :=
      fcard_lt hy₀ (fun a b hab ha => (adj_of_cface_right hab y₀).1 ha) hx hnx
    rw [fcard_fband_of_simple hr.2, hlen5] at h1
    have h2 := hG.arity_le_fcard_adj hB y₀
    have := hpenta y₀
    omega
  -- The contract lies in the face band of the ring.
  have hcc : ∀ z ∈ G.insertE cc, G.fband p z := by
    intro z hz
    by_contra hz'
    obtain ⟨z₁, hz₁, hzz₁⟩ := (mem_insertE hpl cc z).1 hz
    obtain ⟨i, cc₁, hrot⟩ := exists_rotate_eq_cons hz₁
    have hlen₁ : cc₁.length = 3 := by
      have := congrArg List.length hrot
      simp only [List.length_rotate, List.length_cons] at this
      omega
    have hnd := hr.2.nodup
    suffices p.length ≤ cc₁.length + 1 by omega
    refine contractRing_length_le geo ⟨hr, hpr, fun t ht => ?_⟩
    obtain ⟨u, hu, htu⟩ := (mem_insertE hpl cc t).1 (hcon t ht)
    rw [← List.mem_rotate (n := i), hrot] at hu
    rcases List.mem_cons.1 hu with rfl | hu
    · exfalso
      have htp : t ∈ p := List.mem_of_mem_tail ht
      rcases (hpl.cedge_iff z t).1 (cedge_trans hzz₁ (cedge_symm htu)) with rfl | rfl
      · exact hz' (fband_of_mem htp)
      · have := cyclePath_rel_next hnd hr.1 _ htp
        unfold rlink at this
        rw [hpl.edge_edge] at this
        exact hz' ⟨_, List.next_mem _ _ _, this⟩
    · exact (mem_insertE hpl cc₁ t).2 ⟨u, hu, htu⟩
  -- The triad contradicts Gonthier's `fcard_adj_max`.
  obtain ⟨htr₁, htr₂⟩ := htr
  by_cases hxy : G.cface x₀ y₀
  · exact htr₂ fun y hy => (adj_of_cface_left hxy y).2 (hsF y (hcc y hy))
  · have hle := hadj x₀ y₀ hxy
    have := card_le_fcard (α := {y // G.cface x₀ y ∧ G.fband (G.insertE cc) (G.edge y)})
      (fun y => G.edge y.1) (A := fun z => G.adj y₀ z ∧ G.adj x₀ z)
      (fun y => ⟨hsF _ (by
          obtain ⟨t, ht, hyt⟩ := y.2.2
          exact (fband_of_cface hyt).2 (hcc t ht)),
        ⟨y.1, y.2.1, G.rlink_edge _⟩⟩)
      (fun a b hab => Subtype.ext (double_dart hG hB
        (cface_trans (cface_symm a.2.1) b.2.1) hab))
    omega

/-! ### Contract colourings by induction on the contract -/

/-- Gonthier's induction for `contract_coloring`: if every planar bridgeless plain precubic map
with fewer than `N` darts is four-colourable, then a planar bridgeless plain precubic map `G`
with at most `N` darts (fewer if `cc = []`) has a contract colouring for every contract `cc`
without contract rings. -/
theorem ccColorable_of_forall_not_contractRing {N : ℕ}
    (hmin : ∀ H : Hypermap, H.PlanarBridgelessPlainPrecubic → Fintype.card H.Dart < N →
      H.FourColorable) :
    ∀ (n : ℕ) (H : Hypermap) (cc : List H.Dart), cc.length ≤ n →
      H.PlanarBridgelessPlainPrecubic → Fintype.card H.Dart ≤ N →
      (cc = [] → Fintype.card H.Dart < N) → (∀ p, ¬ H.contractRing cc p) → H.CcColorable cc := by
  intro n
  induction n with
  | zero =>
    intro H cc hlen hH _ h0 _
    obtain rfl : cc = [] := List.eq_nil_of_length_eq_zero (by omega)
    exact ccColorable_nil (hmin H hH (h0 rfl))
  | succ n ih =>
    intro H cc hlen hH hN h0 hring
    match cc, hlen, h0, hring with
    | [], _, h0, _ => exact ccColorable_nil (hmin H hH (h0 rfl))
    | x :: cc', hlen, _, hring =>
      have hx := (hH.plain x).2
      have hxC : x ∈ H.insertE (x :: cc') := List.mem_cons_self
      have hexC : H.edge x ∈ H.insertE (x :: cc') := List.mem_cons_of_mem _ List.mem_cons_self
      have hC := mem_insertE_contractEdgeList (hx := hx) hH.plain (cc := cc')
      have hcard := card_contractEdgeMap (x := x) (hx := hx)
      have hlen₂ := length_contractEdgeList (x := x) (hx := hx) cc'
      have hH₂ : (contractEdgeMap x hx).PlanarBridgelessPlainPrecubic :=
        ⟨⟨⟨contractEdge_planar hH.planar,
          contractEdge_bridgeless hH.plain hH.bridgeless hxC hexC hring⟩,
          contractEdge_plain hH.plain⟩, contractEdge_precubic hH.precubic⟩
      obtain ⟨k, hk⟩ := ih (contractEdgeMap x hx) (contractEdgeList x hx cc')
        (by simp only [List.length_cons] at hlen; omega) hH₂ (by omega) (fun _ => by omega)
        (contractEdge_not_contractRing hH.plain hH.bridgeless (fun w hw => (hC w).1 hw) hxC hexC
          hring)
      exact contractEdge_ccColorable hH.plain hH.bridgeless hH.precubic hC hxC hexC hk

/-- A nonempty contract without contract rings in a minimal counterexample has a contract
colouring (the induction of Gonthier's `contract_coloring`). -/
theorem MinimalCounterExample.ccColorable_of_forall_not_contractRing
    (hG : G.MinimalCounterExample) {cc : List G.Dart} (hcc : cc ≠ [])
    (hring : ∀ p, ¬ G.contractRing cc p) : G.CcColorable cc :=
  Hypermap.ccColorable_of_forall_not_contractRing hG.minimal cc.length G cc le_rfl
    hG.toPlanarBridgelessPlainPrecubic le_rfl (fun h => absurd h hcc) hring

/-- Gonthier's `contract_coloring`, with Gonthier's `triad_valid` as a hypothesis: a valid
contract of a minimal counterexample has a contract colouring. -/
theorem MinimalCounterExample.contract_coloring_of (hG : G.MinimalCounterExample)
    (hB : G.BirkhoffProperty)
    (htriad : ∀ {cc : List G.Dart} {x₀ : G.Dart}, Sparse (G.insertE cc) → cc.length = 4 →
      Triad (G.insertE cc) x₀ → ∀ p, ¬ G.contractRing cc p)
    {r cc : List G.Dart} (hv : G.ValidContract r cc) : G.CcColorable cc := by
  refine hG.ccColorable_of_forall_not_contractRing (List.ne_nil_of_length_pos hv.size_pos) ?_
  by_cases h4 : cc.length = 4
  · obtain ⟨x, -, hx⟩ := hv.triad h4
    exact htriad hv.sparse h4 hx
  · exact hG.contract3_valid hB hv.sparse (by have := hv.size_le; omega)

/-- Gonthier's `triad_valid`: a sparse contract of four edges with a triad has no contract
ring. -/
theorem MinimalCounterExample.triad_valid (hG : G.MinimalCounterExample)
    (hB : G.BirkhoffProperty) {cc : List G.Dart} {x₀ : G.Dart} (hsp : Sparse (G.insertE cc))
    (h4 : cc.length = 4) (htr : Triad (G.insertE cc) x₀) (p : List G.Dart) :
    ¬ G.contractRing cc p :=
  hG.triad_valid_of hB (min_arity hG hB) (fun x _ hxy => fcard_adj_max hG hB x hxy) hsp h4 htr p

/-- Gonthier's `contract_coloring`: a valid contract of a minimal counterexample has a contract
colouring. -/
theorem MinimalCounterExample.contract_coloring_of_birkhoff (hG : G.MinimalCounterExample)
    (hB : G.BirkhoffProperty) {r cc : List G.Dart} (hv : G.ValidContract r cc) :
    G.CcColorable cc :=
  hG.contract_coloring_of hB (fun hsp h4 htr => hG.triad_valid hB hsp h4 htr) hv

end Hypermap

end MetaMathlibExt.FourColor
