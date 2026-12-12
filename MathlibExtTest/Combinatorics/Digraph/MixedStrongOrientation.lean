/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.Digraph.MixedStrongOrientation

open SimpleGraph Relation

private instance {V : Type*} [DecidableEq V] (D : Digraph V) [DecidableRel D.Adj] :
    DecidableRel D.toSimpleGraphInclusive.Adj := fun x y =>
  inferInstanceAs (Decidable (x ≠ y ∧ (D.Adj x y ∨ D.Adj y x)))

private lemma via {V : Type*} (D : Digraph V) (a b : V)
    (h : a = b ∨ D.Adj a b ∨ ∃ z, D.Adj a z ∧ D.Adj z b) : ReflTransGen D.Adj a b := by
  obtain rfl | arc | ⟨z, az, zb⟩ := h
  · exact .refl
  · exact .single arc
  · exact (.single az : ReflTransGen D.Adj a z).tail zb

private lemma triangle_not_bridge {V : Type*} {G : SimpleGraph V} {a b c : V}
    (ac : G.Adj a c) (cb : G.Adj c b) : ¬G.IsBridge s(a, b) := by
  have e₁ : (G.deleteEdges {s(a, b)}).Adj a c := deleteEdges_adj.mpr
    ⟨ac, fun eq => by rcases Sym2.eq_iff.mp eq with h | h; exact cb.ne h.2; exact ac.ne h.2.symm⟩
  have e₂ : (G.deleteEdges {s(a, b)}).Adj c b := deleteEdges_adj.mpr
    ⟨cb, fun eq => by rcases Sym2.eq_iff.mp eq with h | h; exact ac.ne h.1.symm; exact cb.ne h.1⟩
  exact fun bridge => bridge (e₁.reachable.trans e₂.reachable)

-- Two triangles share vertex 0. In 012, the directions 0→1→2 are prescribed and
-- 02 is initially two-way. All edges of 034 start two-way. The first triangle
-- forces 2→0, while either direction on the edge 34 extends to a full solution.
private abbrev bow : Digraph (Fin 5) := ⟨fun x y =>
  (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 0) ∨ (x = 0 ∧ y = 2) ∨
  (x ≠ y ∧ (x = 0 ∨ 3 ≤ x) ∧ (y = 0 ∨ 3 ≤ y))⟩

private instance : DecidableRel bow.Adj := fun _ _ => inferInstanceAs (Decidable (_ ∨ _))

private lemma bowStrong : (∀ x y, ReflTransGen bow.Adj x y) := fun x y =>
  (via bow x 0 ((by decide +kernel : ∀ v, v = 0 ∨ bow.Adj v 0 ∨
    ∃ w, bow.Adj v w ∧ bow.Adj w 0) x)).trans
  (via bow 0 y ((by decide +kernel : ∀ v, 0 = v ∨ bow.Adj 0 v ∨
    ∃ w, bow.Adj 0 w ∧ bow.Adj w v) y))

private lemma bowFree : bow.toSimpleGraphInclusive.IsBridgeless := by
  rintro ⟨x, y⟩ h
  let G := bow.toSimpleGraphInclusive
  obtain ⟨c, ac, cb⟩ := (by decide +kernel : ∀ x y, G.Adj x y → ∃ c, G.Adj x c ∧ G.Adj c y) x y h
  exact triangle_not_bridge ac cb

private abbrev accepts (a b : Fin 5) := ∃ O : Digraph (Fin 5), O ≤ bow ∧
  bow.toSimpleGraphInclusive.IsOrientation O.Adj ∧ (∀ x y, ReflTransGen O.Adj x y) ∧ O.Adj a b

example : accepts 2 0 ∧ ¬accepts 0 2 ∧ accepts 3 4 ∧ accepts 4 3 := by
  have criterion {a b} (h : bow.Adj a b) := bow.exists_strong_orientation_with_arc_iff
    (by decide : ∀ v, ¬bow.Adj v v) bowStrong bowFree h
  refine ⟨(criterion (by decide : bow.Adj 2 0)).mpr ?_, ?_,
    (criterion (by decide : bow.Adj 3 4)).mpr ?_, (criterion (by decide : bow.Adj 4 3)).mpr ?_⟩
  · exact (.single (by decide) : ReflTransGen (bow.deleteLink s(2, 0)).Adj 0 1).tail (by decide)
  · apply (bow.no_strong_orientation_with_arc_iff_cut (by decide) bowStrong bowFree
      (by decide : bow.Adj 0 2)).mpr
    exact ⟨{2}, rfl, by decide, by decide +kernel⟩
  · exact (.single (by decide) : ReflTransGen _ (4 : Fin 5) 0).tail (by decide)
  · exact (.single (by decide) : ReflTransGen _ (3 : Fin 5) 0).tail (by decide)

-- Attach a two-way pendant edge to the bow tie. It is the only two-way link that
-- must remain: the theorem orients all six triangle edges together without loss.
private abbrev pendant : Digraph (Fin 6) := ⟨fun x y =>
  x ≠ y ∧ ((x ≤ 2 ∧ y ≤ 2) ∨ ((x = 0 ∨ x = 3 ∨ x = 4) ∧ (y = 0 ∨ y = 3 ∨ y = 4)) ∨
    (x = 5 ∧ y = 0) ∨ (y = 5 ∧ x = 0))⟩

private instance : DecidableRel pendant.Adj := fun _ _ => inferInstanceAs (Decidable (_ ∧ _))

private lemma pendantStrong : (∀ x y, ReflTransGen pendant.Adj x y) := fun x y => via pendant x y
  ((by decide +kernel : ∀ a b, a = b ∨ pendant.Adj a b ∨
    ∃ w, pendant.Adj a w ∧ pendant.Adj w b) x y)

private lemma cut_obstruction {V : Type*} (G : SimpleGraph V) (a b : V) (S : Set V)
    (ha : a ∈ S) (hb : b ∉ S) (onlyLink : ∀ x ∈ S, ∀ y ∉ S, G.Adj x y → s(x, y) = s(a, b)) :
    G.IsBridge s(a, b) := by
  intro p; rw [reachable_iff_reflTransGen] at p
  have stay {z : V} (q : ReflTransGen (G.deleteEdges {s(a, b)}).Adj a z) : z ∈ S := by
    induction q with
    | refl => exact ha
    | @tail x y _ step ih =>
      by_contra out
      obtain ⟨adj, keep⟩ := deleteEdges_adj.mp step
      exact keep (onlyLink x ih y out adj)
  exact hb (stay p)

example : ∃ O : Digraph (Fin 6), O ≤ pendant ∧ (∀ x y, ReflTransGen O.Adj x y) ∧
    O.toSimpleGraphInclusive = pendant.toSimpleGraphInclusive ∧
    O.toSimpleGraphStrict.edgeSet = {s(5, 0)} := by
  obtain ⟨O, sub, same, conn, eq, _⟩ :=
    pendant.exists_strong_refinement_twoWay_eq_bridges pendantStrong
  refine ⟨O, sub, conn, same, eq.trans ?_⟩
  let G := pendant.toSimpleGraphInclusive
  have bridge := cut_obstruction G 5 0 {5} rfl (by decide) (by decide +kernel)
  ext ⟨a, b⟩; constructor
  · rintro ⟨adj, br⟩; by_contra ne
    obtain ⟨c, ac, cb⟩ := (by decide +kernel : ∀ x y, G.Adj x y → s(x, y) ≠ s(5, 0) →
      ∃ c, G.Adj x c ∧ G.Adj c y) a b adj ne
    exact triangle_not_bridge ac cb br
  · intro eq; change s(a, b) = s(5, 0) at eq
    change s(a, b) ∈ {e ∈ G.edgeSet | G.IsBridge e}; rw [eq]
    exact ⟨(by decide : G.Adj 5 0), bridge⟩

-- The underlying triangle is bridgeless, but its directed structure is 0↔1,
-- 0→2, 1→2. The two-way edge is a bridge *inside its strong component*: removing
-- either direction destroys an original reachability pair, even though there is
-- an undirected detour through 2.
private abbrev sink : Digraph (Fin 3) := ⟨fun x y => x ≠ y ∧ x ≠ 2⟩

private instance : DecidableRel sink.Adj := fun _ _ => inferInstanceAs (Decidable (_ ∧ _))

private lemma sinkCore (x y : Fin 3) : sink.strongComponentEdges.Adj x y ↔
    x ≠ y ∧ x ≠ 2 ∧ y ≠ 2 := by
  have stuck {z : Fin 3} (p : ReflTransGen sink.Adj 2 z) : z = 2 := by
    exact (reflTransGen_iff_eq (fun _ (h : sink.Adj 2 _) ↦ h.2 rfl)).mp p
  constructor
  · rintro ⟨under, xy, yx⟩; refine ⟨under.ne, ?_, ?_⟩
    · rintro rfl; exact under.ne (stuck xy).symm
    · rintro rfl; exact under.ne (stuck yx)
  · rintro ⟨ne, nx, ny⟩; exact ⟨⟨ne, Or.inl ⟨ne, nx⟩⟩, .single ⟨ne, nx⟩, .single ⟨ne.symm, ny⟩⟩

example : ¬sink.toSimpleGraphInclusive.IsBridge s(0, 1) ∧
    ∀ P : Digraph (Fin 3), P ≤ sink → P.toSimpleGraphInclusive = sink.toSimpleGraphInclusive →
      (∀ x y, ReflTransGen sink.Adj x y ↔ ReflTransGen P.Adj x y) → P.Adj 0 1 ∧ P.Adj 1 0 := by
  refine ⟨triangle_not_bridge (c := (2 : Fin 3)) (by decide) (by decide), ?_⟩
  have br : sink.strongComponentEdges.IsBridge s(0, 1) := by
    apply cut_obstruction _ _ _ {0} rfl (by decide)
    intro x hx y hy adj; obtain rfl : x = 0 := hx
    have ⟨ne, _, ny⟩ := (sinkCore 0 y).mp adj
    have : y = 1 := by omega
    rw [this]
  obtain ⟨O, _, _, _, eq, least⟩ := sink.exists_refinement_preserving_reachability
  have hit : s(0, 1) ∈ O.toSimpleGraphStrict.edgeSet := by
    rw [eq]; exact ⟨(sinkCore 0 1).mpr (by decide), br⟩
  intro P sub u same; exact (least P sub u same hit).2

-- With both directions initially allowed, the mixed criterion has the ordinary Robbins form.
example {V : Type*} [Finite V] (G : SimpleGraph V) :
    (∃ O : Digraph V, G.IsOrientation O.Adj ∧ (∀ x y, ReflTransGen O.Adj x y)) ↔ G.Preconnected ∧ G.IsBridgeless := by
  let D : Digraph V := ⟨G.Adj⟩
  have under : D.toSimpleGraphInclusive = G := by
    ext x y; change (x ≠ y ∧ (G.Adj x y ∨ G.Adj y x)) ↔ G.Adj x y
    exact ⟨fun h ↦ h.2.elim id SimpleGraph.Adj.symm, fun h ↦ ⟨h.ne, Or.inl h⟩⟩
  have h := Digraph.exists_strong_orientation_iff D (fun _ ↦ G.loopless.irrefl _)
  rw [under] at h
  have strong : (∀ x y, ReflTransGen D.Adj x y) ↔ G.Preconnected := by
    exact forall₂_congr fun x y ↦ (SimpleGraph.reachable_iff_reflTransGen (G := G) x y).symm
  rw [← strong, ← h]; constructor
  · rintro ⟨O, orient, conn⟩; exact ⟨O, fun {_ _} h ↦ orient.1 _ _ h, orient, conn⟩
  · rintro ⟨O, _, orient, conn⟩; exact ⟨O, orient, conn⟩
