/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
/-
Portions of this file are adapted from:

`theories/proof/birkhoff.v` (math-comp/fourcolor):
Copyright (c) 2006-2015 Microsoft Corporation and Inria.
Distributed under the terms of the CeCILL-B license.
Authors: Georges Gonthier
-/

module

public import MathlibExt.Combinatorics.FourColor.RevSnip
public import MathlibExt.Combinatorics.FourColor.ColoringCubic
import Mathlib.Tactic.IntervalCases

/-!
# Consequences of Birkhoff's theorem

Ported from G. Gonthier's formal proof of the four colour theorem (math-comp/fourcolor, file
`birkhoff.v`).

Birkhoff's theorem says that in a minimal counterexample `G` every face-simple `rlink` cycle of
at most five darts is trivial: for at most four darts, one side of it has no face; for five
darts, one side has at most one face. Its proof is a computation on colour trees, ported in
`BirkhoffValid.lean` (a later file); here it is the hypothesis `G.BirkhoffProperty`. From it
this file derives the geometry of the spoke ring around a face (the ring of the faces adjacent
to it), and that a minimal counterexample satisfying it is pentagonal: every face has at least
five darts.

## Main definitions

* `Hypermap.BirkhoffProperty`: the conclusion of Birkhoff's theorem (Gonthier's `Birkhoff`).
* `Hypermap.spoke`, `Hypermap.spokeRing`: the spoke ring of a face.
* `Hypermap.adj01`: equal or adjacent faces.

## Main statements

All of these assume that `G` is a minimal counterexample satisfying `BirkhoffProperty`.

* `Hypermap.double_dart`: two darts of one face whose edges share a face are equal.
* `Hypermap.scycle_spokeRing`, `Hypermap.diskF_spokeRing`, `Hypermap.chordless_spokeRing`: the
  spoke ring of a face is a chordless ring whose face interior is that face.
* `Hypermap.min_arity`: every face has at least five darts.
* `Hypermap.fcard_adj_adj`, `Hypermap.fcard_adj_max`: two distinct faces have at most two common
  neighbours, exactly two when they are adjacent.
* `Hypermap.MinimalCounterExample.toPlainCubicPentagonal_of_birkhoff`: a minimal
  counterexample is plain, cubic and pentagonal (Gonthier's
  `minimal_counter_example_is_plain_cubic_pentagonal`).
-/

@[expose] public section

namespace MetaMathlibExt.FourColor

namespace Hypermap

variable {G : Hypermap}

/-- The conclusion of Birkhoff's theorem for `G` (Gonthier's `Birkhoff`): for every face-simple
`rlink` cycle `r` of at most five darts, one side of `r` has no face strictly inside it when `r`
has at most four darts, and at most one face when `r` has five darts (`r` is not
`nontrivialRing 0`, resp. `nontrivialRing 1`). -/
def BirkhoffProperty (G : Hypermap) : Prop :=
  ∀ r : List G.Dart, r.length ≤ 5 → G.SCycle G.rlink r →
    ¬ G.nontrivialRing (if r.length = 5 then 1 else 0) r

/-- Birkhoff's theorem for rings of at most four darts: one side of the ring has no face. -/
lemma BirkhoffProperty.not_nontrivialRing_zero (hB : G.BirkhoffProperty) {r : List G.Dart}
    (hl : r.length ≤ 4) (hr : G.SCycle G.rlink r) : ¬ G.nontrivialRing 0 r := by
  have := hB r (by omega) hr
  simpa [show r.length ≠ 5 by omega] using this

/-! ### Small cyclic lists -/

section Lists

variable {α : Type*} [DecidableEq α]

private lemma prev_idx {n i : ℕ} (hi : i < n) :
    (i + (n - 1)) % n = if i = 0 then n - 1 else i - 1 := by
  split_ifs with h
  · subst h; rw [zero_add, Nat.mod_eq_of_lt (by omega)]
  · rw [show i + (n - 1) = n + (i - 1) by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]

private lemma next_idx {n i : ℕ} (hi : i < n) :
    (i + 1) % n = if i + 1 = n then 0 else i + 1 := by
  split_ifs with h
  · rw [h, Nat.mod_self]
  · rw [Nat.mod_eq_of_lt (by omega)]

/-- In a duplicate-free list of at least three entries, the predecessor and the successor of an
entry differ. -/
lemma prev_ne_next {l : List α} (hl : l.Nodup) (h3 : 3 ≤ l.length) {a : α} (ha : a ∈ l) :
    l.prev a ha ≠ l.next a ha := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
  rw [List.prev_getElem _ hl, List.next_getElem _ hl]
  intro h
  have := (hl.getElem_inj_iff).mp h
  rw [prev_idx hi, next_idx hi] at this
  split_ifs at this <;> omega

/-- The successor in `l` of an entry of `l`, extended by the identity outside `l`. -/
private def nextOf (l : List α) (a : α) : α := if h : a ∈ l then l.next a h else a

private lemma nextOf_getElem {l : List α} (hl : l.Nodup) {i : ℕ} (hi : i < l.length) :
    nextOf l l[i] = l[(i + 1) % l.length]'(Nat.mod_lt _ (by omega)) := by
  simp only [nextOf, List.getElem_mem, ↓reduceDIte, List.next_getElem _ hl]

/-- In a duplicate-free list, an entry that comes back after three successor steps lies in a
list of at most three entries. -/
private lemma length_le_three_of_nextOf {l : List α} (hl : l.Nodup) {a : α} (ha : a ∈ l)
    (h : nextOf l (nextOf l (nextOf l a)) = a) : l.length ≤ 3 := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
  have hpos : 0 < l.length := by omega
  rw [nextOf_getElem hl, nextOf_getElem hl, nextOf_getElem hl] at h
  have e := (hl.getElem_inj_iff).mp h
  rw [Nat.mod_add_mod, Nat.add_assoc ((i + 1) % l.length), Nat.mod_add_mod] at e
  by_contra hlt
  rcases Nat.lt_or_ge (i + 1 + (1 + 1)) l.length with h1 | h1
  · rw [Nat.mod_eq_of_lt h1] at e; omega
  · rw [show i + 1 + (1 + 1) = l.length + (i + 3 - l.length) by omega, Nat.add_mod_left,
      Nat.mod_eq_of_lt (by omega)] at e
    omega

end Lists

/-! ### Elementary facts -/

/-- A dart lies in the face of the edge of its node: `cface (edge (node x)) x`. -/
lemma cface_edge_node (x : G.Dart) : G.cface (G.edge (G.node x)) x := by
  have := G.cface_face (G.edge (G.node x))
  rwa [face_edge_node] at this

/-- In a cubic map `face (edge x) = node (node x)`. -/
lemma face_edge_eq_node_node (hc : G.Cubic) (x : G.Dart) :
    G.face (G.edge x) = G.node (G.node x) :=
  (hc.node_node x).symm

/-! ### Birkhoff's theorem and two-dart rings -/

section Birkhoff

variable (hG : G.MinimalCounterExample) (hB : G.BirkhoffProperty)

include hG in
/-- Gonthier's `nontrivial_cycle2`: in a minimal counterexample, a two-dart ring `[x, y]` with
`edge x ≠ y` has faces on both sides. -/
lemma nontrivial_cycle2 {x y : G.Dart} (hr : G.SCycle G.rlink [x, y]) (hxy : G.edge x ≠ y) :
    G.nontrivialRing 0 [x, y] := by
  have hb := hG.bridgeless
  have hc := hG.cubic
  have hp := hG.plain
  have h1 : G.cface (G.edge x) y := by
    have := hr.1
    simp only [CyclePath, List.cons_append, List.nil_append, List.isChain_cons_cons,
      List.isChain_singleton, and_true] at this
    exact this.1
  rw [nontrivialRing_zero_iff]
  refine ⟨⟨G.node x, (diskN_node x).2 (mem_diskN_of_mem (by simp)), ?_⟩,
    ⟨G.node (G.edge x), ?_, ?_⟩⟩
  · rintro ⟨w, hw, hxw⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact hb _ (cface_trans hxw (cface_symm (cface_edge_node w)))
    · have h2 : G.cface (G.node (G.node x)) (G.edge x) := by
        rw [← face_edge_eq_node_node hc]; exact cface_symm (G.cface_face _)
      exact hb _ (cface_trans h2 (cface_trans h1 (cface_trans (cface_symm hxw)
        (cface_symm (cface_edge_node (G.node x))))))
  · rw [diskN_node]
    exact diskN_edge_ring hG.toPlanarBridgelessPlainConnected hr hxy (by simp)
  · rintro ⟨w, hw, hxw⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · have e : G.node (G.node (G.edge w)) = G.face w := by
        rw [hc.node_node, (hp w).1]
      have h3 := cface_edge_node (G.node (G.edge w))
      rw [e] at h3
      exact hb (G.face w) (cface_symm (cface_trans h3
        (cface_trans hxw (G.cface_face w))))
    · have h3 : G.cface (G.edge (G.node (G.edge x))) (G.edge x) := by
        have := G.cface_face (G.edge (G.node (G.edge x)))
        rwa [face_edge_node] at this
      exact hb _ (cface_symm (cface_trans h3 (cface_trans h1 (cface_symm hxw))))

include hG hB in
/-- Gonthier's `double_dart`: in a minimal counterexample satisfying `BirkhoffProperty`, two darts
of one face whose edges lie in one face are equal. -/
lemma double_dart {x y : G.Dart} (hxy : G.cface x y) (hexy : G.cface (G.edge x) (G.edge y)) :
    x = y := by
  by_contra hne
  have hr : G.SCycle G.rlink [x, G.edge y] := by
    rw [srcycle_iff hG.bridgeless]
    refine ⟨hexy, by simp, ?_⟩
    change G.cface (G.edge (G.edge y)) x
    rw [(hG.plain y).1]
    exact cface_symm hxy
  exact hB.not_nontrivialRing_zero (by simp) hr
    (nontrivial_cycle2 hG hr fun h => hne (G.edge_injective h))

/-- Three darts of `A` in three different faces when more than two faces meet `A`. -/
lemma exists_three_of_two_lt_fcard {A : G.Dart → Prop} (h : 2 < G.fcard A) :
    ∃ a b c, A a ∧ A b ∧ A c ∧ ¬ G.cface a b ∧ ¬ G.cface a c ∧ ¬ G.cface b c := by
  unfold fcard nComp at h
  have := Fintype.ofFinite {q : Quotient (Relation.EqvGen.setoid fun x y => G.face x = y) //
    ∃ x, A x ∧ Quotient.mk _ x = q}
  rw [Nat.card_eq_fintype_card, Fintype.two_lt_card_iff] at h
  obtain ⟨⟨_, a, ha, rfl⟩, ⟨_, b, hb, rfl⟩, ⟨_, c, hc, rfl⟩, hab, hac, hbc⟩ := h
  exact ⟨a, b, c, ha, hb, hc,
    fun h' => hab (Subtype.ext (Quotient.sound (cface_iff_eqvGen.1 h'))),
    fun h' => hac (Subtype.ext (Quotient.sound (cface_iff_eqvGen.1 h'))),
    fun h' => hbc (Subtype.ext (Quotient.sound (cface_iff_eqvGen.1 h')))⟩

/-- The colouring used in `min_arity` of the faces around a face of arity `n ≤ 4`, by the
index `i` of a face in the spoke ring. -/
private def ringColor (n i : ℕ) : Color :=
  if i = 2 ∧ n = 3 then .c3 else if i % 2 = 0 then .c1 else .c2

private lemma ringColor_ne_c0 (n i : ℕ) : ringColor n i ≠ .c0 := by
  unfold ringColor; split_ifs <;> decide

private lemma ringColor_adj : ∀ n ≤ 4, ∀ i < n, ∀ j < n,
    (j = (i + (n - 1)) % n ∨ j = (i + 1) % n) → i ≠ j → ringColor n i ≠ ringColor n j := by
  intro n hn i hi j hj
  interval_cases n <;> interval_cases i <;> interval_cases j <;> decide

/-! ### The spoke ring of a face -/

variable (G) in
/-- Gonthier's `orbit face x`: the darts of the face of `x` in face order, starting at `x`;
as a cycle it is `Function.periodicOrbit G.face x`. -/
noncomputable def faceOrbit (x : G.Dart) : List G.Dart :=
  (List.range (G.arity x)).map fun n => G.face^[n] x

variable (G) in
/-- Gonthier's `spoke y`: the dart `face (edge y)` across the edge of `y`. -/
def spoke (y : G.Dart) : G.Dart := G.face (G.edge y)

variable (G) in
/-- Gonthier's `spoke_ring x`: the spokes of the darts of the face of `x`, in reverse face
order; it runs around the faces adjacent to the face of `x`. -/
noncomputable def spokeRing (x : G.Dart) : List G.Dart := ((G.faceOrbit x).reverse).map G.spoke

lemma length_faceOrbit (x : G.Dart) : (G.faceOrbit x).length = G.arity x := by
  simp [faceOrbit]

lemma nodup_faceOrbit (x : G.Dart) : (G.faceOrbit x).Nodup :=
  Cycle.nodup_coe_iff.mp (Function.nodup_periodicOrbit (f := G.face) (x := x))

lemma mem_faceOrbit {x y : G.Dart} : y ∈ G.faceOrbit x ↔ G.cface x y := by
  rw [cface_iff_exists_iterate, ← Function.mem_periodicOrbit_iff (G.mem_periodicPts_face x)]
  exact Cycle.mem_coe_iff.symm

lemma cyclePath_faceOrbit (x : G.Dart) :
    CyclePath (fun a b => G.face a = b) (G.faceOrbit x) := by
  rw [cyclePath_iff_cycle_chain]
  exact (Function.periodicOrbit_chain' _ (G.mem_periodicPts_face x)).2 fun n =>
    (Function.iterate_succ_apply' _ _ _).symm

/-- Gonthier's `inj_spoke`. -/
lemma spoke_injective : Function.Injective G.spoke :=
  Function.LeftInverse.injective (g := G.node) G.node_face_edge

/-- In a cubic map two spokes lead to the node: `spoke (spoke y) = node y`. -/
lemma spoke_spoke (hc : G.Cubic) (y : G.Dart) : G.spoke (G.spoke y) = G.node y := by
  unfold spoke
  rw [face_edge_eq_node_node hc y, face_edge_node]

/-- Gonthier's `mem_spoke_ring`. -/
lemma mem_spokeRing {x y : G.Dart} : y ∈ G.spokeRing x ↔ G.cface x (G.node y) := by
  unfold spokeRing
  rw [List.mem_map]
  constructor
  · rintro ⟨z, hz, rfl⟩
    rw [spoke, node_face_edge]
    exact mem_faceOrbit.1 (List.mem_reverse.1 hz)
  · intro h
    exact ⟨G.node y, List.mem_reverse.2 (mem_faceOrbit.2 h), G.face_edge_node y⟩

lemma nodup_spokeRing (x : G.Dart) : (G.spokeRing x).Nodup :=
  (List.nodup_reverse.2 (nodup_faceOrbit x)).map spoke_injective

/-- Gonthier's `size_spoke_ring`. -/
lemma length_spokeRing (x : G.Dart) : (G.spokeRing x).length = G.arity x := by
  simp [spokeRing, length_faceOrbit]

lemma cyclePath_spokeRing (hG : G.PlainCubic) (x : G.Dart) :
    CyclePath (fun a b => G.face (G.spoke a) = b) (G.spokeRing x) := by
  unfold spokeRing
  rw [cyclePath_map_iff, cyclePath_reverse]
  refine cyclePath_imp ?_ (cyclePath_faceOrbit x)
  rintro a b rfl
  rw [spoke_spoke hG.cubic, hG.plain.node_face]
  rfl

/-- Gonthier's `next_spoke_ring`. -/
lemma next_spokeRing (hG : G.PlainCubic) {x y : G.Dart} (hy : y ∈ G.spokeRing x) :
    (G.spokeRing x).next y hy = G.face (G.spoke y) :=
  (cyclePath_spokeRing hG x).next_eq (nodup_spokeRing x) hy

/-- Gonthier's `fband_spoke_ring`: the faces of the spoke ring of `x` are the faces adjacent to
the face of `x`. -/
lemma fband_spokeRing (x y : G.Dart) : G.fband (G.spokeRing x) y ↔ G.adj x y := by
  constructor
  · rintro ⟨z, hz, hyz⟩
    exact ⟨G.node z, mem_spokeRing.1 hz, cface_trans (cface_edge_node z) (cface_symm hyz)⟩
  · rintro ⟨z, hxz, hzy⟩
    exact ⟨G.spoke z, mem_spokeRing.2 (by rw [spoke, node_face_edge]; exact hxz),
      cface_trans (cface_symm hzy) (G.cface_face _)⟩

variable (G) in
/-- Gonthier's `adj01 y z`: the faces of `y` and `z` are equal or adjacent. -/
def adj01 (y z : G.Dart) : Prop := G.cface y z ∨ G.adj y z

section SpokeRing

variable (hG : G.MinimalCounterExample) (hB : G.BirkhoffProperty) (x : G.Dart)

include hG in
private lemma plainCubic : G.PlainCubic := ⟨hG.plain, hG.cubic⟩

include hG hB in
/-- Gonthier's `scycle_spoke_ring`: in a minimal counterexample satisfying `BirkhoffProperty`, the
spoke ring of `x` is a face-simple `rlink` cycle. -/
lemma scycle_spokeRing : G.SCycle G.rlink (G.spokeRing x) := by
  refine ⟨cyclePath_imp ?_ (cyclePath_spokeRing (plainCubic hG) x), ?_⟩
  · rintro a b rfl
    exact cface_trans (G.cface_face _) (G.cface_face _)
  · unfold Simple spokeRing
    rw [List.pairwise_map, List.pairwise_reverse]
    refine (nodup_faceOrbit x).imp_of_mem fun {a b} ha hb hab hF => hab ?_
    have ha' := mem_faceOrbit.1 ha
    have hb' := mem_faceOrbit.1 hb
    refine (double_dart hG hB (cface_trans (cface_symm hb') ha') ?_).symm
    unfold spoke at hF
    exact cface_face_right.1 (cface_face_left.1 hF)

include hG in
/-- Gonthier's `diskF_spoke_ring`: in a minimal counterexample, the face interior of the spoke
ring of `x` is the face of `x`. -/
lemma diskF_spokeRing (y : G.Dart) : G.diskF (G.spokeRing x) y ↔ G.cface x y := by
  have hb := hG.bridgeless
  have hpc := plainCubic hG
  set r := G.spokeRing x with hr
  constructor
  · rintro ⟨⟨z, hz, hdc⟩, hnf⟩
    have key1 : ∀ c, c ∈ r → Relation.ReflTransGen (G.dlink r) c y → False := by
      intro c hc hcy
      rcases hcy.cases_head with rfl | ⟨d, hd, -⟩
      · exact hnf (fband_of_mem hc)
      · exact hd.1 hc
    have key2 : ∀ a, Relation.ReflTransGen (G.dlink r) a y → G.cface x a → G.cface x y := by
      intro a ha
      induction ha using Relation.ReflTransGen.head_induction_on with
      | refl => exact id
      | head hac hcy ih =>
        intro hxa
        rcases hac.2 with h | h
        · exact (key1 _ (mem_spokeRing.2 (h ▸ hxa)) hcy).elim
        · exact ih (h ▸ cface_face_right.2 hxa)
    unfold dconnect at hdc
    rw [nodePerm_symm_apply] at hdc
    have hnz : G.face (G.face (G.edge z)) ∈ r := by
      have := List.next_mem r z hz
      rwa [next_spokeRing hpc hz] at this
    rcases hdc.cases_head with h | ⟨c, hc, hcy⟩
    · rw [← h] at hnf
      exact (hnf ⟨_, hnz, G.cface_face _⟩).elim
    · rcases hc.2 with h | h
      · have hcz : c = G.node z :=
          G.node_injective (by rw [← h, face_edge_eq_node_node hpc.cubic])
        exact key2 c hcy (hcz ▸ mem_spokeRing.1 hz)
      · exact (key1 c (h ▸ hnz) hcy).elim
  · intro hxy
    refine ⟨?_, ?_⟩
    · have hs : G.spoke y ∈ r := mem_spokeRing.2 (by rw [spoke, node_face_edge]; exact hxy)
      rw [← G.node_face_edge y]
      exact (diskN_node _).2 (mem_diskN_of_mem hs)
    · rintro ⟨z, hz, hyz⟩
      have hxz := mem_spokeRing.1 hz
      exact hb _ (cface_trans (cface_trans (cface_symm hxz) hxy)
        (cface_trans hyz (cface_symm (cface_edge_node z))))

include hG hB in
/-- Gonthier's `chordless_spoke_ring`: in a minimal counterexample satisfying `BirkhoffProperty`,
two faces of the spoke ring of `x` are adjacent only when they are neighbours in the ring. -/
lemma chordless_spokeRing : G.Chordless (G.spokeRing x) := by
  have hb := hG.bridgeless
  have hp := hG.plain
  have hpc := plainCubic hG
  set r := G.spokeRing x with hr
  have hnd := nodup_spokeRing x
  have hsr := scycle_spokeRing hG hB x
  intro y1 hy1 y2 hy2 hadj
  by_contra hne
  push Not at hne
  obtain ⟨z, hy1z, hezy2⟩ := hadj
  have hx1 := mem_spokeRing.1 hy1
  have hx2 := mem_spokeRing.1 hy2
  have hn12 : G.cface (G.node y1) (G.node y2) := cface_trans (cface_symm hx1) hx2
  set q := [G.node y2, G.edge z, G.edge (G.node y1)] with hq
  have hqs : G.SCycle G.rlink q := by
    rw [srcycle_iff hb]
    simp only [q, srcycle, srpath]
    refine ⟨cface_trans (cface_edge_node y2) (cface_symm hezy2), ?_, ?_, by simp, ?_⟩
    · simp only [List.mem_singleton, forall_eq]
      exact fun h => hb (G.node y1) (cface_trans hn12 h)
    · rw [(hp z).1]
      exact cface_trans (cface_symm hy1z) (cface_symm (cface_edge_node y1))
    · rw [(hp _).1]
      exact hn12
  apply hB.not_nontrivialRing_zero (by simp [q]) hqs
  rw [nontrivialRing_zero_iff]
  have hDt : G.node (G.edge (G.node y1)) = r.prev y1 hy1 := by
    have h1 := List.next_prev r hnd y1 hy1
    rw [next_spokeRing hpc] at h1
    calc G.node (G.edge (G.node y1))
        = G.node (G.edge (G.node (G.face (G.spoke (r.prev y1 hy1))))) := by rw [h1]
      _ = r.prev y1 hy1 := by rw [spoke, edge_node_face, node_face_edge]
  have htr : G.node (G.edge (G.node y1)) ∈ r := hDt ▸ List.prev_mem _ _ _
  refine ⟨⟨G.node (G.edge (G.node y1)), ?_, ?_⟩, ⟨G.node (G.node y1), ?_, ?_⟩⟩
  · rw [diskN_node]
    exact mem_diskN_of_mem (by simp [q])
  · rintro ⟨w, hw, htw⟩
    simp only [q, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · set t := G.node (G.edge (G.node y1))
      have htnt : G.cface t (G.node t) :=
        cface_trans htw (cface_trans (cface_symm hx2) (mem_spokeRing.1 htr))
      exact hb (G.node t) (cface_trans (cface_symm htnt) (cface_symm (cface_edge_node t)))
    · exact hne.1 ((hsr.2.eq_of_cface htr hy2 (cface_trans htw hezy2)).symm.trans hDt)
    · exact hb _ (cface_trans htw (cface_symm (cface_edge_node _)))
  · rw [diskN_node]
    have := diskN_edge_ring hG.toPlanarBridgelessPlainConnected hqs
      (properRing_of_three_le (by simp [q])) (x := G.edge (G.node y1)) (by simp [q])
    rwa [(hp _).1] at this
  · rintro ⟨w, hw, htw⟩
    simp only [q, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact hb _ (cface_trans (cface_trans htw (cface_symm hn12))
        (cface_symm (cface_edge_node (G.node y1))))
    · refine hne.2 (hsr.2.eq_of_cface (List.next_mem _ _ _) hy2 ?_).symm
      rw [next_spokeRing hpc, spoke, face_edge_eq_node_node hpc.cubic]
      exact cface_face_left.2 (cface_trans htw hezy2)
    · rw [← face_edge_eq_node_node hpc.cubic] at htw
      exact hb y1 (cface_symm (cface_trans (cface_face_left.1 htw) (cface_edge_node y1)))

include hG hB in
/-- Gonthier's `min_arity`: every face of a minimal counterexample satisfying
`BirkhoffProperty` has at least five darts. The spoke ring of a smaller face would have an empty
exterior by `BirkhoffProperty`, and the map could then be coloured. -/
theorem min_arity : 4 < G.arity x := by
  have hb := hG.bridgeless
  by_contra hle
  push Not at hle
  set r := G.spokeRing x with hr
  have hlen : r.length ≤ 4 := by rw [hr, length_spokeRing]; exact hle
  have hsr := scycle_spokeRing hG hB x
  have hnd := nodup_spokeRing x
  by_cases hFC : ∃ y, G.diskFC r y
  · exact hB.not_nontrivialRing_zero hlen hsr ((nontrivialRing_zero_iff r).2
      ⟨⟨x, (diskF_spokeRing hG x x).2 (G.cface_refl x)⟩, hFC⟩)
  push Not at hFC
  have hband : ∀ y, ¬ G.cface x y → G.fband r y := by
    intro y hxy
    by_contra hf
    exact hxy ((diskF_spokeRing hG x y).1 ⟨by_contra fun hd => hFC y ⟨hd, hf⟩, hf⟩)
  apply hG.noncolorable
  rw [fourColorable_iff_exists_coloring]
  classical
  let idx : G.Dart → ℕ := fun y => r.findIdx fun z => decide (G.cface y z)
  have hidx : ∀ y, G.fband r y → ∃ h : idx y < r.length, G.cface y r[idx y] := by
    rintro y ⟨w, hw, hyw⟩
    have h : idx y < r.length := List.findIdx_lt_length_of_exists ⟨w, hw, by simpa using hyw⟩
    exact ⟨h, by simpa using List.findIdx_getElem (w := h)⟩
  refine ⟨fun y => if G.cface x y then .c0 else ringColor r.length (idx y), ?_, ?_⟩
  · intro y
    by_cases hxy : G.cface x y <;> by_cases hxe : G.cface x (G.edge y)
    · exact (hb y (cface_trans (cface_symm hxy) hxe)).elim
    · simp only [hxy, hxe, ↓reduceIte]
      exact ringColor_ne_c0 _ _
    · simp only [hxy, hxe, ↓reduceIte]
      exact (ringColor_ne_c0 _ _).symm
    · simp only [hxy, hxe, ↓reduceIte]
      obtain ⟨h1, hy1⟩ := hidx y (hband y hxy)
      obtain ⟨h2, hy2⟩ := hidx _ (hband _ hxe)
      have hadj : G.adj r[idx y] r[idx (G.edge y)] := ⟨y, cface_symm hy1, hy2⟩
      have hne : idx y ≠ idx (G.edge y) := by
        intro e
        apply not_cface_of_adj hb hadj
        have : r[idx y] = r[idx (G.edge y)] := by congr 1
        rw [this]
        exact G.cface_refl _
      have hch := chordless_spokeRing hG hB x _ (List.getElem_mem h1) _
        (List.getElem_mem h2) hadj
      rw [List.prev_getElem _ hnd, List.next_getElem _ hnd] at hch
      have hj : idx (G.edge y) = (idx y + (r.length - 1)) % r.length ∨
          idx (G.edge y) = (idx y + 1) % r.length := by
        rcases hch with h | h
        · exact Or.inl ((hnd.getElem_inj_iff).1 h)
        · exact Or.inr ((hnd.getElem_inj_iff).1 h)
      exact (ringColor_adj _ hlen _ h1 _ h2 hj hne).symm
  · intro y
    simp only [cface_face_right, cface_face_left, idx]

include hG hB in
/-- Gonthier's `adj11_edge`: in a minimal counterexample satisfying `BirkhoffProperty`, if the faces
of both ends of an edge are adjacent to the face of `x`, the edge is a spoke of `x`. -/
lemma adj11_edge {y : G.Dart} (h1 : G.adj x y) (h2 : G.adj x (G.edge y)) :
    y ∈ G.spokeRing x ∨ G.edge y ∈ G.spokeRing x := by
  have hp := hG.plain
  have hpc := plainCubic hG
  have hnd := nodup_spokeRing x
  obtain ⟨z, hz, hyz⟩ := (fband_spokeRing x y).2 h1
  obtain ⟨t, ht, hyt⟩ := (fband_spokeRing x _).2 h2
  by_contra hn
  push Not at hn
  have hadj : G.adj z t := ⟨y, cface_symm hyz, hyt⟩
  rcases chordless_spokeRing hG hB x z hz t ht hadj with h | h
  · have h' : (G.spokeRing x).next t ht = z := by
      subst h
      exact List.next_prev _ hnd _ _
    rw [next_spokeRing hpc, spoke] at h'
    rw [← h'] at hyz
    have he : G.cface (G.edge (G.edge y)) (G.edge t) := by
      rw [(hp y).1]
      exact cface_face_right.1 (cface_face_right.1 hyz)
    have e := double_dart hG hB hyt he
    exact hn.2 (by rw [e]; exact ht)
  · rw [next_spokeRing hpc, spoke] at h
    rw [h] at hyt
    have e := double_dart hG hB hyz (cface_face_right.1 (cface_face_right.1 hyt))
    exact hn.1 (by rw [e]; exact hz)

include hG hB in
/-- Gonthier's `fcard_adj_adj`: in a minimal counterexample satisfying `BirkhoffProperty`, two
adjacent faces have exactly two common neighbours. -/
lemma fcard_adj_adj {y : G.Dart} (hxy : G.adj x y) :
    G.fcard (fun z => G.adj y z ∧ G.adj x z) = 2 := by
  have hp := hG.plain
  have hnd := nodup_spokeRing x
  have hsr := scycle_spokeRing hG hB x
  set r := G.spokeRing x with hr
  obtain ⟨y1, hy1, hyy1⟩ := (fband_spokeRing x y).2 hxy
  have hz1 : r.prev y1 hy1 ∈ r := List.prev_mem _ _ _
  have hz2 : r.next y1 hy1 ∈ r := List.next_mem _ _ _
  have hrxA : ∀ z ∈ r, G.adj x z := fun z hz =>
    (adj_of_cface_left (mem_spokeRing.1 hz) z).2 (G.adj_node z)
  have hyA2 : G.adj y (r.next y1 hy1) :=
    (adj_of_cface_left hyy1 _).2 (G.adj_of_rlink (cyclePath_rel_next hnd hsr.1 y1 hy1))
  have hyA1 : G.adj y (r.prev y1 hy1) := by
    have h := cyclePath_rel_next hnd hsr.1 _ hz1
    rw [List.next_prev _ hnd] at h
    exact (adj_of_cface_left hyy1 _).2 (adj_symm hp (G.adj_of_rlink h))
  have hz12 : ¬ G.cface (r.prev y1 hy1) (r.next y1 hy1) := by
    intro h
    refine prev_ne_next hnd ?_ hy1 (hsr.2.eq_of_cface hz1 hz2 h)
    rw [hr, length_spokeRing]
    have := min_arity hG hB x
    omega
  have hiff : ∀ t, (G.adj y t ∧ G.adj x t) ↔ G.fband [r.prev y1 hy1, r.next y1 hy1] t := by
    intro t
    constructor
    · rintro ⟨hyt, hxt⟩
      obtain ⟨t1, ht1, htt1⟩ := (fband_spokeRing x t).2 hxt
      have h : G.adj y1 t1 := (adj_of_cface_right htt1 _).1 ((adj_of_cface_left hyy1 t).1 hyt)
      rcases chordless_spokeRing hG hB x y1 hy1 t1 ht1 h with h | h
      · exact ⟨_, by simp [hr], h ▸ htt1⟩
      · exact ⟨_, by simp [hr], h ▸ htt1⟩
    · rintro ⟨w, hw, htw⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · exact ⟨(adj_of_cface_right htw y).2 hyA1, (adj_of_cface_right htw x).2 (hrxA _ hz1)⟩
      · exact ⟨(adj_of_cface_right htw y).2 hyA2, (adj_of_cface_right htw x).2 (hrxA _ hz2)⟩
  have hs : G.Simple [r.prev y1 hy1, r.next y1 hy1] := by
    simp [Simple, hz12]
  have h := fcard_fband_of_simple hs
  unfold fcard at h ⊢
  rw [nComp_congr hiff]
  simpa using h

include hG hB in
/-- Gonthier's `adj12_edge`: in a minimal counterexample satisfying `BirkhoffProperty`, if the faces
of `y` and `z` are adjacent to the face of `x` and the face of `z` to that of `edge y`, then the
face of `z` is equal or adjacent to that of `y`, or the face of `x` to that of `edge y`. -/
lemma adj12_edge {y z : G.Dart} (hxy : G.adj x y) (hxz : G.adj x z)
    (hzey : G.adj z (G.edge y)) : G.adj01 z y ∨ G.adj01 x (G.edge y) := by
  have hb := hG.bridgeless
  have hp := hG.plain
  have hc := hG.cubic
  obtain ⟨y1, hy1, hyy1⟩ := (fband_spokeRing x y).2 hxy
  obtain ⟨z1, hz1, hzz1⟩ := (fband_spokeRing x z).2 hxz
  obtain ⟨x1, hzx1, hx1ey⟩ := hzey
  by_contra hn
  simp only [adj01, not_or] at hn
  obtain ⟨⟨hzF, hzA⟩, hxF, hxA⟩ := hn
  have hx1 := mem_spokeRing.1 hy1
  have hx2 := mem_spokeRing.1 hz1
  have hz1A : ¬ G.adj z1 y := fun h => hzA ((adj_of_cface_left hzz1 y).2 h)
  set q := [y, G.edge x1, G.edge (G.node z1), G.node y1] with hq
  have hqs : G.SCycle G.rlink q := by
    rw [srcycle_iff hb]
    simp only [q, srcycle, srpath]
    refine ⟨cface_symm hx1ey, ?_, ?_, ?_, ?_, by simp, ?_⟩
    · intro w hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · exact fun h => hzF (cface_trans hzz1 (cface_trans
          (cface_symm (cface_edge_node z1)) (cface_symm h)))
      · exact fun h => not_cface_of_adj hb (G.adj_node y1) (cface_trans (cface_symm h) hyy1)
    · rw [(hp x1).1]
      exact cface_trans (cface_symm hzx1) (cface_trans hzz1 (cface_symm (cface_edge_node z1)))
    · simp only [List.mem_singleton, forall_eq]
      exact fun h => hxF (cface_trans hx1 (cface_trans (cface_symm h) hx1ey))
    · rw [(hp _).1]
      exact cface_trans (cface_symm hx2) hx1
    · exact cface_trans (cface_edge_node y1) (cface_symm hyy1)
  apply hB.not_nontrivialRing_zero (by simp [q]) hqs
  rw [nontrivialRing_zero_iff]
  refine ⟨⟨G.node (G.node y1), ?_, ?_⟩, ⟨G.node (G.node z1), ?_, ?_⟩⟩
  · rw [diskN_node]
    exact mem_diskN_of_mem (by simp [q])
  · rintro ⟨w, hw, h⟩
    simp only [q, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl
    · rw [← face_edge_eq_node_node hc] at h
      exact hb y1 (cface_symm (cface_trans (cface_face_left.1 h) hyy1))
    · have hA : G.adj x (G.node (G.node y1)) :=
        (adj_of_cface_left hx1 _).2 (adj_symm hp (G.adj_node (G.node y1)))
      exact not_cface_of_not_adj_of_adj hxA hA (cface_symm (cface_trans h hx1ey))
    · have hyz1 : ¬ G.adj y z1 := fun h' => hz1A (adj_symm hp h')
      have hA : G.adj y (G.edge y1) := (adj_of_cface_left hyy1 _).2 (G.adj_edge y1)
      rw [← face_edge_eq_node_node hc] at h
      exact not_cface_of_not_adj_of_adj hyz1 hA
        (cface_symm (cface_trans (cface_face_left.1 h) (cface_edge_node z1)))
    · exact not_cface_of_adj hb (G.adj_node (G.node y1)) h
  · rw [diskN_node]
    have := diskN_edge_ring hG.toPlanarBridgelessPlainConnected hqs
      (properRing_of_three_le (by simp [q])) (x := G.edge (G.node z1)) (by simp [q])
    rwa [(hp _).1] at this
  · rintro ⟨w, hw, h⟩
    simp only [q, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl
    · rw [← face_edge_eq_node_node hc] at h
      exact not_cface_of_not_adj_of_adj hz1A (G.adj_edge z1)
        (cface_symm (cface_face_left.1 h))
    · have hA : G.adj x (G.node (G.node z1)) :=
        (adj_of_cface_left hx2 _).2 (adj_symm hp (G.adj_node (G.node z1)))
      exact not_cface_of_not_adj_of_adj hxA hA (cface_symm (cface_trans h hx1ey))
    · rw [← face_edge_eq_node_node hc] at h
      exact hb z1 (cface_symm (cface_trans (cface_face_left.1 h) (cface_edge_node z1)))
    · exact not_cface_of_adj hb (G.adj_node (G.node z1))
        (cface_trans h (cface_trans (cface_symm hx1) hx2))

include hG hB in
/-- Gonthier's `fcard_adj_max`: in a minimal counterexample satisfying `BirkhoffProperty`, two
distinct faces have at most two common neighbours. -/
lemma fcard_adj_max {y : G.Dart} (hxy : ¬ G.cface x y) :
    G.fcard (fun z => G.adj y z ∧ G.adj x z) ≤ 2 := by
  have hp := hG.plain
  by_cases hA : G.adj x y
  · rw [fcard_adj_adj hG hB x hA]
  by_contra hlt
  push Not at hlt
  obtain ⟨a, b, c, ha, hb', hc', hab, hac, hbc⟩ := exists_three_of_two_lt_fcard hlt
  have cross : ∀ z t, ¬ G.cface z t → G.adj x z → G.adj x t → G.adj y z → G.adj y t →
      G.adj z t := by
    intro z t hzt hxz hxt hyz hyt
    obtain ⟨u, hyu, hut⟩ := hyt
    have hxeu : G.adj x (G.edge u) := (adj_of_cface_right hut x).2 hxt
    have hzeeu : G.adj z (G.edge (G.edge u)) := by
      rw [(hp u).1]
      exact (adj_of_cface_right hyu z).1 (adj_symm hp hyz)
    rcases adj12_edge hG hB x hxeu hxz hzeeu with h | h
    · rcases h with h | h
      · exact (hzt (cface_trans h hut)).elim
      · exact (adj_of_cface_right hut z).1 h
    · rw [adj01, (hp u).1] at h
      rcases h with h | h
      · exact (hxy (cface_trans h (cface_symm hyu))).elim
      · exact (hA ((adj_of_cface_right hyu x).2 h)).elim
  have hab' := cross a b hab ha.2 hb'.2 ha.1 hb'.1
  have hac' := cross a c hac ha.2 hc'.2 ha.1 hc'.1
  have hbc' := cross b c hbc hb'.2 hc'.2 hb'.1 hc'.1
  have hnd := nodup_spokeRing x
  obtain ⟨t1, ht1, ha1⟩ := (fband_spokeRing x a).2 ha.2
  obtain ⟨t2, ht2, hb2⟩ := (fband_spokeRing x b).2 hb'.2
  obtain ⟨t3, ht3, hc3⟩ := (fband_spokeRing x c).2 hc'.2
  have tr : ∀ {u v u' v'}, G.cface u u' → G.cface v v' → G.adj u v → G.adj u' v' :=
    fun hu hv h => (adj_of_cface_right hv _).1 ((adj_of_cface_left hu _).1 h)
  have ne : ∀ {u v u' v'}, G.cface u u' → G.cface v v' → ¬ G.cface u v → u' ≠ v' :=
    fun hu hv h e => h (cface_trans hu (cface_trans (e ▸ G.cface_refl _) (cface_symm hv)))
  have h12 := ne ha1 hb2 hab
  have h13 := ne ha1 hc3 hac
  have h23 := ne hb2 hc3 hbc
  have step : ∀ u (hu : u ∈ G.spokeRing x) v (hv : v ∈ G.spokeRing x), G.adj u v →
      nextOf (G.spokeRing x) u = v ∨ nextOf (G.spokeRing x) v = u := by
    intro u hu v hv huv
    rcases chordless_spokeRing hG hB x u hu v hv huv with h | h
    · right
      subst h
      simp only [nextOf, hv, ↓reduceDIte]
      exact List.next_prev _ hnd _ _
    · left
      simp only [nextOf, hu, ↓reduceDIte, h]
  have tri : ∀ t ∈ G.spokeRing x,
      nextOf (G.spokeRing x) (nextOf (G.spokeRing x) (nextOf (G.spokeRing x) t)) = t → False := by
    intro t ht h
    have := length_le_three_of_nextOf hnd ht h
    rw [length_spokeRing] at this
    have := min_arity hG hB x
    omega
  rcases step _ ht1 _ ht2 (tr ha1 hb2 hab') with e12 | e21
  · rcases step _ ht1 _ ht3 (tr ha1 hc3 hac') with e13 | e31
    · exact h23 (e12.symm.trans e13)
    · rcases step _ ht2 _ ht3 (tr hb2 hc3 hbc') with e23 | e32
      · exact tri t1 ht1 (by rw [e12, e23, e31])
      · exact h12 (e31.symm.trans e32)
  · rcases step _ ht1 _ ht3 (tr ha1 hc3 hac') with e13 | e31
    · rcases step _ ht2 _ ht3 (tr hb2 hc3 hbc') with e23 | e32
      · exact h13 (e21.symm.trans e23)
      · exact tri t2 ht2 (by rw [e21, e13, e32])
    · have e : (G.spokeRing x).next t3 ht3 = (G.spokeRing x).next t2 ht2 := by
        have := e31.trans e21.symm
        simpa only [nextOf, ht3, ht2, ↓reduceDIte] using this
      have := congrArg (fun w => if h : w ∈ G.spokeRing x then (G.spokeRing x).prev w h else w) e
      simp only [List.next_mem, ↓reduceDIte, List.prev_next _ hnd] at this
      exact h23 this.symm

end SpokeRing

/-- Gonthier's coercion `minimal_counter_example_is_plain_cubic_pentagonal`: a minimal
counterexample satisfying Birkhoff's theorem is plain, cubic and pentagonal. -/
theorem MinimalCounterExample.toPlainCubicPentagonal_of_birkhoff (hG : G.MinimalCounterExample)
    (hB : G.BirkhoffProperty) : G.PlainCubicPentagonal where
  plain := hG.plain
  cubic := hG.cubic
  pentagonal := min_arity hG hB

end Birkhoff

end Hypermap

end MetaMathlibExt.FourColor
