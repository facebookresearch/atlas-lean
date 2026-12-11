/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
/-
Portions of this file are adapted from:

`theories/proof/revsnip.v` (math-comp/fourcolor):
Copyright (c) 2006-2018 Microsoft Corporation and Inria.
Distributed under the terms of the CeCILL-B license.
Authors: Georges Gonthier

`boot/path.v` (math-comp/math-comp):
Copyright (c) 2006-2016 Microsoft Corporation and Inria.
Distributed under the terms of the CeCILL-B license.
Authors: Georges Gonthier and the Mathematical Components team
-/

module

public import MathlibExt.Combinatorics.FourColor.Snip
public import MathlibExt.Combinatorics.FourColor.Kempe

/-!
# Snipping along a ring from both sides

Ported from G. Gonthier's formal proof of the four colour theorem (math-comp/fourcolor, file
`revsnip.v`).

In a planar, bridgeless, plain, connected hypermap, the reverse edge-conjugate `revRing r` of a
ring `r` is again a ring; when `r` is a proper ring (`properRing r`), the disk of `revRing r` is
the exact complement of the disk of `r`. Cutting along `revRing r` gives a cover of the map
symmetric to the one of `snip.v`.

## Main definitions

* `Hypermap.properRing`, `Hypermap.nontrivialRing`, `Hypermap.revRing`, `Hypermap.chordRing`,
  `arc`.
* `Hypermap.revSnipDisk`, `Hypermap.revSnipRem` and their rings.

## References

* math-comp/fourcolor, `theories/proof/revsnip.v`.
-/

@[expose] public section

namespace MetaMathlibExt.FourColor

/-- math-comp's `arc s x y` (`path.v`): the part of the cycle `s` from `x` up to, but excluding,
`y`: rotate `s` to start at the first occurrence of `x`, and take the prefix before the first
occurrence of `y`. -/
def arc {α : Type*} [BEq α] (s : List α) (x y : α) : List α :=
  (s.rotate (s.idxOf x)).take ((s.rotate (s.idxOf x)).idxOf y)

section Arc

variable {α : Type*} [DecidableEq α]

/-- math-comp's `left_arc` (`path.v`): the arc of `x :: s1 ++ y :: s2` from `x` to `y` is `x :: s1`.
-/
lemma left_arc {x y : α} {s1 s2 : List α} (h : (x :: s1 ++ y :: s2).Nodup) :
    arc (x :: s1 ++ y :: s2) x y = x :: s1 := by
  have hy : y ∉ x :: s1 := fun hm =>
    (List.nodup_append.mp h).2.2 y hm y List.mem_cons_self rfl
  unfold arc
  rw [show List.idxOf x (x :: s1 ++ y :: s2) = 0 from List.idxOf_cons_self, List.rotate_zero,
    List.idxOf_append_of_notMem hy, List.idxOf_cons_self, Nat.add_zero, List.take_left]

/-- math-comp's `right_arc` (`path.v`): the arc of `x :: s1 ++ y :: s2` from `y` to `x` is `y ::
s2`. -/
lemma right_arc {x y : α} {s1 s2 : List α} (h : (x :: s1 ++ y :: s2).Nodup) :
    arc (x :: s1 ++ y :: s2) y x = y :: s2 := by
  have hy : y ∉ x :: s1 := fun hm =>
    (List.nodup_append.mp h).2.2 y hm y List.mem_cons_self rfl
  have hx : x ∉ y :: s2 := fun hm =>
    (List.nodup_append.mp h).2.2 x List.mem_cons_self x hm rfl
  unfold arc
  rw [List.idxOf_append_of_notMem hy, List.idxOf_cons_self, Nat.add_zero,
    List.rotate_append_length_eq, List.idxOf_append_of_notMem hx, List.idxOf_cons_self,
    Nat.add_zero, List.take_left]

omit [DecidableEq α] in
/-- Two rotations of a duplicate-free list with the same first element are equal. -/
lemma rotate_eq_of_getElem?_zero {s : List α} (hs : s.Nodup) {a b : ℕ}
    (h : (s.rotate a)[0]? = (s.rotate b)[0]?) : s.rotate a = s.rotate b := by
  rcases Nat.eq_zero_or_pos s.length with h0 | hpos
  · rw [List.length_eq_zero_iff.mp h0]; simp
  rw [List.getElem?_rotate hpos, List.getElem?_rotate hpos, Nat.zero_add, Nat.zero_add,
    List.getElem?_eq_getElem (Nat.mod_lt _ hpos), List.getElem?_eq_getElem (Nat.mod_lt _ hpos),
    Option.some_inj, hs.getElem_inj_iff] at h
  rw [← List.rotate_mod s a, ← List.rotate_mod s b, h]

/-- Rotating a list by the index of one of its entries `x` brings `x` to the front. -/
lemma rotate_idxOf_getElem?_zero {s : List α} {x : α} (hx : x ∈ s) :
    (s.rotate (s.idxOf x))[0]? = some x := by
  have hpos : 0 < s.length := List.length_pos_of_mem hx
  have hlt := List.idxOf_lt_length_iff.mpr hx
  rw [List.getElem?_rotate hpos, Nat.zero_add, Nat.mod_eq_of_lt hlt,
    List.getElem?_eq_getElem hlt, List.getElem_idxOf]

/-- `arc_rot` (math-comp): arcs of a duplicate-free list are invariant under rotation. -/
lemma arc_rotate {s : List α} (hs : s.Nodup) {x : α} (hx : x ∈ s) (i : ℕ) (y : α) :
    arc (s.rotate i) x y = arc s x y := by
  have e : (s.rotate i).rotate ((s.rotate i).idxOf x) = s.rotate (s.idxOf x) := by
    rw [List.rotate_rotate]
    apply rotate_eq_of_getElem?_zero hs
    rw [← List.rotate_rotate, rotate_idxOf_getElem?_zero (List.mem_rotate.mpr hx),
      rotate_idxOf_getElem?_zero hx]
  unfold arc
  rw [e]

/-- math-comp's `rot_to_arc` (`path.v`): a rotation of a duplicate-free list splits it into the arcs
between two of its distinct elements. -/
lemma rot_to_arc {s : List α} (hs : s.Nodup) {x y : α} (hx : x ∈ s) (hy : y ∈ s) (hxy : x ≠ y) :
    ∃ i p1 p2, x :: p1 = arc s x y ∧ y :: p2 = arc s y x ∧ s.rotate i = x :: p1 ++ y :: p2 := by
  obtain ⟨t, ht⟩ : ∃ t, s.rotate (s.idxOf x) = x :: t := by
    have h0 := rotate_idxOf_getElem?_zero hx
    match hr : s.rotate (s.idxOf x), h0 with
    | a :: t, h0' =>
      simp only [List.getElem?_cons_zero, Option.some_inj] at h0'
      exact ⟨t, by rw [h0']⟩
  have hyt : y ∈ t := by
    have : y ∈ s.rotate (s.idxOf x) := List.mem_rotate.mpr hy
    rw [ht] at this
    rcases List.mem_cons.mp this with h | h
    · exact absurd h.symm hxy
    · exact h
  obtain ⟨p1, p2, rfl⟩ := List.append_of_mem hyt
  have hnd : (x :: p1 ++ y :: p2).Nodup := by
    rw [List.cons_append, ← ht]; exact List.nodup_rotate.mpr hs
  refine ⟨s.idxOf x, p1, p2, ?_, ?_, by rw [ht]; rfl⟩
  · rw [← arc_rotate hs hx (s.idxOf x), ht, ← List.cons_append, left_arc hnd]
  · rw [← arc_rotate hs hy (s.idxOf x), ht, ← List.cons_append, right_arc hnd]

end Arc

/-- `CyclePath` of a reversed list is `CyclePath` of the flipped relation. -/
lemma cyclePath_reverse {α : Type*} (R : α → α → Prop) (l : List α) :
    CyclePath R l.reverse ↔ CyclePath (fun a b => R b a) l := by
  cases l with
  | nil => exact Iff.rfl
  | cons a m =>
    rw [cyclePath_iff_cycle_chain, cyclePath_iff_cycle_chain, List.reverse_cons,
      Cycle.coe_eq_coe.mpr (List.isRotated_append (l := m.reverse) (l' := [a])),
      List.singleton_append, Cycle.chain_coe_cons, Cycle.chain_coe_cons]
    have : a :: (m.reverse ++ [a]) = (a :: (m ++ [a])).reverse := by simp
    rw [this, List.isChain_reverse]

namespace Hypermap

variable (G : Hypermap)

/-- Gonthier's `proper_ring r`: `r` has at least three darts, or is `[x, y]` with
`edge x ≠ y`. -/
def properRing : List G.Dart → Prop
  | _ :: _ :: _ :: _ => True
  | [x, y] => G.edge x ≠ y
  | _ => False

/-- Gonthier's `nontrivial_ring m r`: more than `m` faces lie strictly inside and more than
`m` strictly outside `r`: `m < fcard (diskF r) ∧ m < fcard (diskFC r)`. -/
def nontrivialRing (m : ℕ) (r : List G.Dart) : Prop :=
  m < G.fcard (G.diskF r) ∧ m < G.fcard (G.diskFC r)

/-- Gonthier's `rev_ring r`: the reverse of the edge image of `r`, `(r.map edge).reverse`. -/
def revRing (r : List G.Dart) : List G.Dart := (r.map G.edge).reverse

/-- Gonthier's `chord_ring r x`: `x` followed by the arc of `r` from the projection of
`edge x` to the projection of `x`. -/
noncomputable def chordRing (r : List G.Dart) (x : G.Dart) : List G.Dart :=
  x :: arc r (G.fproj r (G.edge x)) (G.fproj r x)

variable {G}

/-- In a plain map, `x` lies in `revRing r` exactly when `edge x` lies in `r`. -/
lemma mem_revRing (hpl : G.Plain) (r : List G.Dart) (x : G.Dart) :
    x ∈ G.revRing r ↔ G.edge x ∈ r := by
  unfold revRing
  rw [List.mem_reverse, List.mem_map]
  constructor
  · rintro ⟨y, hy, rfl⟩
    rwa [(hpl y).1]
  · intro h
    exact ⟨G.edge x, h, (hpl x).1⟩

/-- In a plain map, `revRing` is an involution. -/
lemma revRing_revRing (hpl : G.Plain) (r : List G.Dart) : G.revRing (G.revRing r) = r := by
  unfold revRing
  rw [List.map_reverse, List.reverse_reverse, List.map_map]
  conv_rhs => rw [← List.map_id r]
  exact List.map_congr_left fun x _ => (hpl x).1

/-- Gonthier's `cycle_rev_ring`: in a plain map, `revRing r` is an `rlink` cycle when `r` is. -/
lemma cyclePath_revRing (hpl : G.Plain) {r : List G.Dart} (hr : CyclePath G.rlink r) :
    CyclePath G.rlink (G.revRing r) := by
  unfold revRing
  rw [cyclePath_reverse, cyclePath_map_iff]
  refine cyclePath_imp (fun a b hab => ?_) hr
  unfold rlink cface at hab ⊢
  rw [(hpl b).1]
  exact hab.symm

/-- Gonthier's `simple_rev_ring`: if `r` is a face-simple `rlink` cycle, then `revRing r` is
face-simple. -/
lemma simple_revRing {r : List G.Dart} (hr : G.SCycle G.rlink r) :
    G.Simple (G.revRing r) := by
  have hnd := hr.2.nodup
  unfold revRing Simple
  rw [List.pairwise_reverse, List.pairwise_map]
  have hnext : ∀ x (hx : x ∈ r), G.cface (G.edge x) (r.next x hx) := fun x hx =>
    cyclePath_rel_next hnd hr.1 x hx
  rw [List.pairwise_iff_forall_sublist]
  intro a b hab hface
  have ha : a ∈ r := hab.subset (by simp)
  have hb : b ∈ r := hab.subset (by simp)
  have hne : a ≠ b := by
    intro e
    subst e
    exact List.nodup_iff_sublist.mp hnd a hab
  have h1 : G.cface (r.next b hb) (r.next a ha) :=
    (hnext b hb).symm.trans (hface.trans (hnext a ha))
  have := hr.2.eq_of_cface (List.next_mem _ _ _) (List.next_mem _ _ _) h1
  have h2 := congrArg (fun y => if h : y ∈ r then r.prev y h else y) this
  simp only [List.next_mem, ↓reduceDIte, List.prev_next _ hnd] at h2
  exact hne h2.symm

/-- Gonthier's `scycle_rev_ring`: in a plain map, `revRing r` is a face-simple `rlink` cycle when
`r` is. -/
lemma scycle_revRing (hpl : G.Plain) {r : List G.Dart} (hr : G.SCycle G.rlink r) :
    G.SCycle G.rlink (G.revRing r) :=
  ⟨cyclePath_revRing hpl hr.1, simple_revRing hr⟩

/-- Gonthier's `connected_clink`: in a connected hypermap any dart reaches any other along
`clink`. -/
lemma connected_clink (hc : G.Connected) (x y : G.Dart) : Relation.ReflTransGen G.clink x y := by
  have : Subsingleton (Quotient (Relation.EqvGen.setoid G.glink)) :=
    (Nat.card_eq_one_iff_unique.mp hc).1
  have h : Relation.EqvGen G.glink x y := Quotient.exact
    (Subsingleton.elim (Quotient.mk (Relation.EqvGen.setoid G.glink) x) (Quotient.mk _ y))
  exact eqvGen_glink_iff_clink.mp h

/-- Gonthier's `fband_rev_ring`: in a plain map, a face-simple `rlink` cycle `r` and `revRing r`
have the same face band. -/
lemma fband_revRing (hpl : G.Plain) {r : List G.Dart} (hr : G.SCycle G.rlink r) (x : G.Dart) :
    G.fband (G.revRing r) x ↔ G.fband r x := by
  have hnd := hr.2.nodup
  constructor
  · rintro ⟨y, hy, hxy⟩
    rw [mem_revRing hpl] at hy
    refine ⟨r.next _ hy, List.next_mem _ _ _, hxy.trans ?_⟩
    have := cyclePath_rel_next hnd hr.1 _ hy
    unfold rlink at this
    rwa [(hpl y).1] at this
  · rintro ⟨y, hy, hxy⟩
    refine ⟨G.edge (r.prev y hy), ?_, hxy.trans ?_⟩
    · rw [mem_revRing hpl, (hpl _).1]
      exact List.prev_mem _ _ _
    · have := cyclePath_rel_next hnd hr.1 _ (List.prev_mem _ _ hy)
      rw [List.next_prev _ hnd] at this
      exact this.symm

/-- In a ring without repetitions, the successor of the successor of a dart is the dart only
for rings of at most two darts. -/
lemma length_le_two_of_next_next {α : Type*} [DecidableEq α] {l : List α} (hl : l.Nodup)
    {x : α} (hx : x ∈ l) (h : l.next (l.next x hx) (List.next_mem _ _ _) = x) : l.length ≤ 2 := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  have hpos : 0 < l.length := by omega
  simp only [List.next_getElem _ hl] at h
  have := (hl.getElem_inj_iff).mp h
  by_contra hlt
  push Not at hlt
  have h1 : (i + 1) % l.length < l.length := Nat.mod_lt _ hpos
  rcases Nat.lt_or_ge (i + 1) l.length with h2 | h2
  · rw [Nat.mod_eq_of_lt h2] at this
    rcases Nat.lt_or_ge (i + 2) l.length with h3 | h3
    · rw [Nat.mod_eq_of_lt h3] at this; omega
    · rw [show i + 1 + 1 = l.length + (i + 2 - l.length) by omega, Nat.add_mod_left,
        Nat.mod_eq_of_lt (by omega)] at this
      omega
  · have he : i + 1 = l.length := by omega
    rw [he, Nat.mod_self] at this
    rw [Nat.mod_eq_of_lt (by omega)] at this
    omega

section RingDisks

variable (geo : G.PlanarBridgelessPlainConnected) {r : List G.Dart}
  (hr : G.SCycle G.rlink r)

include geo hr in
/-- Gonthier's `diskN_edge_ring`: the edge of a dart of a proper ring lies outside its disk. -/
lemma diskN_edge_ring (hp : G.properRing r) {x : G.Dart} (hx : x ∈ r) :
    ¬ G.diskN r (G.edge x) := by
  have hnd := hr.2.nodup
  have hpl := geo.plain
  rw [diskN_iff, diskE_edge geo.planar hr]
  rintro (hex | hdx)
  · have hlen : r.length ≤ 2 := by
      have h1 : G.edge x = r.next x hx := hr.2.eq_of_cface hex (List.next_mem _ _ _)
        (cyclePath_rel_next hnd hr.1 x hx)
      have h2 : x = r.next (G.edge x) hex := hr.2.eq_of_cface hx (List.next_mem _ _ _) (by
        have := cyclePath_rel_next hnd hr.1 _ hex
        unfold rlink at this
        rwa [(hpl x).1] at this)
      refine length_le_two_of_next_next hnd hx ?_
      conv_rhs => rw [h2]
      congr 1
      exact h1.symm
    match r, hp, hx, hex, hlen with
    | [a, b], hp', hx', hex', _ =>
      unfold properRing at hp'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx' hex'
      rcases hx' with h | h <;> rcases hex' with h' | h'
      · exact (hpl x).2 (h'.trans h.symm)
      · exact hp' (by rw [← h, h'])
      · exact hp' (by rw [← h', (hpl x).1, h])
      · exact (hpl x).2 (h'.trans h.symm)
    | [_], hp', _, _, _ => exact hp'
    | _ :: _ :: _ :: _, _, _, _, hlen' => simp at hlen'
  · exact hdx.2 hx

include geo hr in
/-- Gonthier's `diskN_rev_ring`: the disk of the reversed ring is the complement of the disk. -/
theorem diskN_revRing (hp : G.properRing r) (x : G.Dart) :
    G.diskN (G.revRing r) x ↔ ¬ G.diskN r x := by
  have hpl := geo.plain
  have hrr := scycle_revRing hpl hr
  obtain ⟨y0, hy0⟩ : ∃ y, y ∈ r := by
    match r, hp with
    | a :: _, _ => exact ⟨a, List.mem_cons_self⟩
  have hpath := connected_clink geo.connected x (G.edge y0)
  induction hpath using Relation.ReflTransGen.head_induction_on with
  | refl =>
    refine ⟨fun _ => diskN_edge_ring geo hr hp hy0, fun _ => mem_diskN_of_mem ?_⟩
    rw [mem_revRing hpl, (hpl y0).1]
    exact hy0
  | @head a c hac _ ih =>
    rcases hac with rfl | hfa
    · rw [diskN_node, diskN_node (r := r)]
      exact ih
    · rw [diskN_iff, mem_revRing hpl]
      by_cases hex : G.edge a ∈ r
      · simp only [hex, true_or, true_iff]
        have := diskN_edge_ring geo hr hp hex
        rwa [(hpl a).1] at this
      · have hnfe : G.node c = G.edge a := by
          rw [← hfa]
          have := G.node_face_edge (G.edge a)
          rwa [(hpl a).1] at this
        have ihe : G.diskN (G.revRing r) (G.edge a) ↔ ¬ G.diskN r (G.edge a) := by
          rw [← hnfe, diskN_node, diskN_node (r := r)]
          exact ih
        simp only [hex, false_or]
        rw [← diskE_edge geo.planar hrr]
        unfold diskE
        rw [ihe, mem_revRing hpl, (hpl a).1, diskN_iff (r := r) a, ← diskE_edge geo.planar hr]
        unfold diskE
        tauto

include geo hr in
/-- Gonthier's `diskF_rev_ring`: in a planar, bridgeless, plain, connected map, the face interior of
the disk of `revRing r` for a proper face-simple `rlink` cycle `r` is the set of darts strictly
outside the face closure of the disk of `r`. -/
lemma diskF_revRing (hp : G.properRing r) (x : G.Dart) :
    G.diskF (G.revRing r) x ↔ ¬ G.diskN r x ∧ ¬ G.fband r x := by
  unfold diskF
  rw [diskN_revRing geo hr hp, fband_revRing geo.plain hr]

include geo hr in
/-- Gonthier's `nontrivial_ring_proper`: in a planar, bridgeless, plain, connected map, a
face-simple `rlink` cycle with more than `m` faces strictly on each side is a proper ring. -/
lemma nontrivialRing_proper {m : ℕ} (hnt : G.nontrivialRing m r) : G.properRing r := by
  have hpl := geo.plain
  match r, hr, hnt with
  | [], _, hnt' =>
    have : G.fcard (G.diskF []) = 0 := nComp_eq_zero fun x hx => by
      obtain ⟨y, hy, -⟩ := hx.1
      simp at hy
    rw [nontrivialRing, this] at hnt'
    omega
  | [x], hr', _ =>
    have h := hr'.1
    change List.IsChain G.rlink [x, x] at h
    rw [List.isChain_pair] at h
    exact geo.bridgeless x h.symm
  | [x, y], hr', hnt' =>
    intro hxy
    have hall : ∀ z, G.diskN [x, y] z := by
      intro z
      have hpath := connected_clink geo.connected x z
      induction hpath with
      | refl => exact mem_diskN_of_mem (by simp)
      | @tail b c _ hbc ih =>
        rcases hbc with rfl | hfb
        · exact (diskN_node c).mp ih
        · rw [← diskN_node, diskN_iff]
          have hen : G.edge (G.node c) = b := by rw [← hfb, G.edge_node_face]
          by_cases hb : b ∈ [x, y]
          · left
            rw [← (hpl (G.node c)).1, hen]
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hb ⊢
            rcases hb with rfl | rfl
            · exact Or.inr hxy
            · left
              rw [← hxy, (hpl _).1]
          · right
            rw [← diskE_edge geo.planar hr', hen]
            exact ⟨ih, hb⟩
    have : G.fcard (G.diskFC [x, y]) = 0 := nComp_eq_zero fun z hz => hz.1 (hall z)
    rw [nontrivialRing, this] at hnt'
    omega
  | _ :: _ :: _ :: _, _, _ => trivial

include geo hr in
/-- Gonthier's `nontrivial_rev_ring`: in a planar, bridgeless, plain, connected map, if a
face-simple `rlink` cycle `r` has more than `m` faces strictly on each side, so does `revRing r`. -/
lemma nontrivial_revRing {m : ℕ} (hnt : G.nontrivialRing m r) :
    G.nontrivialRing m (G.revRing r) := by
  have hp := nontrivialRing_proper geo hr hnt
  refine ⟨?_, ?_⟩
  · have : G.fcard (G.diskF (G.revRing r)) = G.fcard (G.diskFC r) := by
      refine nComp_congr fun x => ?_
      rw [diskF_revRing geo hr hp]
      rfl
    rw [this]; exact hnt.2
  · have : G.fcard (G.diskFC (G.revRing r)) = G.fcard (G.diskF r) := by
      refine nComp_congr fun x => ?_
      unfold diskFC diskF
      rw [diskN_revRing geo hr hp, fband_revRing geo.plain hr, not_not]
    rw [this]; exact hnt.1

end RingDisks

/-- Gonthier's `fcard0P`: some face meets `A` exactly when `A` is inhabited. -/
lemma fcard_pos_iff (A : G.Dart → Prop) : 0 < G.fcard A ↔ ∃ x, A x := by
  unfold fcard nComp
  rw [Nat.card_pos_iff]
  constructor
  · rintro ⟨⟨⟨_, x, hx, -⟩⟩, -⟩
    exact ⟨x, hx⟩
  · rintro ⟨x, hx⟩
    exact ⟨⟨⟨_, x, hx, rfl⟩⟩, inferInstance⟩

/-- Gonthier's `fcard1P`: two faces meet `A` exactly when `A` has two darts in different
faces. -/
lemma one_lt_fcard_iff (A : G.Dart → Prop) :
    1 < G.fcard A ↔ ∃ x, A x ∧ ∃ y, A y ∧ ¬ G.cface x y := by
  unfold fcard nComp
  rw [Finite.one_lt_card_iff_nontrivial]
  constructor
  · rintro ⟨⟨⟨_, x, hx, rfl⟩, ⟨_, y, hy, rfl⟩, hne⟩⟩
    refine ⟨x, hx, y, hy, fun h => hne (Subtype.ext (Quotient.sound ?_))⟩
    exact cface_iff_eqvGen.mp h
  · rintro ⟨x, hx, y, hy, hxy⟩
    refine ⟨⟨⟨_, x, hx, rfl⟩, ⟨_, y, hy, rfl⟩, fun h => hxy ?_⟩⟩
    have h' : Relation.EqvGen (fun u v => G.face u = v) x y :=
      Quotient.exact (congrArg Subtype.val h)
    exact cface_iff_eqvGen.mpr h'

/-- Gonthier's `nontrivial0P`: `r` has a face strictly on each side exactly when some dart lies in
the face interior of its disk and some dart lies strictly outside the face closure of its disk. -/
lemma nontrivialRing_zero_iff (r : List G.Dart) :
    G.nontrivialRing 0 r ↔ (∃ x, G.diskF r x) ∧ ∃ x, G.diskFC r x := by
  unfold nontrivialRing
  rw [fcard_pos_iff, fcard_pos_iff]

/-- Gonthier's `nontrivial1P`: `r` has more than one face strictly on each side exactly when the
face interior of its disk, and the set of darts strictly outside its face closure, each contain two
darts of different faces. -/
lemma nontrivialRing_one_iff (r : List G.Dart) :
    G.nontrivialRing 1 r ↔ (∃ x, G.diskF r x ∧ ∃ y, G.diskF r y ∧ ¬ G.cface x y) ∧
      ∃ x, G.diskFC r x ∧ ∃ y, G.diskFC r y ∧ ¬ G.cface x y := by
  unfold nontrivialRing
  rw [one_lt_fcard_iff, one_lt_fcard_iff]

/-- A list of at least three darts is a proper ring. -/
lemma properRing_of_three_le {r : List G.Dart} (h : 3 ≤ r.length) : G.properRing r := by
  match r, h with
  | _ :: _ :: _ :: _, _ => trivial

/-- Gonthier's `proper_ring_rot`: in a plain map, rotating `r` does not change whether it is a
proper ring. -/
lemma properRing_rotate (hpl : G.Plain) (n : ℕ) (r : List G.Dart) :
    G.properRing (r.rotate n) ↔ G.properRing r := by
  match r with
  | [] => simp
  | [x] => simp
  | [x, y] =>
    rw [← List.rotate_mod, show [x, y].length = 2 from rfl]
    rcases Nat.mod_two_eq_zero_or_one n with h | h <;> rw [h]
    · simp
    · change G.edge y ≠ x ↔ G.edge x ≠ y
      constructor
      · intro h1 h2; apply h1; rw [← h2, (hpl x).1]
      · intro h1 h2; apply h1; rw [← h2, (hpl y).1]
  | a :: b :: c :: l =>
    exact iff_of_true (properRing_of_three_le (by simp)) trivial

/-- Gonthier's `fprojP`: a dart in the face band of `p` projects into `p`, within its face. -/
lemma fproj_spec {p : List G.Dart} {x : G.Dart} (hx : G.fband p x) :
    G.fproj p x ∈ p ∧ G.cface x (G.fproj p x) := by
  unfold fproj
  match h : p.find? (fun y => @decide (G.cface x y) (Classical.propDecidable _)) with
  | none =>
    obtain ⟨y, hy, hxy⟩ := hx
    have := List.find?_eq_none.mp h y hy
    simp only [decide_eq_true_eq] at this
    exact absurd hxy this
  | some y =>
    refine ⟨List.mem_of_find?_eq_some h, ?_⟩
    have := List.find?_some h
    simpa using this

/-- Gonthier's `fproj_cface`: darts of one face have the same projection. -/
lemma fproj_cface (p : List G.Dart) {x y : G.Dart} (hxy : G.cface x y) :
    G.fproj p x = G.fproj p y := by
  unfold fproj faceRoot
  have e : (fun z => @decide (G.cface x z) (Classical.propDecidable _)) =
      (fun z => @decide (G.cface y z) (Classical.propDecidable _)) := by
    funext z
    exact decide_eq_decide.mpr ⟨fun h => hxy.symm.trans h, fun h => hxy.trans h⟩
  have e' : (⟦x⟧ : Quotient (Equiv.Perm.SameCycle.setoid G.facePerm)) = ⟦y⟧ :=
    Quotient.sound hxy
  rw [e, e']

/-- Gonthier's `proper_rev_ring`: in a plain map, `revRing r` is a proper ring exactly when `r` is.
-/
lemma properRing_revRing (hpl : G.Plain) (r : List G.Dart) :
    G.properRing (G.revRing r) ↔ G.properRing r := by
  unfold revRing
  match r with
  | [] => simp
  | [x] => exact Iff.rfl
  | [x, y] =>
    change G.edge (G.edge y) ≠ G.edge x ↔ G.edge x ≠ y
    rw [(hpl y).1]
    exact ⟨fun h e => h e.symm, fun h e => h e.symm⟩
  | a :: b :: c :: l =>
    exact iff_of_true (properRing_of_three_le (by simp)) trivial

/-- Gonthier's `scycle_chord_ring`: a chord with both ends in the face band of a ring closes a
ring with one of its arcs. -/
lemma scycle_chordRing (hbr : G.Bridgeless) {r : List G.Dart} (hr : G.SCycle G.rlink r)
    {x : G.Dart} (hx : G.fband r x) (hex : G.fband r (G.edge x)) :
    G.SCycle G.rlink (G.chordRing r x) := by
  obtain ⟨hy1, hxy1⟩ := fproj_spec hx
  obtain ⟨hy2, hexy2⟩ := fproj_spec hex
  set y1 := G.fproj r x
  set y2 := G.fproj r (G.edge x)
  have hne : y2 ≠ y1 := fun e => hbr x (by rw [← e] at hxy1; exact hxy1.trans hexy2.symm)
  have hnd := hr.2.nodup
  obtain ⟨i, p1, p2, hp1, -, hrot⟩ := rot_to_arc hnd hy2 hy1 hne
  have hcr : G.chordRing r x = x :: y2 :: p1 := by
    unfold chordRing
    rw [← hp1]
  rw [hcr]
  have hcyc : CyclePath G.rlink (y2 :: p1 ++ y1 :: p2) := by
    rw [← hrot, cyclePath_rotate_iff]; exact hr.1
  have hsimp : G.Simple (y2 :: p1 ++ y1 :: p2) := by
    rw [← hrot]; exact hr.2.perm (List.rotate_perm r i).symm fun {a b} h h' => h h'.symm
  change List.IsChain G.rlink ((y2 :: p1 ++ y1 :: p2) ++ [y2]) at hcyc
  have hch1 : List.IsChain G.rlink (y2 :: p1) := by
    rw [List.append_assoc] at hcyc
    exact (List.isChain_append.mp hcyc).1
  have hlast : G.rlink ((y2 :: p1).getLast (List.cons_ne_nil _ _)) y1 := by
    rw [List.append_assoc] at hcyc
    exact (List.isChain_append.mp hcyc).2.2 _ (List.getLast?_eq_some_getLast _) _ (by simp)
  refine ⟨?_, ?_⟩
  · change List.IsChain G.rlink (x :: y2 :: (p1 ++ [x]))
    rw [List.isChain_cons_cons]
    refine ⟨hexy2, ?_⟩
    change List.IsChain G.rlink ((y2 :: p1) ++ [x])
    refine List.IsChain.append hch1 (List.IsChain.singleton x) ?_
    intro u hu v hv
    rw [List.getLast?_eq_some_getLast (List.cons_ne_nil _ _), Option.mem_def,
      Option.some_inj] at hu
    simp only [List.head?_cons, Option.mem_def, Option.some_inj] at hv
    rw [← hu, ← hv]
    exact hlast.trans hxy1.symm
  · have hsub : G.Simple (y2 :: p1) := hsimp.sublist (List.sublist_append_left _ _)
    refine List.pairwise_cons.mpr ⟨fun z hz hxz => ?_, hsub⟩
    have hy1z : G.cface y1 z := hxy1.symm.trans hxz
    have hzr : z ∈ r := by
      rw [← List.mem_rotate (n := i), hrot]; exact List.mem_append_left _ hz
    have := hr.2.eq_of_cface hy1 hzr hy1z
    subst this
    have hnd' : (y2 :: p1 ++ y1 :: p2).Nodup := by rw [← hrot]; exact List.nodup_rotate.mpr hnd
    exact (List.nodup_append.mp hnd').2.2 _ hz _ List.mem_cons_self rfl

/-! ### Chords of a ring -/

section Chords

variable {r : List G.Dart} {x : G.Dart}

/-- The two arcs of a ring cut by a chord `x` with both ends in its face band. -/
lemma chord_split (hpl : G.Plain) (hbr : G.Bridgeless) (hr : G.SCycle G.rlink r)
    (rFx : G.fband r x) (rFex : G.fband r (G.edge x)) :
    ∃ p1 p2 : List G.Dart,
      G.chordRing r x = x :: G.fproj r (G.edge x) :: p2 ∧
      G.chordRing r (G.edge x) = G.edge x :: G.fproj r x :: p1 ∧
      (∀ t, t ∈ r ↔ t ∈ G.fproj r x :: p1 ∨ t ∈ G.fproj r (G.edge x) :: p2) ∧
      (∀ t, t ∈ G.fproj r x :: p1 → t ∉ G.fproj r (G.edge x) :: p2) ∧
      ∃ i, r.rotate i = G.fproj r x :: p1 ++ G.fproj r (G.edge x) :: p2 := by
  obtain ⟨hy1, hxy1⟩ := fproj_spec rFx
  obtain ⟨hy2, hexy2⟩ := fproj_spec rFex
  have hne : G.fproj r x ≠ G.fproj r (G.edge x) := fun e =>
    hbr x (hxy1.trans (e ▸ hexy2.symm))
  have hnd := hr.2.nodup
  obtain ⟨i, p1, p2, h1, h2, hrot⟩ := rot_to_arc hnd hy1 hy2 hne
  refine ⟨p1, p2, ?_, ?_, ?_, ?_, i, hrot⟩
  · unfold chordRing; rw [h2]
  · unfold chordRing; rw [(hpl x).1, h1]
  · intro t
    rw [← List.mem_rotate (n := i), hrot, List.mem_append]
  · intro t ht1 ht2
    have hnd' : (G.fproj r x :: p1 ++ G.fproj r (G.edge x) :: p2).Nodup := by
      rw [← hrot]; exact List.nodup_rotate.mpr hnd
    exact (List.nodup_append.mp hnd').2.2 t ht1 t ht2 rfl

variable (geo : G.PlanarBridgelessPlainConnected) (hr : G.SCycle G.rlink r)

include geo hr in
/-- Gonthier's `proper_chord_ring`: in a planar, bridgeless, plain, connected map, if `x` lies in
the edge interior of the disk of a face-simple `rlink` cycle `r` and the faces of `x` and of `edge
x` meet `r`, then `chordRing r x` is a proper ring. -/
lemma properRing_chordRing (dEx : G.diskE r x) (rFx : G.fband r x)
    (rFex : G.fband r (G.edge x)) : G.properRing (G.chordRing r x) := by
  obtain ⟨p1, p2, h1, -, hmem, -, -⟩ := chord_split geo.plain geo.bridgeless hr rFx rFex
  rw [h1]
  match p2 with
  | [] =>
    intro he
    have hdEex : G.diskE r (G.edge x) := (diskE_edge geo.planar hr x).mpr dEx
    apply hdEex.2
    rw [he]
    exact (hmem _).mpr (Or.inr List.mem_cons_self)
  | _ :: _ => trivial

include geo hr in
/-- Gonthier's `diskN_chord_ring`, in the form "the disks of the two chord rings partition the
disk of `r`". -/
theorem diskN_chordRing_partition (hp : G.properRing r) (dEx : G.diskE r x)
    (rFx : G.fband r x) (rFex : G.fband r (G.edge x)) (y : G.Dart) :
    (G.diskN r y ↔ G.diskN (G.chordRing r x) y ∨ G.diskN (G.chordRing r (G.edge x)) y) ∧
      ¬ (G.diskN (G.chordRing r x) y ∧ G.diskN (G.chordRing r (G.edge x)) y) := by
  have hpl := geo.plain
  obtain ⟨p1, p2, h1, h2, hmem, hdisj, -⟩ := chord_split hpl geo.bridgeless hr rFx rFex
  have hs1 := scycle_chordRing geo.bridgeless hr rFx rFex
  have hs2 := scycle_chordRing geo.bridgeless hr rFex (by rw [(hpl x).1]; exact rFx)
  set c1 := G.chordRing r x with hc1
  set c2 := G.chordRing r (G.edge x) with hc2
  set r1 := G.fproj r x :: p1
  set r2 := G.fproj r (G.edge x) :: p2
  have hxr : x ∉ r := dEx.2
  have hdEex : G.diskE r (G.edge x) := (diskE_edge geo.planar hr x).mpr dEx
  have hexr : G.edge x ∉ r := hdEex.2
  have hxex : G.edge x ≠ x := (hpl x).2
  have m1 : ∀ t, t ∈ c1 ↔ t = x ∨ t ∈ r2 := fun t => by rw [h1, List.mem_cons]
  have m2 : ∀ t, t ∈ c2 ↔ t = G.edge x ∨ t ∈ r1 := fun t => by rw [h2, List.mem_cons]
  have hr1 : ∀ t, t ∈ r1 → t ∈ r := fun t ht => (hmem t).mpr (Or.inl ht)
  have hr2 : ∀ t, t ∈ r2 → t ∈ r := fun t ht => (hmem t).mpr (Or.inr ht)
  -- off a ring, its disk is read through `edge`
  have off : ∀ {c : List G.Dart}, G.SCycle G.rlink c → ∀ w, w ∉ c →
      (G.diskN c w ↔ G.diskN c (G.edge w) ∧ G.edge w ∉ c) := by
    intro c hc w hw
    rw [diskN_iff, ← diskE_edge geo.planar hc]
    unfold diskE
    simp [hw]
  let Q : G.Dart → Prop := fun y =>
    (G.diskN r y ↔ G.diskN c1 y ∨ G.diskN c2 y) ∧ ¬ (G.diskN c1 y ∧ G.diskN c2 y)
  -- the base case: the chord itself
  have hQx : Q x := by
    have hx1 : G.diskN c1 x := mem_diskN_of_mem ((m1 x).mpr (Or.inl rfl))
    have hx2 : ¬ G.diskN c2 x := by
      have hxc2 : x ∉ c2 := by
        rw [m2]; rintro (h | h)
        · exact hxex h.symm
        · exact hxr (hr1 x h)
      rw [off hs2 x hxc2]
      rintro ⟨-, h⟩
      exact h ((m2 _).mpr (Or.inl rfl))
    exact ⟨iff_of_true dEx.1 (Or.inl hx1), fun h => hx2 h.2⟩
  -- `Q (edge w)` implies `Q w`
  have step : ∀ w, Q (G.edge w) → Q w := by
    intro w hQ
    by_cases hwx : w = x
    · rw [hwx]; exact hQx
    by_cases hwex : w = G.edge x
    · rw [hwex]
      have hc1e : G.edge x ∉ c1 := by
        rw [m1]; rintro (h | h)
        · exact hxex h
        · exact hexr (hr2 _ h)
      have ha : ¬ G.diskN c1 (G.edge x) := by
        rw [off hs1 _ hc1e, (hpl x).1]
        rintro ⟨-, h⟩
        exact h ((m1 x).mpr (Or.inl rfl))
      have hb : G.diskN c2 (G.edge x) := mem_diskN_of_mem ((m2 _).mpr (Or.inl rfl))
      exact ⟨iff_of_true hdEex.1 (Or.inr hb), fun h => ha h.1⟩
    by_cases hwr : w ∈ r
    · have hcr : ¬ G.diskN r (G.edge w) := diskN_edge_ring geo hr hp hwr
      have ha' : ¬ G.diskN c1 (G.edge w) := fun h => hcr (hQ.1.mpr (Or.inl h))
      have hb' : ¬ G.diskN c2 (G.edge w) := fun h => hcr (hQ.1.mpr (Or.inr h))
      rcases (hmem w).mp hwr with hw1 | hw2
      · have hwc1 : w ∉ c1 := by
          rw [m1]; rintro (h | h)
          · exact hwx h
          · exact hdisj w hw1 h
        have ha : ¬ G.diskN c1 w := by rw [off hs1 w hwc1]; exact fun h => ha' h.1
        have hb : G.diskN c2 w := mem_diskN_of_mem ((m2 w).mpr (Or.inr hw1))
        exact ⟨iff_of_true (mem_diskN_of_mem hwr) (Or.inr hb), fun h => ha h.1⟩
      · have hwc2 : w ∉ c2 := by
          rw [m2]; rintro (h | h)
          · exact hwex h
          · exact hdisj w h hw2
        have hb : ¬ G.diskN c2 w := by rw [off hs2 w hwc2]; exact fun h => hb' h.1
        have ha : G.diskN c1 w := mem_diskN_of_mem ((m1 w).mpr (Or.inr hw2))
        exact ⟨iff_of_true (mem_diskN_of_mem hwr) (Or.inl ha), fun h => hb h.2⟩
    -- `w` is on none of the three rings
    have hwc1 : w ∉ c1 := by
      rw [m1]; rintro (h | h)
      · exact hwx h
      · exact hwr (hr2 w h)
    have hwc2 : w ∉ c2 := by
      rw [m2]; rintro (h | h)
      · exact hwex h
      · exact hwr (hr1 w h)
    have hex' : G.edge w ≠ x := fun h => hwex (by rw [← h, (hpl w).1])
    have hexx : G.edge w ≠ G.edge x := fun h => hwx (G.edge_injective h)
    rw [show Q w = ((G.diskN r w ↔ G.diskN c1 w ∨ G.diskN c2 w) ∧
      ¬ (G.diskN c1 w ∧ G.diskN c2 w)) from rfl, off hr w hwr, off hs1 w hwc1, off hs2 w hwc2]
    by_cases her : G.edge w ∈ r
    · rcases (hmem _).mp her with he1 | he2
      · -- `edge w` lies on `c2` only
        have he1c : G.edge w ∈ c2 := (m2 _).mpr (Or.inr he1)
        have hb := mem_diskN_of_mem (r := c2) he1c
        have ha : ¬ G.diskN c1 (G.edge w) := fun h => hQ.2 ⟨h, hb⟩
        refine ⟨⟨fun h => (h.2 her).elim, ?_⟩, fun h => ha h.1.1⟩
        rintro (h | h)
        · exact (ha h.1).elim
        · exact (h.2 he1c).elim
      · have he2c : G.edge w ∈ c1 := (m1 _).mpr (Or.inr he2)
        have ha := mem_diskN_of_mem (r := c1) he2c
        have hb : ¬ G.diskN c2 (G.edge w) := fun h => hQ.2 ⟨ha, h⟩
        refine ⟨⟨fun h => (h.2 her).elim, ?_⟩, fun h => hb h.2.1⟩
        rintro (h | h)
        · exact (h.2 he2c).elim
        · exact (hb h.1).elim
    · have he1 : G.edge w ∉ c1 := by
        rw [m1]; rintro (h | h)
        · exact hex' h
        · exact her (hr2 _ h)
      have he2 : G.edge w ∉ c2 := by
        rw [m2]; rintro (h | h)
        · exact hexx h
        · exact her (hr1 _ h)
      simp only [her, he1, he2, not_false_eq_true, and_true]
      exact hQ
  -- propagate along a contour from `x`
  have hpath := connected_clink geo.connected x y
  induction hpath with
  | refl => exact hQx
  | @tail b c _ hbc ih =>
    rcases hbc with rfl | hfb
    · have e : ∀ cc : List G.Dart, G.diskN cc (G.node c) ↔ G.diskN cc c := fun cc =>
        diskN_node c
      simp only [e] at ih ⊢
      exact ih
    · have hw : G.edge (G.node c) = b := by rw [← hfb, G.edge_node_face]
      have hQn := step (G.node c) (hw ▸ ih)
      have e : ∀ cc : List G.Dart, G.diskN cc (G.node c) ↔ G.diskN cc c := fun cc =>
        diskN_node c
      simp only [Q, e] at hQn ⊢
      exact hQn

include geo hr in
/-- Gonthier's `diskN_chord_ring`: the disk of `chordRing r x` is the disk of `r` minus the
disk of `chordRing r (edge x)`. -/
theorem diskN_chordRing (hp : G.properRing r) (dEx : G.diskE r x) (rFx : G.fband r x)
    (rFex : G.fband r (G.edge x)) (y : G.Dart) :
    G.diskN (G.chordRing r x) y ↔ G.diskN r y ∧ ¬ G.diskN (G.chordRing r (G.edge x)) y := by
  obtain ⟨h1, h2⟩ := diskN_chordRing_partition geo hr hp dEx rFx rFex y
  constructor
  · intro h
    exact ⟨h1.mpr (Or.inl h), fun h' => h2 ⟨h, h'⟩⟩
  · rintro ⟨h, h'⟩
    exact (h1.mp h).resolve_right h'

include geo hr in
/-- Gonthier's `fband_chord_ring`: in a planar, bridgeless, plain, connected map, if the faces of
`x` and of `edge x` meet the face-simple `rlink` cycle `r`, the face bands of the two chord rings
`chordRing r x` and `chordRing r (edge x)` together make up the face band of `r`. -/
lemma fband_chordRing (rFx : G.fband r x) (rFex : G.fband r (G.edge x)) (y : G.Dart) :
    G.fband (G.chordRing r x) y ∨ G.fband (G.chordRing r (G.edge x)) y ↔ G.fband r y := by
  obtain ⟨p1, p2, h1, h2, hmem, -, -⟩ := chord_split geo.plain geo.bridgeless hr rFx rFex
  obtain ⟨hy1, hxy1⟩ := fproj_spec rFx
  obtain ⟨hy2, hexy2⟩ := fproj_spec rFex
  rw [h1, h2]
  constructor
  · rintro (⟨z, hz, hyz⟩ | ⟨z, hz, hyz⟩)
    · rcases List.mem_cons.mp hz with rfl | hz'
      · exact ⟨_, hy1, hyz.trans hxy1⟩
      · exact ⟨z, (hmem z).mpr (Or.inr hz'), hyz⟩
    · rcases List.mem_cons.mp hz with rfl | hz'
      · exact ⟨_, hy2, hyz.trans hexy2⟩
      · exact ⟨z, (hmem z).mpr (Or.inl hz'), hyz⟩
  · rintro ⟨z, hz, hyz⟩
    rcases (hmem z).mp hz with hz1 | hz2
    · exact Or.inr ⟨z, List.mem_cons_of_mem _ hz1, hyz⟩
    · exact Or.inl ⟨z, List.mem_cons_of_mem _ hz2, hyz⟩

include geo hr in
/-- Gonthier's `diskF_chord_ring`: in a planar, bridgeless, plain, connected map, let `x` lie in the
edge interior of the disk of a proper face-simple `rlink` cycle `r`, with the faces of `x` and of
`edge x` meeting `r`. Then the face interior of the disk of `chordRing r x` is the part of the face
interior of the disk of `r` outside the face interior of the disk of `chordRing r (edge x)`. -/
theorem diskF_chordRing (hp : G.properRing r) (dEx : G.diskE r x) (rFx : G.fband r x)
    (rFex : G.fband r (G.edge x)) (y : G.Dart) :
    G.diskF (G.chordRing r x) y ↔ G.diskF r y ∧ ¬ G.diskF (G.chordRing r (G.edge x)) y := by
  have hfb := fband_chordRing geo hr rFx rFex y
  by_cases hy2 : G.fband (G.chordRing r (G.edge x)) y
  · have hrF : G.fband r y := hfb.mp (Or.inr hy2)
    refine iff_of_false ?_ (fun h => h.1.2 hrF)
    obtain ⟨z, hz, hyz⟩ := hy2
    intro h
    have hFz : G.diskF (G.chordRing r x) z := by
      have hcl := diskF_face (G := G) (r := G.chordRing r x)
      exact (Equiv.Perm.SameCycle.exists_nat_pow_eq hyz).elim fun n hn => by
        rw [← hn]
        clear hn
        induction n with
        | zero => exact h
        | succ n ih =>
          rw [pow_succ', Equiv.Perm.mul_apply]
          exact (hcl _).mpr ih
    have := (diskN_chordRing geo hr hp dEx rFx rFex z).mp hFz.1
    exact this.2 (mem_diskN_of_mem hz)
  · unfold diskF
    rw [diskN_chordRing geo hr hp dEx rFx rFex]
    constructor
    · rintro ⟨⟨hN, hN2⟩, hF1⟩
      exact ⟨⟨hN, fun h => (hfb.mpr h).elim hF1 hy2⟩, fun h => hN2 h.1⟩
    · rintro ⟨⟨hN, hF⟩, hn⟩
      exact ⟨⟨hN, fun h => hn ⟨h, hy2⟩⟩, fun h => hF (hfb.mp (Or.inl h))⟩

/-- Gonthier's `simple_fproj`: the darts of a simple ring are their own projections. -/
lemma fproj_of_mem (hs : G.Simple r) {y : G.Dart} (hy : y ∈ r) : G.fproj r y = y := by
  obtain ⟨h1, h2⟩ := fproj_spec (⟨y, hy, Equiv.Perm.SameCycle.refl _ _⟩ : G.fband r y)
  exact (hs.eq_of_cface hy h1 h2).symm

include geo hr in
/-- Gonthier's `nontrivial_chord_ring`: in a planar, bridgeless, plain, connected map, let `r`
be a proper face-simple `rlink` cycle and `x` a dart of its disk off `r` (`diskE r x`) such that
the faces of `x` and of `edge x` meet `r`, and the projection of `edge x` on `r` is not the
successor in `r` of the projection of `x`. If the chord ring `chordRing r x` has a face strictly
inside it, it has a face strictly on each side (`nontrivialRing 0`) and fewer darts than `r`. -/
theorem nontrivial_chordRing (hp : G.properRing r) (dEx : G.diskE r x) (rFx : G.fband r x)
    (rFex : G.fband r (G.edge x))
    (hnext : G.fproj r (G.edge x) ≠ r.next (G.fproj r x) (fproj_spec rFx).1)
    (hF : ∃ y, G.diskF (G.chordRing r x) y) :
    G.nontrivialRing 0 (G.chordRing r x) ∧ (G.chordRing r x).length < r.length := by
  obtain ⟨p1, p2, h1, h2, hmem, hdisj, i, hrot⟩ :=
    chord_split geo.plain geo.bridgeless hr rFx rFex
  have hnd := hr.2.nodup
  obtain ⟨hy1, hxy1⟩ := fproj_spec rFx
  match p1, h2, hmem, hdisj, hrot with
  | [], _, _, _, hrot' =>
    exfalso
    apply hnext
    rw [List.isRotated_next_eq (List.IsRotated.forall r i).symm hnd]
    have key : ∀ (l : List G.Dart), l = G.fproj r x :: G.fproj r (G.edge x) :: p2 →
        ∀ h : G.fproj r x ∈ l, G.fproj r (G.edge x) = l.next (G.fproj r x) h := by
      intro l hl h
      subst hl
      exact (List.next_cons_cons_eq _ _ _ _).symm
    exact key _ (by rw [hrot']; rfl) _
  | x3 :: p1', h2', hmem', hdisj', hrot' =>
    have hlen : r.length = p1'.length + p2.length + 3 := by
      rw [← List.length_rotate r i, hrot']; simp; omega
    refine ⟨(nontrivialRing_zero_iff _).mpr ⟨hF, x3, ?_, ?_⟩, by rw [h1, hlen]; simp⟩
    · intro hN
      have := (diskN_chordRing geo hr hp dEx rFx rFex x3).mp hN
      exact this.2 (mem_diskN_of_mem (by rw [h2']; simp))
    · rintro ⟨z, hz, hxz⟩
      have hx3r : x3 ∈ r := (hmem' x3).mpr (Or.inl (by simp))
      rw [h1] at hz
      rcases List.mem_cons.mp hz with rfl | hz'
      · have := hr.2.eq_of_cface hx3r hy1 (hxz.trans hxy1)
        have hnd' : (G.fproj r z :: x3 :: p1' ++ G.fproj r (G.edge z) :: p2).Nodup := by
          rw [← hrot']; exact List.nodup_rotate.mpr hnd
        rw [List.cons_append, List.nodup_cons] at hnd'
        exact hnd'.1 (by rw [← this]; simp)
      · have hzr : z ∈ r := (hmem' z).mpr (Or.inr hz')
        have := hr.2.eq_of_cface hx3r hzr hxz
        subst this
        exact hdisj' x3 (by simp) hz'

end Chords

/-- An injective map sends the successor of `x` in a duplicate-free list `l` to the successor of its
image in `l.map f`. -/
lemma next_map_of_injective {α β : Type*} [DecidableEq α] [DecidableEq β] {f : α → β}
    (hf : Function.Injective f) {l : List α} (hl : l.Nodup) {x : α} (hx : x ∈ l) :
    (l.map f).next (f x) (List.mem_map_of_mem hx) = f (l.next x hx) := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  have hnd : (l.map f).Nodup := hl.map hf
  have hi' : i < (l.map f).length := by simpa using hi
  have e : f l[i] = (l.map f)[i] := by simp
  simp only [e, List.next_getElem _ hnd, List.next_getElem _ hl]
  simp

section ChordOfDisk

variable (geo : G.PlanarBridgelessPlainConnected) (hpl : G.Planar) {r : List G.Dart}
  (hr : G.SCycle G.rlink r)

include geo in
/-- Gonthier's `ring_disk_chord`: in a planar, bridgeless, plain, connected map, if `r` is a
face-simple `rlink` cycle with more than `m` faces strictly on each side and the border of its
disk map `snipDisk` has a chord, then some face-simple `rlink` cycle with fewer darts than `r` has
a face strictly on each side (`nontrivialRing 0`). -/
theorem ring_disk_chord {m : ℕ} (hnt : G.nontrivialRing m r)
    (hc : ¬ (G.snipDisk hpl hr).Chordless (G.snipdRing hpl hr)) :
    ∃ r', G.SCycle G.rlink r' ∧ G.nontrivialRing 0 r' ∧ r'.length < r.length := by
  have hplain := geo.plain
  have hp := nontrivialRing_proper geo hr hnt
  have hnd := hr.2.nodup
  have hndd : (G.snipdRing hpl hr).Nodup :=
    List.Nodup.of_map _ (by rw [map_snipdRing]; exact hnd)
  unfold Chordless at hc
  push Not at hc
  obtain ⟨xd, hxd, yd, hyd, ⟨zd, hxz, hzy⟩, hyp, hyn⟩ := hc
  set x := G.snipd hpl hr xd
  set y := G.snipd hpl hr yd
  set z := G.snipd hpl hr zd
  have hxr : x ∈ r := (mem_snipdRing_iff G hpl hr xd).mp hxd
  have hyr : y ∈ r := (mem_snipdRing_iff G hpl hr yd).mp hyd
  have hxzG : G.cface x z := (cface_snipd G hpl hr _ _).mp hxz
  have hzyG : G.rlink z y := by
    set w := (G.snipDisk hpl hr).face ((G.snipDisk hpl hr).edge zd)
    have hw : G.snipd hpl hr w = G.face (G.edge z) := by
      apply G.node_injective
      rw [G.node_face_edge]
      exact congrArg Subtype.val ((G.snipDisk hpl hr).node_face_edge zd)
    have h1 : (G.snipDisk hpl hr).cface w yd := by
      unfold rlink at hzy
      unfold cface at hzy ⊢
      exact Equiv.Perm.sameCycle_apply_left.mpr hzy
    have h2 := (cface_snipd G hpl hr _ _).mp h1
    change G.cface (G.snipd hpl hr w) (G.snipd hpl hr yd) at h2
    rw [hw] at h2
    unfold rlink
    unfold cface at h2 ⊢
    exact Equiv.Perm.sameCycle_apply_left.mp h2
  -- translate the two non-adjacency conditions
  have hmapnext : ∀ ud (hu : ud ∈ G.snipdRing hpl hr),
      G.snipd hpl hr ((G.snipdRing hpl hr).next ud hu) =
        r.next (G.snipd hpl hr ud) ((mem_snipdRing_iff G hpl hr ud).mp hu) := by
    intro ud hu
    have := next_map_of_injective (snipd_injective G hpl hr) hndd hu
    rw [← this]
    congr 1
    exact map_snipdRing G hpl hr
  have hyx : y ≠ r.next x hxr := by
    intro h
    apply hyn
    apply snipd_injective G hpl hr
    rw [hmapnext]
    exact h
  have hxy : x ≠ r.next y hyr := by
    intro h
    apply hyp
    have : (G.snipdRing hpl hr).next yd hyd = xd := snipd_injective G hpl hr (by
      rw [hmapnext]; exact h.symm)
    subst this
    exact (List.prev_next _ hndd yd hyd).symm
  have rFz : G.fband r z := ⟨x, hxr, hxzG.symm⟩
  have rFez : G.fband r (G.edge z) := ⟨y, hyr, hzyG⟩
  have hring : ∀ t (ht : t ∈ r), G.cface (G.edge t) (r.next t ht) := fun t ht =>
    cyclePath_rel_next hnd hr.1 t ht
  have dEz : G.diskE r z := by
    refine ⟨zd.2, fun hzr => ?_⟩
    have hzx : x = z := hr.2.eq_of_cface hxr hzr hxzG
    rw [← hzx] at hzyG
    exact hyx (hr.2.eq_of_cface hyr (List.next_mem _ _ _) (hzyG.symm.trans (hring x hxr)))
  have dEez : G.diskE r (G.edge z) := (diskE_edge geo.planar hr z).mpr dEz
  have hfz : G.fproj r z = x := by rw [← fproj_cface r hxzG, fproj_of_mem hr.2 hxr]
  have hfez : G.fproj r (G.edge z) = y := by rw [fproj_cface r hzyG, fproj_of_mem hr.2 hyr]
  obtain ⟨t, hdFt⟩ := (fcard_pos_iff _).mp (Nat.lt_of_le_of_lt (Nat.zero_le m) hnt.1)
  by_cases hzt : G.diskF (G.chordRing r z) t
  · refine ⟨G.chordRing r z, scycle_chordRing geo.bridgeless hr rFz rFez, ?_⟩
    refine nontrivial_chordRing geo hr hp dEz rFz rFez ?_ ⟨t, hzt⟩
    simp only [hfz, hfez]
    exact hyx
  · have hezt : G.diskF (G.chordRing r (G.edge z)) t := by
      by_contra h
      exact hzt ((diskF_chordRing geo hr hp dEz rFz rFez t).mpr ⟨hdFt, h⟩)
    have rFeez : G.fband r (G.edge (G.edge z)) := by rw [(hplain z).1]; exact rFz
    refine ⟨G.chordRing r (G.edge z), scycle_chordRing geo.bridgeless hr rFez rFeez, ?_⟩
    refine nontrivial_chordRing geo hr hp dEez rFez rFeez ?_ ⟨t, hezt⟩
    simp only [(hplain z).1, hfz, hfez]
    exact hxy

end ChordOfDisk

/-! ### The reversed snip maps -/

section RevSnipMaps

variable (G)
variable (geo : G.PlanarBridgelessPlainConnected) (hpl : G.Planar) {r : List G.Dart}
  (hr : G.SCycle G.rlink r)

/-- Gonthier's `rev_snipd_disk`: the disk map cut along `revRing r`. When `r` is a proper ring,
its darts are those outside the disk of `r` (`diskN_revRing`). -/
noncomputable abbrev revSnipDisk : Hypermap :=
  G.snipDisk hpl (scycle_revRing geo.plain hr)

/-- Gonthier's `rev_snipr_disk`: the remainder map cut along `revRing r`. -/
noncomputable abbrev revSnipRem : Hypermap :=
  G.snipRem hpl (scycle_revRing geo.plain hr)

/-- Gonthier's `rev_snipd_ring`: the border of `revSnipDisk`. -/
noncomputable abbrev revSnipdRing : List (G.revSnipDisk geo hpl hr).Dart :=
  G.snipdRing hpl (scycle_revRing geo.plain hr)

/-- Gonthier's `rev_snipr_ring`: the border of `revSnipRem`. -/
noncomputable abbrev revSniprRing : List (G.revSnipRem geo hpl hr).Dart :=
  G.sniprRing hpl (scycle_revRing geo.plain hr)

/-- Gonthier's `rev_snipr_ring_eq`: the border of `revSnipRem` is mapped by `snipr` onto `r.map
edge`. -/
lemma revSniprRing_eq :
    (G.revSniprRing geo hpl hr).map (G.snipr hpl (scycle_revRing geo.plain hr)) =
      r.map G.edge := by
  rw [map_sniprRing, revRing, List.reverse_reverse]

end RevSnipMaps

/-! ### Ring traces from both sides -/

section Cotrace

open Classical in
/-- The colour of the face of `x` under a colouring `k` of a map `H` embedded in `G` by `f`: the
colour of some dart of `H` whose image lies in the face of `x`, or `c0` if there is none
(Gonthier's `oapp k Color0 (pick (preim f (cface x)))`). -/
noncomputable def pickColor {H : Hypermap} (f : H.Dart → G.Dart) (k : H.Dart → Color)
    (x : G.Dart) : Color :=
  if h : ∃ y, G.cface x (f y) then k (Classical.choose h) else Color.c0

/-- If `k` is constant on darts of `H` whose images under `f` share a face, then `pickColor f k x`
is the colour `k y` of any dart `y` whose image lies in the face of `x`. -/
lemma pickColor_eq {H : Hypermap} {f : H.Dart → G.Dart} {k : H.Dart → Color}
    (hk : ∀ a b, G.cface (f a) (f b) → k a = k b) {x : G.Dart} {y : H.Dart}
    (hxy : G.cface x (f y)) : pickColor f k x = k y := by
  have h : ∃ y, G.cface x (f y) := ⟨y, hxy⟩
  unfold pickColor
  simp only [h, ↓reduceDIte]
  exact hk _ _ ((Classical.choose_spec h).symm.trans hxy)

/-- If `k` is constant on darts of `H` whose images under `f` share a face, then `pickColor f k` is
constant on faces. -/
lemma pickColor_congr {H : Hypermap} {f : H.Dart → G.Dart} {k : H.Dart → Color}
    (hk : ∀ a b, G.cface (f a) (f b) → k a = k b) {x x' : G.Dart} (hxx : G.cface x x') :
    pickColor f k x = pickColor f k x' := by
  by_cases h : ∃ y, G.cface x (f y)
  · obtain ⟨y, hy⟩ := h
    rw [pickColor_eq hk hy, pickColor_eq hk (hxx.symm.trans hy)]
  · have h' : ¬ ∃ y, G.cface x' (f y) := fun ⟨y, hy⟩ => h ⟨y, hxx.trans hy⟩
    unfold pickColor
    simp only [h, h', ↓reduceDIte]

/-- In a face-simple `rlink` cycle `r`, the edge of the predecessor of the `i`-th dart lies in the
face of the `i`-th dart. -/
lemma ring_face_shift {r : List G.Dart} (hr : G.SCycle G.rlink r) (i : ℕ) (hi : i < r.length) :
    G.cface (G.edge (r[(i + (r.length - 1)) % r.length]'(Nat.mod_lt _ (by omega)))) r[i] := by
  have hn : 0 < r.length := by omega
  have h := cyclePath_rel_next hr.2.nodup hr.1 _
    (List.getElem_mem (Nat.mod_lt (i + (r.length - 1)) hn))
  simp only [List.next_getElem _ hr.2.nodup] at h
  have e : ((i + (r.length - 1)) % r.length + 1) % r.length = i := by
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show i + (r.length - 1) + 1 = i + r.length by
      omega, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
  simp only [e] at h
  exact h

variable (geo : G.PlanarBridgelessPlainConnected) (hpl : G.Planar) {r : List G.Dart}
  (hr : G.SCycle G.rlink r)

include geo in
/-- Gonthier's `rev_ring_cotrace`: the ring traces of the disk map of `r` are the ring traces
of the remainder map of `revRing r`, read along its border rotated right by one. -/
theorem revRing_cotrace (hp : G.properRing r) (et : Colseq) :
    (G.snipDisk hpl hr).RingTrace (G.snipdRing hpl hr) et ↔
      (G.snipRem hpl (scycle_revRing geo.plain hr)).RingTrace
        ((G.sniprRing hpl (scycle_revRing geo.plain hr)).rotate (r.length - 1)) et := by
  have hplain := geo.plain
  have hrr := scycle_revRing hplain hr
  have ppGr := snip_patch G hpl hrr
  have hlend : (G.snipdRing hpl hr).length = r.length := by
    have := congrArg List.length (map_snipdRing G hpl hr)
    simpa using this
  have hlenr : (G.sniprRing hpl hrr).length = r.length := by
    rw [← List.length_map (G.snipr hpl hrr), map_sniprRing, List.length_reverse, revRing,
      List.length_reverse, List.length_map]
  have hvald : ∀ i (h : i < (G.snipdRing hpl hr).length),
      G.snipd hpl hr (G.snipdRing hpl hr)[i] = r[i]'(hlend ▸ h) := by
    intro i h
    have := congrArg (fun l => l[i]?) (map_snipdRing G hpl hr)
    simp only [List.getElem?_map, List.getElem?_eq_getElem h,
      List.getElem?_eq_getElem (hlend ▸ h), Option.map_some, Option.some.injEq] at this
    exact this
  have hvalr : ∀ j (h : j < (G.sniprRing hpl hrr).length),
      G.snipr hpl hrr (G.sniprRing hpl hrr)[j] = G.edge (r[j]'(hlenr ▸ h)) := by
    intro j h
    have := congrArg (fun l => l[j]?) (revSniprRing_eq G geo hpl hr)
    simp only [List.getElem?_map, List.getElem?_eq_getElem h,
      List.getElem?_eq_getElem (hlenr ▸ h), Option.map_some, Option.some.injEq] at this
    exact this
  -- the two borders, read in parallel, meet the same faces
  have hpar : ∀ i (hi : i < r.length),
      G.cface (G.snipr hpl hrr (((G.sniprRing hpl hrr).rotate (r.length - 1))[i]'(by
        rw [List.length_rotate, hlenr]; exact hi)))
        (G.snipd hpl hr ((G.snipdRing hpl hr)[i]'(hlend ▸ hi))) := by
    intro i hi
    simp only [List.getElem_rotate, hvalr, hvald]
    simp only [hlenr]
    exact ring_face_shift hr i hi
  have hkd : ∀ {kd : (G.snipDisk hpl hr).Dart → Color}, Coloring kd → ∀ a b,
      G.cface (G.snipd hpl hr a) (G.snipd hpl hr b) → kd a = kd b := fun hk a b h =>
    hk.eq_of_cface ((cface_snipd G hpl hr a b).mpr h)
  have hkr : ∀ {kr : (G.snipRem hpl hrr).Dart → Color}, Coloring kr → ∀ a b,
      G.cface (G.snipr hpl hrr a) (G.snipr hpl hrr b) → kr a = kr b := fun hk a b h =>
    hk.eq_of_cface ((patch_face_r ppGr a b).mpr h)
  constructor
  · rintro ⟨kd, hkdc, rfl⟩
    refine ⟨fun xr => pickColor (G.snipd hpl hr) kd (G.snipr hpl hrr xr), ⟨?_, ?_⟩, ?_⟩
    · -- edges
      have krE : ∀ xr : (G.snipRem hpl hrr).Dart, (xr : G.Dart) ∉ G.revRing r →
          pickColor (G.snipd hpl hr) kd (G.snipr hpl hrr ((G.snipRem hpl hrr).edge xr)) ≠
            pickColor (G.snipd hpl hr) kd (G.snipr hpl hrr xr) := by
        intro xr hxr
        have hdN : G.diskN r xr := by
          by_contra h
          exact xr.2 ⟨(diskN_revRing geo hr hp _).mpr h, hxr⟩
        set xd : (G.snipDisk hpl hr).Dart := ⟨xr, hdN⟩
        set w := (G.snipDisk hpl hr).face ((G.snipDisk hpl hr).edge xd)
        have hw : G.snipd hpl hr w = G.face (G.edge xr) := by
          apply G.node_injective
          rw [G.node_face_edge]
          exact congrArg Subtype.val ((G.snipDisk hpl hr).node_face_edge xd)
        rw [pickColor_eq (hkd hkdc) (x := G.snipr hpl hrr xr) (y := xd)
          (Equiv.Perm.SameCycle.refl _ _)]
        rw [pickColor_eq (hkd hkdc) (y := w) (by
          rw [hw]; exact (Equiv.Perm.SameCycle.refl _ _).apply_right)]
        rw [hkdc.2]
        exact hkdc.1 xd
      intro xr
      by_cases hxr : (xr : G.Dart) ∈ G.revRing r
      · have hex : ((G.snipRem hpl hrr).edge xr : G.Dart) ∉ G.revRing r := by
          intro h
          rw [mem_revRing hplain] at hxr h
          change G.edge (G.edge xr) ∈ r at h
          rw [(hplain _).1] at h
          have := diskN_edge_ring geo hr hp hxr
          rw [(hplain _).1] at this
          exact this (mem_diskN_of_mem h)
        have hee : (G.snipRem hpl hrr).edge ((G.snipRem hpl hrr).edge xr) = xr :=
          Subtype.ext (hplain _).1
        have := krE _ hex
        rw [hee] at this
        exact fun h => this h.symm
      · exact krE xr hxr
    · intro xr
      exact pickColor_congr (hkd hkdc)
        ((patch_face_r ppGr _ _).mp ((Equiv.Perm.SameCycle.refl _ _).apply_left))
    · congr 1
      refine List.ext_getElem (by simp [hlend, hlenr]) fun i h1 h2 => ?_
      simp only [List.getElem_map]
      exact (pickColor_eq (hkd hkdc) (hpar i (hlend ▸ (List.length_map _ ▸ h1)))).symm
  · rintro ⟨kr, hkrc, rfl⟩
    refine ⟨fun xd => pickColor (G.snipr hpl hrr) kr (G.snipd hpl hr xd), ⟨?_, ?_⟩, ?_⟩
    · have kdN : ∀ w : (G.snipDisk hpl hr).Dart,
          pickColor (G.snipr hpl hrr) kr (G.snipd hpl hr ((G.snipDisk hpl hr).node w)) ≠
            pickColor (G.snipr hpl hrr) kr (G.snipd hpl hr w) := by
        intro w
        have hnx : ¬ G.diskE (G.revRing r) (G.node w) := by
          intro h
          have := (diskN_revRing geo hr hp _).mp h.1
          exact this ((diskN_node _).mpr w.2)
        set nxr : (G.snipRem hpl hrr).Dart := ⟨G.node w, hnx⟩
        rw [pickColor_eq (hkr hkrc) (x := G.snipd hpl hr ((G.snipDisk hpl hr).node w)) (y := nxr)
          (Equiv.Perm.SameCycle.refl _ _)]
        rw [pickColor_eq (hkr hkrc) (x := G.snipd hpl hr w) (y := (G.snipRem hpl hrr).edge nxr) (by
          change G.cface w (G.edge (G.node w))
          have : G.face (G.edge (G.node (w : G.Dart))) = w := G.face_edge_node w
          unfold cface
          conv_lhs => rw [← this]
          exact ((Equiv.Perm.SameCycle.refl _ _).apply_right).symm)]
        exact fun h => hkrc.1 nxr h.symm
      intro xd
      beta_reduce
      have e1 := pickColor_congr (hkr hkrc) (x := G.snipd hpl hr ((G.snipDisk hpl hr).edge xd))
        (x' := G.snipd hpl hr ((G.snipDisk hpl hr).face ((G.snipDisk hpl hr).edge xd)))
        ((cface_snipd G hpl hr _ _).mp ((Equiv.Perm.SameCycle.refl _ _).apply_right))
      have e2 := (G.snipDisk hpl hr).node_face_edge xd
      rw [e1]
      conv_rhs => rw [← e2]
      exact (kdN _).symm
    · intro xd
      exact pickColor_congr (hkr hkrc)
        ((cface_snipd G hpl hr _ _).mp ((Equiv.Perm.SameCycle.refl _ _).apply_left))
    · congr 1
      refine List.ext_getElem (by simp [hlend, hlenr]) fun i h1 h2 => ?_
      simp only [List.getElem_map]
      have hi : i < r.length := by simpa [hlenr] using h1
      exact (pickColor_eq (hkr hkrc) (hpar i hi).symm).symm

/-- `UCycle` is invariant under rotation. -/
lemma uCycle_rotate {α : Type*} (R : α → α → Prop) (l : List α) (n : ℕ) :
    UCycle R (l.rotate n) ↔ UCycle R l := by
  have e : ((l.rotate n : List α) : Cycle α) = (l : Cycle α) :=
    Cycle.coe_eq_coe.mpr (List.IsRotated.forall l n)
  rw [uCycle_iff, uCycle_iff, e]

include geo in
/-- Gonthier's `ring_disk_closed`: the ring traces of the disk map of a proper ring of a cubic
map are Kempe closed. -/
theorem ring_disk_closed (hp : G.properRing r) (hc : G.Cubic) :
    KempeClosed ((G.snipDisk hpl hr).RingTrace (G.snipdRing hpl hr)) := by
  have hrr := scycle_revRing geo.plain hr
  have ppGr := snip_patch G hpl hrr
  have geoGrr : (G.snipRem hpl hrr).UcyclePlanarPlainQuasicubic
      ((G.sniprRing hpl hrr).rotate (r.length - 1)) :=
    { plain := ((plain_patch ppGr).mp geo.plain).2
      quasicubic := fun x hx => ((cubic_patch ppGr).mp hc).2 x (fun h => hx (List.mem_rotate.mpr h))
      ucycle := (uCycle_rotate _ _ _).mpr (ucycle_sniprRing G hpl hrr)
      planar := planar_snipr G hpl hrr }
  intro et het
  obtain ⟨h1, w, hw1, hw2⟩ := kempe_map geoGrr et ((revRing_cotrace geo hpl hr hp et).mp het)
  exact ⟨fun g => (revRing_cotrace geo hpl hr hp _).mpr (h1 g), w, hw1,
    fun et' h => (revRing_cotrace geo hpl hr hp et').mpr (hw2 et' h)⟩

include geo in
/-- Gonthier's `colorable_from_ring`: a ring trace of the disk map whose reverse is a ring trace
of the disk map of the reversed ring yields a colouring of `G`. -/
theorem colorable_from_ring (hp : G.properRing r) (et : Colseq)
    (hd : (G.snipDisk hpl hr).RingTrace (G.snipdRing hpl hr) et)
    (hrd : (G.revSnipDisk geo hpl hr).RingTrace (G.revSnipdRing geo hpl hr) et.reverse) :
    G.FourColorable := by
  have hrr := scycle_revRing geo.plain hr
  have ppGr := snip_patch G hpl hrr
  obtain ⟨kr, hkr, het⟩ := (revRing_cotrace geo hpl hr hp et).mp hd
  refine (colorable_patch ppGr).mpr ⟨et.reverse, hrd, kr, hkr, ?_⟩
  have hlenr : (G.sniprRing hpl hrr).length = r.length := by
    rw [← List.length_map (G.snipr hpl hrr), map_sniprRing, List.length_reverse, revRing,
      List.length_reverse, List.length_map]
  have hpos : 0 < r.length := by
    match r, hp with
    | _ :: _, _ => simp
  rw [List.reverse_reverse, het, List.map_rotate, trace_rot, List.rotate_rotate,
    show r.length - 1 + 1 = (trace ((G.sniprRing hpl hrr).map kr)).length by
      simp [hlenr]; omega, List.rotate_length]

end Cotrace

end Hypermap

end MetaMathlibExt.FourColor
