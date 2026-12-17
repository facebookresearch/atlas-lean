/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.KestenStigumMaxLikelihood.Forest

/-!
# The sibling of an overlap vertex

The canonical vertex `v` of an overlap pair hangs at most `ℓ` levels below the last vertex `p` of
its cluster with cluster leaves outside `v`; the other child of `p` is a vertex of the cluster
beside `v`. The edges of `T#` realizing the split of `v` lie on a path of bounded length.
-/

@[expose] public section

namespace WantedExt.Biology.KestenStigumMaxLikelihoodWanted

open MathlibExt.Biology.Phylogenetics.BalancedMinimumEvolution

variable {X : Type*} [DecidableEq X] (ℓ : ℕ) (M : Finset X → Prop) [DecidablePred M]
variable {T₀ T₁ : UTree X} (hL₀ : ∀ x : X, x ∈ T₀.labels) (hnd₀ : T₀.labels.Nodup)

include hL₀ in
theorem scl_below {c : List Bool} {x : X} (hx : x ∈ Scl ℓ M T₀ c) : c <+: uaddr T₀ x := by
  have := (Finset.mem_filter.mp hx).2
  rw [← this]; exact (croot_spec ℓ M hL₀ x).2.1

theorem piece_top {c : List Bool} (h : ∀ x ∈ Scl ℓ M T₀ c, c <+: uaddr T₀ x) {w : List Bool}
    (hw : w <+: c) : piece ℓ M T₀ c w = Scl ℓ M T₀ c := by
  ext x; rw [mem_piece]; exact ⟨fun h' => h'.1, fun h' => ⟨h', hw.trans (h x h')⟩⟩

/- Leaves below a vertex not at a leaf lie below one of its two children. -/
theorem piece_split {c p : List Bool} (hp : ∀ x ∈ piece ℓ M T₀ c p, p ≠ uaddr T₀ x) :
    piece ℓ M T₀ c p = piece ℓ M T₀ c (p ++ [false]) ∪ piece ℓ M T₀ c (p ++ [true]) := by
  ext x
  simp only [Finset.mem_union, mem_piece]
  constructor
  · intro h
    obtain ⟨b, hb⟩ := exists_child_prefix h.2 (hp x ((mem_piece ℓ M).mpr h))
    cases b
    · exact Or.inl ⟨h.1, hb⟩
    · exact Or.inr ⟨h.1, hb⟩
  · rintro (h | h) <;> exact ⟨h.1, (List.prefix_append _ _).trans h.2⟩

include hL₀ hnd₀ in
/- **The sibling of an overlap vertex** (derived here). -/
theorem sibling (hℓ : 2 ≤ ℓ) {c v : List Bool} (hc : c ∈ CR ℓ M T₀)
    (hcan : Canon T₀ (Scl ℓ M T₀ c) v) :
    ∃ p b, p ++ [b] <+: v ∧ v.length ≤ p.length + ℓ ∧ InCl ℓ M T₀ c (p ++ [!b]) ∧
      piece ℓ M T₀ c (p ++ [b]) = piece ℓ M T₀ c v := by
  classical
  obtain ⟨hne, hns, hlcp⟩ := hcan
  have hpv : piece ℓ M T₀ c v = cladeOf T₀ (Scl ℓ M T₀ c) v := rfl
  have hcb : ∀ x ∈ Scl ℓ M T₀ c, c <+: uaddr T₀ x := fun x hx => scl_below ℓ M hL₀ hx
  -- `v` lies below `c`
  have hL : ((cladeOf T₀ (Scl ℓ M T₀ c) v).toList.map (uaddr T₀)) ≠ [] := by
    obtain ⟨z, hz⟩ := hne
    intro h0
    have : uaddr T₀ z ∈ (cladeOf T₀ (Scl ℓ M T₀ c) v).toList.map (uaddr T₀) :=
      List.mem_map.mpr ⟨z, Finset.mem_toList.mpr hz, rfl⟩
    rw [h0] at this; simp at this
  have hcv : c <+: v := by
    rw [hlcp]
    refine (prefix_lcpL hL).mpr fun z hz => ?_
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hz
    exact hcb b (Finset.mem_filter.mp (Finset.mem_toList.mp hb)).1
  -- the last depth where the leaves below the prefix of `v` differ from those below `v`
  set K := (Finset.range (v.length + 1)).filter fun k =>
    piece ℓ M T₀ c (v.take k) ≠ piece ℓ M T₀ c v
  have hcK : c.length ∈ K := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := hcv.length_le; omega), ?_⟩
    rw [← List.prefix_iff_eq_take.mp hcv, piece_top ℓ M hcb (List.prefix_refl _)]
    exact fun h => hns (by rw [← hpv, ← h])
  set k₀ := K.max' ⟨_, hcK⟩
  have hk₀K := K.max'_mem ⟨_, hcK⟩
  obtain ⟨hk₀r, hk₀ne⟩ := Finset.mem_filter.mp hk₀K
  have hk₀v : k₀ < v.length := by
    rcases Nat.lt_or_ge k₀ v.length with h | h
    · exact h
    · exfalso; apply hk₀ne; rw [List.take_of_length_le h]
  have hk₀c : c.length ≤ k₀ := K.le_max' _ hcK
  have hmax : ∀ k, k₀ < k → k ≤ v.length → piece ℓ M T₀ c (v.take k) = piece ℓ M T₀ c v := by
    intro k hk hkv
    by_contra h
    have := K.le_max' k (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), h⟩)
    omega
  set p := v.take k₀
  set b := v.get ⟨k₀, hk₀v⟩
  have hpb : p ++ [b] = v.take (k₀ + 1) := by
    simp only [p, b]; rw [List.take_add_one, List.getElem?_eq_getElem hk₀v]; rfl
  have hpbv : p ++ [b] <+: v := by rw [hpb]; exact List.take_prefix _ _
  have hpieceb : piece ℓ M T₀ c (p ++ [b]) = piece ℓ M T₀ c v := by
    rw [hpb]; exact hmax _ (by omega) (by omega)
  have hplen : p.length = k₀ := by simp [p]; omega
  refine ⟨p, b, hpbv, ?_, ?_, hpieceb⟩
  · -- the chain from `p` to `v` is short
    by_contra hlong
    push Not at hlong
    -- an `ℓ`-level strictly between `p` and `v`
    obtain ⟨d, hd1, hd2, hdl⟩ : ∃ d, k₀ < d ∧ d ≤ k₀ + ℓ ∧ d % ℓ = 0 := by
      refine ⟨(k₀ / ℓ + 1) * ℓ, ?_, ?_, by simp⟩
      · have := Nat.lt_div_mul_add (a := k₀) (b := ℓ) (by omega); nlinarith
      · have := Nat.div_mul_le_self k₀ ℓ; nlinarith
    set w := v.take d
    have hwv : w <+: v := List.take_prefix _ _
    have hwl : w.length = d := by simp [w]; omega
    have hpw : piece ℓ M T₀ c w = piece ℓ M T₀ c v := hmax d hd1 (by omega)
    have hwin : InCl ℓ M T₀ c w := ⟨hc, prefix_take_of_le hcv (by omega),
      by rw [hpw]; exact hne⟩
    obtain ⟨W, hW, hWl⟩ := gpA_inCl ℓ M hL₀ hnd₀ (by omega) hwin
    have hoff : offs ℓ w.length = ℓ := by unfold offs; rw [hwl, hdl]; simp
    rcases W with x | ⟨a, s⟩ | ⟨a, W0, b', W1⟩
    · -- a leaf: but `v` lies strictly below `w`
      have e := gpA_leaf ℓ M hnd₀ hW
      obtain ⟨z, hz⟩ := hne
      have hzv := (Finset.mem_filter.mp hz).2
      have := eq_of_leaf_prefix (e ▸ usub_uaddr (hL₀ x)) (hwv.trans hzv)
        (by rw [usub_uaddr (hL₀ z)]; rfl)
      have h1 := hzv.length_le
      have h2 := congrArg List.length this
      rw [hwl] at h2
      omega
    · exact gpA_not_unary ℓ M hℓ hW hoff
    · have hch := node_children ℓ M (by omega) hnd₀ hW
      have hwvb' : w ++ [v.get ⟨d, by omega⟩] = v.take (d + 1) := by
        simp only [w]; rw [List.take_add_one, List.getElem?_eq_getElem (by omega)]; rfl
      have hwvb : w ++ [v.get ⟨d, by omega⟩] <+: v := by
        rw [hwvb']; exact List.take_prefix _ _
      obtain ⟨x, hx, hxb⟩ := hch (!v.get ⟨d, by omega⟩)
      have hxp : x ∈ piece ℓ M T₀ c v := by rw [← hpw, ← hWl]; exact List.mem_toFinset.mpr hx
      have := prefix_singleton_eq hxb ((hwvb).trans ((mem_piece ℓ M).mp hxp).2)
      simp at this
  · -- the sibling holds leaves of the cluster
    have hpnl : ∀ x ∈ piece ℓ M T₀ c p, p ≠ uaddr T₀ x := by
      intro x _ he
      obtain ⟨z, hz⟩ := hne
      have hzv := (Finset.mem_filter.mp hz).2
      have := eq_of_leaf_prefix (he ▸ usub_uaddr (hL₀ x)) ((List.take_prefix _ _).trans hzv)
        (by rw [usub_uaddr (hL₀ z)]; rfl)
      have h1 := hzv.length_le
      have h2 := congrArg List.length this
      rw [hplen] at h2
      omega
    have hsplit := piece_split ℓ M hpnl
    have hpne : piece ℓ M T₀ c p ≠ piece ℓ M T₀ c v := hk₀ne
    obtain ⟨y, hy⟩ : (piece ℓ M T₀ c (p ++ [!b])).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro h0
      apply hpne
      rw [hsplit, ← hpieceb]
      rcases Bool.eq_false_or_eq_true b with hb | hb
      · rw [hb] at h0 ⊢; simp only [Bool.not_true] at h0; rw [h0, Finset.empty_union]
      · rw [hb] at h0 ⊢; simp only [Bool.not_false] at h0; rw [h0, Finset.union_empty]
    refine ⟨hc, ?_, ⟨y, hy⟩⟩
    exact (prefix_take_of_le hcv hk₀c).trans (List.prefix_append _ _)

variable (hL₁ : ∀ x : X, x ∈ T₁.labels)

/- The side of an image: two leaves on one side of an edge put the median on that side. -/
theorem med_side (hL₁ : ∀ x : X, x ∈ T₁.labels) {a1 a2 w : X} (e : List Bool)
    (he : e ∈ ancE (uaddr T₁ a1) ↔ e ∈ ancE (uaddr T₁ a2)) :
    e ∈ ancE (med (uaddr T₁ a1) (uaddr T₁ a2) (uaddr T₁ w)) ↔ e ∈ ancE (uaddr T₁ a1) := by
  have n1 : uaddr T₁ a1 ≠ [] := ne_nil_of_usub (usub_uaddr (hL₁ a1))
  have n2 : uaddr T₁ a2 ≠ [] := ne_nil_of_usub (usub_uaddr (hL₁ a2))
  have n3 : uaddr T₁ w ≠ [] := ne_nil_of_usub (usub_uaddr (hL₁ w))
  rw [mem_ancE_med n1 n2 n3]
  by_cases k : e ∈ ancE (uaddr T₁ a1)
  · have k' := he.mp k; tauto
  · have k' : e ∉ ancE (uaddr T₁ a2) := fun h => k (he.mpr h); tauto

include hL₁ in
/- **The image of a canonical vertex** lies on the side of its clade. -/
theorem cand_canon {c v : List Bool} (hcan : Canon T₀ (Scl ℓ M T₀ c) v) :
    ∃ v₁, Cand T₀ T₁ (Scl ℓ M T₀ c) v v₁ ∧ ∃ a1 ∈ piece ℓ M T₀ c v, ∃ a2 ∈ piece ℓ M T₀ c v,
      ∀ e, (e ∈ ancE (uaddr T₁ a1) ↔ e ∈ ancE (uaddr T₁ a2)) →
        (e ∈ ancE v₁ ↔ e ∈ ancE (uaddr T₁ a1)) := by
  classical
  obtain ⟨hne, hns, hlcp⟩ := hcan
  set A := cladeOf T₀ (Scl ℓ M T₀ c) v
  have hA : piece ℓ M T₀ c v = A := rfl
  have hL : A.toList.map (uaddr T₀) ≠ [] := by
    obtain ⟨z, hz⟩ := hne
    intro h0
    have : uaddr T₀ z ∈ A.toList.map (uaddr T₀) := List.mem_map.mpr
        ⟨z, Finset.mem_toList.mpr hz, rfl⟩
    rw [h0] at this; simp at this
  have hvA : ∀ a ∈ A, v <+: uaddr T₀ a := fun a ha => (Finset.mem_filter.mp ha).2
  obtain ⟨w, hwS, hwA⟩ : ∃ w ∈ Scl ℓ M T₀ c, w ∉ A := by
    by_contra h; push Not at h
    exact hns (Finset.Subset.antisymm (Finset.filter_subset _ _) h)
  have hwv : ¬v <+: uaddr T₀ w := fun h => hwA (Finset.mem_filter.mpr ⟨hwS, h⟩)
  by_cases hleaf : ∃ a ∈ A, v = uaddr T₀ a
  · obtain ⟨a, ha, rfl⟩ := hleaf
    exact ⟨uaddr T₁ a, Or.inl ⟨a, (Finset.mem_filter.mp ha).1, rfl, rfl⟩, a, ha, a, ha,
      fun _ _ => Iff.rfl⟩
  · push Not at hleaf
    have side : ∀ d : Bool, ∃ a ∈ A, v ++ [d] <+: uaddr T₀ a := by
      intro d
      obtain ⟨z, hz, hnz⟩ := exists_not_prefix_lcpL hL (!d)
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hz
      rw [Finset.mem_toList] at ha
      obtain ⟨d', hd'⟩ := exists_child_prefix (hvA a ha) (hleaf a ha)
      refine ⟨a, ha, ?_⟩
      rw [← hlcp] at hnz
      cases d <;> cases d'
      · exact hd'
      · exact absurd hd' hnz
      · exact absurd hd' hnz
      · exact hd'
    obtain ⟨a1, ha1, h1⟩ := side false
    obtain ⟨a2, ha2, h2⟩ := side true
    exact ⟨_, Or.inr ⟨a1, (Finset.mem_filter.mp ha1).1, a2, (Finset.mem_filter.mp ha2).1, w, hwS,
      h1, h2, hwv, rfl⟩, a1, ha1, a2, ha2, fun e he => med_side hL₁ e he⟩

include hL₀ hnd₀ hL₁ in
/- A candidate below a vertex of a cluster, within `ℓ` levels, on the side of its own leaves. -/
theorem cand_below (hℓ : 2 ≤ ℓ) {c s : List Bool} (hs : InCl ℓ M T₀ c s) {w : X}
    (hw : w ∈ Scl ℓ M T₀ c) (hws : ¬s <+: uaddr T₀ w) :
    ∃ s' s₁, s <+: s' ∧ s'.length ≤ s.length + ℓ ∧ Cand T₀ T₁ (Scl ℓ M T₀ c) s' s₁ ∧
      ∃ b1 ∈ piece ℓ M T₀ c s', ∃ b2 ∈ piece ℓ M T₀ c s', ∀ e,
        (e ∈ ancE (uaddr T₁ b1) ↔ e ∈ ancE (uaddr T₁ b2)) →
          (e ∈ ancE s₁ ↔ e ∈ ancE (uaddr T₁ b1)) := by
  have hℓ1 : 1 ≤ ℓ := by omega
  obtain ⟨s', hss, hsl, hs', hso⟩ := down_to_level ℓ M hℓ1 _ rfl hs
  have hoff : offs ℓ s.length ≤ ℓ := by unfold offs; omega
  have leafcase : ∀ x, s' = uaddr T₀ x → x ∈ piece ℓ M T₀ c s' →
      ∃ s₁, Cand T₀ T₁ (Scl ℓ M T₀ c) s' s₁ ∧
      ∃ b1 ∈ piece ℓ M T₀ c s', ∃ b2 ∈ piece ℓ M T₀ c s', ∀ e,
        (e ∈ ancE (uaddr T₁ b1) ↔ e ∈ ancE (uaddr T₁ b2)) →
          (e ∈ ancE s₁ ↔ e ∈ ancE (uaddr T₁ b1)) := fun x hx hxp =>
    ⟨uaddr T₁ x, Or.inl ⟨x, ((mem_piece ℓ M).mp hxp).1, hx, rfl⟩, x, hxp, x, hxp,
      fun _ _ => Iff.rfl⟩
  rcases hso with ⟨x, hx, hxp⟩ | hso
  · obtain ⟨s₁, h1, h2⟩ := leafcase x hx hxp
    exact ⟨s', s₁, hss, by omega, h1, h2⟩
  obtain ⟨W, hW, hWl⟩ := gpA_inCl ℓ M hL₀ hnd₀ hℓ1 hs'
  rcases W with x | ⟨a, t⟩ | ⟨a, W0, b, W1⟩
  · have e := gpA_leaf ℓ M hnd₀ hW
    have hxp : x ∈ piece ℓ M T₀ c s' := by rw [← hWl]; simp [RTreeU.labels, RTreeU.leaves]
    obtain ⟨s₁, h1, h2⟩ := leafcase x e.symm hxp
    exact ⟨s', s₁, hss, by omega, h1, h2⟩
  · exact absurd hso (gpA_not_unary ℓ M hℓ hW)
  · have hch := node_children ℓ M hℓ1 hnd₀ hW
    obtain ⟨b1, hb1, h1⟩ := hch false
    obtain ⟨b2, hb2, h2⟩ := hch true
    have inP : ∀ z ∈ (RTreeU.node a W0 b W1).labels, z ∈ piece ℓ M T₀ c s' := fun z hz => by
      rw [← hWl]; exact List.mem_toFinset.mpr hz
    exact ⟨s', _, hss, by omega, Or.inr ⟨b1, ((mem_piece ℓ M).mp (inP b1 hb1)).1, b2,
      ((mem_piece ℓ M).mp (inP b2 hb2)).1, w, hw, h1, h2, fun h => hws (hss.trans h), rfl⟩,
      b1, inP b1 hb1, b2, inP b2 hb2, fun e he => med_side hL₁ e he⟩

variable (hpos₀ : ∀ w ∈ utreeEdgeLengths T₀, 0 < w) (hpos₁ : ∀ w ∈ utreeEdgeLengths T₁, 0 < w)
  (hMM : ∀ S, M S → ∀ y ∈ S, ∀ z ∈ S,
    edist T₀ (uaddr T₀ y) (uaddr T₀ z) = edist T₁ (uaddr T₁ y) (uaddr T₁ z))

open scoped Classical in
include hL₀ hnd₀ hL₁ hpos₀ hpos₁ hMM in
/- **Few realizers** (derived here): the edges of `T#` realizing the split of an overlap vertex
lie on the path between the image of the vertex and that of a vertex beside it, within `2ℓ + 1`
edges in `T⁰`; so there are at most `L₀` of them when `g (2ℓ + 1) < f (L₀ + 1)`. -/
theorem realizers_le (hℓ : 3 ≤ ℓ) {f g : ℝ} (hf : 0 < f)
    (hfg₀ : ∀ w ∈ utreeEdgeLengths T₀, f ≤ w ∧ w ≤ g)
    (hfg₁ : ∀ w ∈ utreeEdgeLengths T₁, f ≤ w ∧ w ≤ g) {L₀ : ℕ}
    (hL₀' : g * (2 * ℓ + 1) < f * (L₀ + 1)) {c v : List Bool}
    (hcv : (c, v) ∈ Opairs ℓ M T₀ T₁) :
    ((edgesT T₁).filter fun e => Realizes T₀ T₁ (Scl ℓ M T₀ c) v e).card ≤ L₀ := by
  simp only [Opairs, Finset.mem_filter, Finset.mem_product] at hcv
  obtain ⟨⟨hc, -⟩, hcan, -⟩ := hcv
  obtain ⟨p, b, hpb, hvl, hs, hpieceb⟩ := sibling ℓ M hL₀ hnd₀ (by omega) hc hcan
  obtain ⟨v₁, hv₁, a1, ha1, a2, ha2, sv⟩ := cand_canon ℓ M hL₁ hcan
  have ha1v := ((mem_piece ℓ M).mp ha1).2
  have hpv : p <+: v := (List.prefix_append _ _).trans hpb
  -- a leaf of the clade is outside the sibling
  have hwout : ¬(p ++ [!b]) <+: uaddr T₀ a1 := fun h => by
    have := prefix_singleton_eq h (hpb.trans ha1v); cases b <;> simp at this
  obtain ⟨s', s₁, hss, hsl, hs₁, b1, hb1, b2, hb2, ss⟩ := cand_below ℓ M hL₀ hnd₀ hL₁ (by omega)
    hs ((mem_piece ℓ M).mp ha1).1 hwout
  have hb1s := ((mem_piece ℓ M).mp hb1).2
  have hb2s := ((mem_piece ℓ M).mp hb2).2
  have hb1v : ¬v <+: uaddr T₀ b1 := fun h => by
    have := prefix_singleton_eq (hpb.trans h) (hss.trans hb1s); cases b <;> simp at this
  have hb2v : ¬v <+: uaddr T₀ b2 := fun h => by
    have := prefix_singleton_eq (hpb.trans h) (hss.trans hb2s); cases b <;> simp at this
  have ha2v := ((mem_piece ℓ M).mp ha2).2
  -- every realizer separates the two images
  have hsub : ((edgesT T₁).filter fun e => Realizes T₀ T₁ (Scl ℓ M T₀ c) v e) ⊆ pathE v₁ s₁ := by
    intro e he
    obtain ⟨-, hR⟩ := Finset.mem_filter.mp he
    have sA : e ∈ ancE (uaddr T₁ a1) ↔ e ∈ ancE (uaddr T₁ a2) :=
      (hR a1 ((mem_piece ℓ M).mp ha1).1 a2 ((mem_piece ℓ M).mp ha2).1).mp
        ⟨fun _ => ha2v, fun _ => ha1v⟩
    have sB : e ∈ ancE (uaddr T₁ b1) ↔ e ∈ ancE (uaddr T₁ b2) :=
      (hR b1 ((mem_piece ℓ M).mp hb1).1 b2 ((mem_piece ℓ M).mp hb2).1).mp
        ⟨fun h => absurd h hb1v, fun h => absurd h hb2v⟩
    have sAB : ¬(e ∈ ancE (uaddr T₁ a1) ↔ e ∈ ancE (uaddr T₁ b1)) := fun h =>
      hb1v (((hR a1 ((mem_piece ℓ M).mp ha1).1 b1 ((mem_piece ℓ M).mp hb1).1).mpr h).mp ha1v)
    have k1 := sv e sA
    have k2 := ss e sB
    rcases Classical.em (e ∈ ancE v₁) with h | h
    · exact Finset.mem_symmDiff.mpr (Or.inl ⟨h, fun h' => sAB ⟨fun _ => k2.mp h',
        fun _ => k1.mp h⟩⟩)
    · exact Finset.mem_symmDiff.mpr (Or.inr ⟨by by_contra h'; exact sAB ⟨fun h'' => absurd
        (k1.mpr h'') h, fun h'' => absurd (k2.mpr h'') h'⟩, h⟩)
  refine (Finset.card_le_card hsub).trans ?_
  -- bound the length of the path
  obtain ⟨x0, -, rfl⟩ := Finset.mem_image.mp hc
  have hM := scl_match ℓ M (T₁ := T₁) hL₀ hnd₀ hℓ hMM x0
  have e := Cand.vdist hpos₀ hpos₁ hL₀ hL₁ hM hv₁ hs₁
  obtain ⟨t1, ht1⟩ := Option.isSome_iff_exists.mp (hv₁.valid hL₀ hL₁).1
  obtain ⟨t2, ht2⟩ := Option.isSome_iff_exists.mp (hs₁.valid hL₀ hL₁).1
  obtain ⟨u1, hu1⟩ := Option.isSome_iff_exists.mp (hv₁.valid hL₀ hL₁).2
  obtain ⟨u2, hu2⟩ := Option.isSome_iff_exists.mp (hs₁.valid hL₀ hL₁).2
  have k1 := edist_ge (fun w hw => (hfg₁ w hw).1) hu1 hu2
  have k2 := edist_le (fun w hw => (hfg₀ w hw).2) ht1 ht2
  have hps : p <+: s' := (List.prefix_append _ _).trans hss
  have k3 := gdist_le_of_prefix hpv hps
  have hsl' : s'.length ≤ p.length + 1 + ℓ := by simp at hsl; omega
  have k4 : (gdist v s' : ℝ) ≤ 2 * ℓ + 1 := by
    have : gdist v s' ≤ 2 * ℓ + 1 := by
      have := hpv.length_le; have := hps.length_le; omega
    exact_mod_cast this
  have hg0 : 0 ≤ g := by have := hfg₀ T₀.len List.mem_cons_self; linarith
  have k5 : f * gdist v₁ s₁ < f * (L₀ + 1) := by nlinarith
  have k6 : (gdist v₁ s₁ : ℝ) < L₀ + 1 := lt_of_mul_lt_mul_left k5 hf.le
  have : gdist v₁ s₁ < L₀ + 1 := by exact_mod_cast k6
  unfold gdist at this
  omega

end WantedExt.Biology.KestenStigumMaxLikelihoodWanted
