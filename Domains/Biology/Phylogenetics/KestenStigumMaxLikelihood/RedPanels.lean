/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.KestenStigumMaxLikelihood.Clusters

/-!
# A test panel at each good red vertex

At an `ℓ`-vertex whose would-be cluster does not match, two leaves of the would-be cluster at
different distances lie in different clusters rooted at most `ℓ` levels below. When those two
clusters have split-disjoint images in `T#`, a raw panel lies within a bounded number of levels
below the vertex (in the many-R case of the source's proof of Proposition 3, §5.5, by a route
derived here).
-/

@[expose] public section

namespace WantedExt.Biology.KestenStigumMaxLikelihoodWanted

open MathlibExt.Biology.Phylogenetics.BalancedMinimumEvolution

variable {X : Type*} [DecidableEq X] (ℓ : ℕ) (M : Finset X → Prop) [DecidablePred M]

theorem gdist_comm (a b : List Bool) : gdist a b = gdist b a := by
  unfold gdist pathE; rw [symmDiff_comm]

theorem gdist_triangle (a b c : List Bool) : gdist a c ≤ gdist a b + gdist b c := by
  unfold gdist pathE
  exact (Finset.card_le_card (symmDiff_triangle (ancE a) (ancE b) (ancE c))).trans
    (Finset.card_union_le _ _)

theorem gdist_prefix_le {c w : List Bool} (hcw : c <+: w) : gdist c w ≤ w.length - c.length := by
  rw [card_pathE]
  have h1 : ancE c \ ancE w = ∅ := by
    rw [Finset.sdiff_eq_empty_iff_subset]; exact ancE_subset_of_prefix' hcw
  rw [h1, Finset.card_empty, zero_add]
  have : ancE w \ ancE c ⊆ ((Finset.range (w.length - c.length)).image
      fun k => w.take (c.length + 1 + k)) := by
    intro e he
    rw [Finset.mem_sdiff] at he
    have hw0 : w ≠ [] := by rintro rfl; simp [ancE] at he
    obtain ⟨hp, n0, n1⟩ := (mem_ancE_iff hw0).mp he.1
    have hlong : c.length < e.length := by
      by_contra hle; push Not at hle
      have hec : e <+: c := List.prefix_of_prefix_length_le hp hcw hle
      have hc0 : c ≠ [] := by rintro rfl; exact n0 (List.prefix_nil.mp hec)
      exact he.2 ((mem_ancE_iff hc0).mpr ⟨hec, n0, n1⟩)
    have hel := hp.length_le
    refine Finset.mem_image.mpr ⟨e.length - c.length - 1, Finset.mem_range.mpr (by omega), ?_⟩
    have he' : e = w.take e.length := List.prefix_iff_eq_take.mp hp
    calc w.take (c.length + 1 + (e.length - c.length - 1)) = w.take e.length := by
          congr 1; omega
      _ = e := he'.symm
  exact (Finset.card_le_card this).trans (Finset.card_image_le.trans (by simp))

variable {T : UTree X} (hL : ∀ x : X, x ∈ T.labels) (hnd : T.labels.Nodup)

include hL hnd in
/- **Cluster roots below a non-green `ℓ`-vertex**: a leaf of the pruned subtree at a child of a
non-green `ℓ`-vertex `u` has its cluster root strictly below `u`, at most `ℓ` levels down. -/
theorem croot_under (hℓ : 1 ≤ ℓ) {u : List Bool} (hul : u.length % ℓ = 0)
    (hu0 : gpA ℓ M T u = none) {a : X} {ba : Bool} {Wb : RTreeU X}
    (hWb : gpA ℓ M T (u ++ [ba]) = some Wb) (ha : a ∈ Wb.labels) :
    u <+: croot ℓ M T a ∧ u ≠ croot ℓ M T a ∧ (croot ℓ M T a).length ≤ u.length + ℓ := by
  have hua : u ++ [ba] <+: uaddr T a := (gpA_labels_below ℓ M hnd hWb ha).2
  have hua' : u <+: uaddr T a := (List.prefix_append u [ba]).trans hua
  obtain ⟨hc0, hca, hcl, C, hC, haC⟩ := croot_spec ℓ M hL a
  have notabove : ¬croot ℓ M T a <+: u := by
    intro h
    rcases hcl with hl | hl
    · obtain ⟨s, hs⟩ := h
      obtain ⟨Q, hQ, -, -⟩ := gpA_desc ℓ M hℓ hnd s hC haC (by rw [hs]; exact hua')
      rw [hs, hu0] at hQ; cases hQ
    · -- `u` would be the leaf itself, which has no child
      have e := hua'.eq_of_length (le_antisymm hua'.length_le (by rw [← hl]; exact h.length_le))
      obtain ⟨t, ht, -⟩ := gpA_usub ℓ M hWb
      rw [e, usub_leaf_append (usub_uaddr (hL a)) (by simp)] at ht; cases ht
  have hbelow : u <+: croot ℓ M T a := by
    rcases prefix_or_prefix hua' hca with h | h
    · exact h
    · exact absurd h notabove
  refine ⟨hbelow, fun h => notabove (h ▸ List.prefix_refl _), ?_⟩
  -- a qualifying vertex at most `ℓ` levels below `u`
  by_cases hlen : u.length + ℓ ≤ (uaddr T a).length
  · set v := (uaddr T a).take (u.length + ℓ)
    have hvl : v.length = u.length + ℓ := by simp [v]; omega
    have hv : u ++ [ba] <+: v := List.prefix_of_prefix_length_le hua (List.take_prefix _ _)
      (by simp; omega)
    obtain ⟨s, hs⟩ := hv
    obtain ⟨V, hV, haV, -⟩ := gpA_desc ℓ M hℓ hnd s hWb ha (by rw [hs]; exact List.take_prefix _ _)
    rw [hs] at hV
    have hq : CRootFor ℓ M T a v := ⟨fun h => by rw [h] at hvl; simp at hvl; omega,
      List.take_prefix _ _, Or.inl (by rw [hvl, Nat.add_mod_right]; exact hul), V, hV, haV⟩
    have := (croot_le ℓ M hL hq).length_le
    omega
  · have := (croot_le ℓ M hL (crootFor_self ℓ M hL a)).length_le
    omega

omit hL hnd in
theorem mem_comb_labels {T : UTree X} {u : List Bool} {a c : ℝ} {W : RTreeU X}
    (hW : comb a (gpA ℓ M T (u ++ [false])) c (gpA ℓ M T (u ++ [true])) = some W) {x : X}
    (hx : x ∈ W.labels) : ∃ b Wb, gpA ℓ M T (u ++ [b]) = some Wb ∧ x ∈ Wb.labels := by
  have h := oLabels_comb a c (gpA ℓ M T (u ++ [false])) (gpA ℓ M T (u ++ [true]))
  rw [hW, oLabels_some] at h
  rw [h, List.mem_append] at hx
  rcases hx with hx | hx
  · rcases h0 : gpA ℓ M T (u ++ [false]) with _ | W0
    · rw [h0] at hx; simp at hx
    · rw [h0] at hx; exact ⟨false, W0, h0, hx⟩
  · rcases h1 : gpA ℓ M T (u ++ [true]) with _ | W1
    · rw [h1] at hx; simp at hx
    · rw [h1] at hx; exact ⟨true, W1, h1, hx⟩

variable {T₀ T₁ : UTree X} (hpos₀ : ∀ w ∈ utreeEdgeLengths T₀, 0 < w)
  (hpos₁ : ∀ w ∈ utreeEdgeLengths T₁, 0 < w)
  (hL₀ : ∀ x : X, x ∈ T₀.labels) (hL₁ : ∀ x : X, x ∈ T₁.labels)

include hpos₀ hpos₁ hL₀ hL₁ in
/- **A raw panel at a red vertex with split-disjoint child clusters.** -/
theorem panel_at_red (hℓ : 3 ≤ ℓ) (hnd₀ : T₀.labels.Nodup) (hnd₁ : T₁.labels.Nodup)
    (hMM : ∀ S, M S → ∀ y ∈ S, ∀ z ∈ S,
      edist T₀ (uaddr T₀ y) (uaddr T₀ z) = edist T₁ (uaddr T₁ y) (uaddr T₁ z))
    {f g : ℝ} (hf : 0 < f) (hg0 : 0 ≤ g) (hT₀f : ∀ w ∈ utreeEdgeLengths T₀, f ≤ w)
    (hT₀g : ∀ w ∈ utreeEdgeLengths T₀, w ≤ g) {u : List Bool} (hul : u.length % ℓ = 0)
    (hu0 : gpA ℓ M T₀ u = none) {a c : ℝ} {W : RTreeU X}
    (hW : comb a (gpA ℓ M T₀ (u ++ [false])) c (gpA ℓ M T₀ (u ++ [true])) = some W)
    {x y : X} (hx : x ∈ W.labels) (hy : y ∈ W.labels)
    (hxy : edist T₀ (uaddr T₀ x) (uaddr T₀ y) ≠ edist T₁ (uaddr T₁ x) (uaddr T₁ y))
    (hgood : croot ℓ M T₀ x ≠ croot ℓ M T₀ y → SplitDisj
      ((clLeaves ℓ M T₀ x).image (uaddr T₁)) ((clLeaves ℓ M T₀ y).image (uaddr T₁)))
    {K₀ : ℕ} (hK₀ : (g + 2 * ℓ * g) / f < K₀ + 1) :
    ∃ R : RawPanel ℓ M T₀ T₁, 0 < |edist T₀ R.y₀ R.z₀ - edist T₁ R.y₁ R.z₁| ∧
      (∃ s, R.y₀ = u ++ s ∧ s.length ≤ K₀ + 3 * ℓ + 3) ∧
      (∃ s, R.z₀ = u ++ s ∧ s.length ≤ K₀ + 3 * ℓ + 3) ∧
      PanelIn ℓ M R (clLeaves ℓ M T₀ x) (clLeaves ℓ M T₀ y) := by
  have hℓ1 : 1 ≤ ℓ := by omega
  have hT₀ : ∀ w ∈ utreeEdgeLengths T₀, 0 ≤ w := fun w hw => (hpos₀ w hw).le
  obtain ⟨bx, Wx, hWx, hxW⟩ := mem_comb_labels ℓ M hW hx
  obtain ⟨by', Wy, hWy, hyW⟩ := mem_comb_labels ℓ M hW hy
  obtain ⟨hux, hux', hxl⟩ := croot_under ℓ M hL₀ hnd₀ hℓ1 hul hu0 hWx hxW
  obtain ⟨huy, huy', hyl⟩ := croot_under ℓ M hL₀ hnd₀ hℓ1 hul hu0 hWy hyW
  obtain ⟨Cx, hCx, hxC, hshx⟩ := croot_shape ℓ M hL₀ hnd₀ hℓ x
  obtain ⟨Cy, hCy, hyC, hshy⟩ := croot_shape ℓ M hL₀ hnd₀ hℓ y
  -- matching in each cluster
  have hmat : ∀ {C : RTreeU X} {z : X}, ((∃ z', C = .leaf z' ∧ croot ℓ M T₀ z = uaddr T₀ z') ∨
      ((croot ℓ M T₀ z).length % ℓ = 0 ∧ 2 ^ ℓ - 1 ≤ cnt C ℓ ∧ M C.labels.toFinset ∧
        ∀ b, ∃ x ∈ C.labels, croot ℓ M T₀ z ++ [b] <+: uaddr T₀ x)) →
      ∀ y ∈ C.labels.toFinset, ∀ z ∈ C.labels.toFinset,
        edist T₀ (uaddr T₀ y) (uaddr T₀ z) = edist T₁ (uaddr T₁ y) (uaddr T₁ z) := by
    intro C z h
    rcases h with ⟨z', rfl, -⟩ | ⟨-, -, hm, -⟩
    · intro y hy z hz
      simp only [RTreeU.labels, RTreeU.leaves, List.map_cons, List.map_nil, List.toFinset_cons,
          List.toFinset_nil, insert_empty_eq, Finset.mem_singleton] at hy hz; rw [hy, hz,
          edist_self, edist_self]
    · exact hMM _ hm
  have hne : croot ℓ M T₀ x ≠ croot ℓ M T₀ y := by
    intro h
    rw [h, hCy] at hCx; cases hCx
    exact hxy (hmat hshy x (List.mem_toFinset.mpr hxC) y (List.mem_toFinset.mpr hyC))
  -- the two cluster roots are incomparable
  have lev : ∀ {z : X} {C : RTreeU X}, gpA ℓ M T₀ (croot ℓ M T₀ z) = some C →
      ((∃ z', C = .leaf z' ∧ croot ℓ M T₀ z = uaddr T₀ z') ∨
        ((croot ℓ M T₀ z).length % ℓ = 0 ∧ 2 ^ ℓ - 1 ≤ cnt C ℓ ∧ M C.labels.toFinset ∧
          ∀ b, ∃ x ∈ C.labels, croot ℓ M T₀ z ++ [b] <+: uaddr T₀ x)) →
      u <+: croot ℓ M T₀ z → u ≠ croot ℓ M T₀ z → (croot ℓ M T₀ z).length ≤ u.length + ℓ →
      ∀ v : List Bool, (usub T₀ v).isSome → croot ℓ M T₀ z <+: v → v.length ≤ u.length + ℓ →
        v = croot ℓ M T₀ z := by
    intro z C hC hsh hu hu' hl v hv hzv hvl
    rcases hsh with ⟨z', -, e⟩ | ⟨hlev, -⟩
    · rw [e] at hzv ⊢; exact eq_of_leaf_prefix (usub_uaddr (hL₀ z')) hzv hv
    · have h1 : u.length < (croot ℓ M T₀ z).length :=
        lt_of_le_of_ne hu.length_le fun h => hu' (hu.eq_of_length h)
      have h2 : (croot ℓ M T₀ z).length = u.length + ℓ := by
        have e1 := Nat.div_add_mod u.length ℓ
        have e2 := Nat.div_add_mod (croot ℓ M T₀ z).length ℓ
        rw [hul, add_zero] at e1; rw [hlev, add_zero] at e2
        set q := u.length / ℓ
        set q' := (croot ℓ M T₀ z).length / ℓ
        have k1 : q < q' := Nat.lt_of_mul_lt_mul_left (a := ℓ) (by rw [e1, e2]; exact h1)
        have k2 : q' ≤ q + 1 := by
          have h3 : ℓ * q' ≤ ℓ * (q + 1) := by rw [mul_add, mul_one, e1, e2]; exact hl
          exact Nat.le_of_mul_le_mul_left h3 (by omega)
        have : q' = q + 1 := by omega
        rw [← e2, this, mul_add, mul_one, ← e1]
      exact (hzv.eq_of_length (le_antisymm hzv.length_le (by omega))).symm
  obtain ⟨tcx, htcx, -⟩ := gpA_usub ℓ M hCx
  obtain ⟨tcy, htcy, -⟩ := gpA_usub ℓ M hCy
  have hinc : Incomp (croot ℓ M T₀ x) (croot ℓ M T₀ y) := by
    constructor
    · intro h
      exact hne (lev hCx hshx hux hux' hxl _ (by rw [htcy]; rfl) h hyl).symm
    · intro h
      exact hne (lev hCy hshy huy huy' hyl _ (by rw [htcx]; rfl) h hxl)
  -- the two cluster roots are within `2ℓ` edges
  have hdist : edist T₀ (croot ℓ M T₀ x) (croot ℓ M T₀ y) ≤ 2 * ℓ * g := by
    have h1 := edist_le hT₀g htcx htcy
    have h2 : gdist (croot ℓ M T₀ x) (croot ℓ M T₀ y) ≤ 2 * ℓ := by
      have t1 := gdist_triangle (croot ℓ M T₀ x) u (croot ℓ M T₀ y)
      have t2 := gdist_prefix_le hux
      have t3 := gdist_prefix_le huy
      rw [gdist_comm] at t2
      omega
    have h3 : (gdist (croot ℓ M T₀ x) (croot ℓ M T₀ y) : ℝ) ≤ 2 * ℓ := by exact_mod_cast h2
    nlinarith
  have sh : ∀ {z : X} {C : RTreeU X}, ((∃ z', C = .leaf z' ∧ croot ℓ M T₀ z = uaddr T₀ z') ∨
      ((croot ℓ M T₀ z).length % ℓ = 0 ∧ 2 ^ ℓ - 1 ≤ cnt C ℓ ∧ M C.labels.toFinset ∧
        ∀ b, ∃ x ∈ C.labels, croot ℓ M T₀ z ++ [b] <+: uaddr T₀ x)) →
      (∃ z', C = .leaf z') ∨ ((croot ℓ M T₀ z).length % ℓ = 0 ∧
        ∀ b, ∃ x ∈ C.labels, croot ℓ M T₀ z ++ [b] <+: uaddr T₀ x) := by
    intro z C h
    rcases h with ⟨z', h1, -⟩ | ⟨h1, -, -, h2⟩
    · exact Or.inl ⟨z', h1⟩
    · exact Or.inr ⟨h1, h2⟩
  obtain ⟨Px, hPx, hlx, -⟩ := clLeaves_spec ℓ M hL₀ x
  obtain ⟨Py, hPy, hly, -⟩ := clLeaves_spec ℓ M hL₀ y
  rw [hCx] at hPx; cases hPx
  rw [hCy] at hPy; cases hPy
  have hSD₀ := splitDisj_clusters ℓ M hL₀ hnd₀ hℓ1 hne
  have hSD₁ := hgood hne
  rw [hlx, hly] at hSD₀ hSD₁
  obtain ⟨R, hR, ⟨s, hs, hsl⟩, ⟨s', hs', hsl'⟩, hin⟩ := panel_of_mismatch ℓ M hpos₀ hpos₁ hL₀ hL₁ hℓ
    hnd₀ hnd₁ hf hg0 hT₀f hT₀g hCx hCy (sh hshx) (sh hshy) (hmat hshx) (hmat hshy) hSD₀ hSD₁ hinc
    hdist hxC hyC hxy hK₀
  obtain ⟨v, hv⟩ := hux
  obtain ⟨v', hv'⟩ := huy
  refine ⟨R, hR, ⟨v ++ s, by rw [hs, ← hv]; simp, ?_⟩, ⟨v' ++ s', by rw [hs', ← hv']; simp, ?_⟩,
    by rw [hlx, hly]; exact hin⟩
  · have := congrArg List.length hv; simp at this; simp; omega
  · have := congrArg List.length hv'; simp at this; simp; omega

end WantedExt.Biology.KestenStigumMaxLikelihoodWanted
