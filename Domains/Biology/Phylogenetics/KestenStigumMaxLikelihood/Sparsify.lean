/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.KestenStigumMaxLikelihood.Select

/-!
# Cleaving the test subtrees of far-apart panels

For a test subtree rooted at `y` and the roots of the other selected panels, the leaves are
removed below the `ℓ`-aligned ancestor of the vertex `γ_t + 2` levels above each root of `T⁰`
below `y`, and below the `ℓ`-aligned ancestor of the vertex of `T⁰` carrying the clade below the
vertex `γ_t + 2` levels above each root of `T#` below `y#`. When the panels are far apart, each
`ℓ`-vertex of the test subtree loses at most four completed descendants.
-/

@[expose] public section

namespace WantedExt.Biology.KestenStigumMaxLikelihoodWanted

open MathlibExt.Biology.Phylogenetics.BalancedMinimumEvolution

variable {X : Type*} [DecidableEq X]

section cuts

variable (ℓ γ : ℕ) (T₀ T₁ : UTree X)

/- The ancestor of `w` at a multiple of `ℓ` levels below `y`. -/
def algn (y w : List Bool) : List Bool := w.take (y.length + (w.length - y.length) / ℓ * ℓ)

/- The vertex `γ + 2` levels above `r`. -/
def tip (r : List Bool) : List Bool := r.take (r.length - (γ + 2))

/- The leaves of `S` below the vertex `γ + 2` levels above `r` in `T#`. -/
def clade₁ (S : Finset X) (r : List Bool) : Finset X :=
  S.filter fun a => tip γ r <+: uaddr T₁ a

/- Their deepest common ancestor in `T⁰`. -/
noncomputable def pull (S : Finset X) (r : List Bool) : List Bool :=
  lcpL ((clade₁ γ T₁ S r).toList.map (uaddr T₀))

/- The positions where the test subtree at `y` is cleaved, for roots `R₀` of `T⁰` and `R₁` of
`T#`. -/
noncomputable def cuts (y y₁ : List Bool) (S : Finset X) (R₀ R₁ : Finset (List Bool)) :
    Finset (List Bool) :=
  (R₀.filter fun r => y <+: r ∧ y.length + ℓ ≤ (tip γ r).length).image
      (fun r => algn ℓ y (tip γ r)) ∪
    (R₁.filter fun r => y₁ <+: tip γ r ∧ y₁ ≠ tip γ r ∧ (clade₁ γ T₁ S r).Nonempty ∧
      y <+: pull γ T₀ T₁ S r ∧ y.length + ℓ ≤ (pull γ T₀ T₁ S r).length).image
        (fun r => algn ℓ y (pull γ T₀ T₁ S r))

/- The leaves kept after cleaving. -/
noncomputable def keep (y y₁ : List Bool) (S : Finset X) (R₀ R₁ : Finset (List Bool)) : Finset X :=
  S.filter fun a => ∀ c ∈ cuts ℓ γ T₀ T₁ y y₁ S R₀ R₁, ¬c <+: uaddr T₀ a

end cuts

theorem prefix_take_of_le {y r : List Bool} (h : y <+: r) {k : ℕ} (hk : y.length ≤ k) :
    y <+: r.take k := by
  rw [List.prefix_iff_eq_take] at h ⊢
  rw [List.take_take, min_eq_left hk]
  exact h

theorem tip_prefix (γ : ℕ) (r : List Bool) : tip γ r <+: r := List.take_prefix _ _

theorem tip_length (γ : ℕ) (r : List Bool) : (tip γ r).length = r.length - (γ + 2) := by
  simp [tip]

theorem algn_facts {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {y w : List Bool} (hyw : y <+: w) :
    algn ℓ y w <+: w ∧ y <+: algn ℓ y w ∧ w.length < (algn ℓ y w).length + ℓ ∧
      ((algn ℓ y w).length - y.length) % ℓ = 0 ∧
      (y.length + ℓ ≤ w.length → y.length + ℓ ≤ (algn ℓ y w).length) := by
  have hle := hyw.length_le
  have hd := Nat.div_mul_le_self (w.length - y.length) ℓ
  have hlen : (algn ℓ y w).length = y.length + (w.length - y.length) / ℓ * ℓ := by
    simp only [algn, List.length_take]; omega
  have hlt : w.length - y.length < (w.length - y.length) / ℓ * ℓ + ℓ := by
    have := Nat.lt_div_mul_add (a := w.length - y.length) (b := ℓ) (by omega)
    linarith
  refine ⟨List.take_prefix _ _, ?_, by omega, by rw [hlen]; simp, fun h => ?_⟩
  · rw [List.prefix_iff_eq_take.mp hyw]
    simp only [algn]
    rw [List.prefix_iff_eq_take, List.take_take]
    congr 1; simp; omega
  · rw [hlen]
    have : ℓ ≤ (w.length - y.length) / ℓ * ℓ := by
      have h1 : 1 ≤ (w.length - y.length) / ℓ := (Nat.one_le_div_iff (by omega)).mpr (by omega)
      nlinarith
    omega

variable {ℓ γ : ℕ} {T₀ T₁ : UTree X}

theorem mem_cuts (hℓ : 1 ≤ ℓ) {y y₁ : List Bool} {S : Finset X} {R₀ R₁ : Finset (List Bool)}
    {c : List Bool} (hc : c ∈ cuts ℓ γ T₀ T₁ y y₁ S R₀ R₁) :
    y <+: c ∧ (c.length - y.length) % ℓ = 0 ∧ y.length + ℓ ≤ c.length := by
  simp only [cuts, Finset.mem_union, Finset.mem_image, Finset.mem_filter] at hc
  rcases hc with ⟨r, ⟨_, hyr, hd⟩, rfl⟩ | ⟨r, ⟨_, _, _, _, hyp, hd⟩, rfl⟩
  · have hyt : y <+: tip γ r := prefix_take_of_le hyr (by rw [tip_length] at hd; omega)
    obtain ⟨-, h2, -, h4, h5⟩ := algn_facts hℓ hyt
    exact ⟨h2, h4, h5 hd⟩
  · obtain ⟨-, h2, -, h4, h5⟩ := algn_facts hℓ hyp
    exact ⟨h2, h4, h5 hd⟩

/- A kept leaf is not below the vertex `γ + 2` levels above a deep root of `T⁰` below `y`. -/
theorem keep_cover₀ (hℓ : 1 ≤ ℓ) {y y₁ : List Bool} {S : Finset X} {R₀ R₁ : Finset (List Bool)}
    {a : X} (ha : a ∈ keep ℓ γ T₀ T₁ y y₁ S R₀ R₁) {r : List Bool} (hr : r ∈ R₀) (hyr : y <+: r)
    (hd : y.length + ℓ ≤ (tip γ r).length) : ¬tip γ r <+: uaddr T₀ a := by
  intro h
  have hyt : y <+: tip γ r := prefix_take_of_le hyr (by rw [tip_length] at hd; omega)
  refine (Finset.mem_filter.mp ha).2 (algn ℓ y (tip γ r)) ?_ ((algn_facts hℓ hyt).1.trans h)
  simp only [cuts, Finset.mem_union, Finset.mem_image, Finset.mem_filter]
  exact Or.inl ⟨r, ⟨hr, hyr, hd⟩, rfl⟩

/- A kept leaf is not below the vertex `γ + 2` levels above a root of `T#` whose clade is pulled
back deep below `y`. -/
theorem keep_cover₁ {y y₁ : List Bool} {S : Finset X} {R₀ R₁ : Finset (List Bool)}
    {a : X} (ha : a ∈ keep ℓ γ T₀ T₁ y y₁ S R₀ R₁) {r : List Bool} (hr : r ∈ R₁)
    (hyt : y₁ <+: tip γ r) (hne₁ : y₁ ≠ tip γ r)
    (hyp : y <+: pull γ T₀ T₁ S r) (hd : y.length + ℓ ≤ (pull γ T₀ T₁ S r).length) :
    ¬tip γ r <+: uaddr T₁ a := by
  intro h
  have haS := (Finset.mem_filter.mp ha).1
  have hac : a ∈ clade₁ γ T₁ S r := Finset.mem_filter.mpr ⟨haS, h⟩
  have hne : (clade₁ γ T₁ S r).toList.map (uaddr T₀) ≠ [] := by
    intro h0
    have : uaddr T₀ a ∈ (clade₁ γ T₁ S r).toList.map (uaddr T₀) :=
      List.mem_map.mpr ⟨a, Finset.mem_toList.mpr hac, rfl⟩
    rw [h0] at this; simp at this
  have hpa : pull γ T₀ T₁ S r <+: uaddr T₀ a := (prefix_lcpL hne).mp (List.prefix_refl _) _
    (List.mem_map.mpr ⟨a, Finset.mem_toList.mpr hac, rfl⟩)
  by_cases hℓ : 1 ≤ ℓ
  · refine (Finset.mem_filter.mp ha).2 (algn ℓ y (pull γ T₀ T₁ S r)) ?_
      ((algn_facts hℓ hyp).1.trans hpa)
    simp only [cuts, Finset.mem_union, Finset.mem_image, Finset.mem_filter]
    exact Or.inr ⟨r, ⟨hr, hyt, hne₁, ⟨a, hac⟩, hyp, hd⟩, rfl⟩
  · have hℓ0 : ℓ = 0 := by omega
    subst hℓ0
    refine (Finset.mem_filter.mp ha).2 (algn 0 y (pull γ T₀ T₁ S r)) ?_
      ?_
    · simp only [cuts, Finset.mem_union, Finset.mem_image, Finset.mem_filter]
      exact Or.inr ⟨r, ⟨hr, hyt, hne₁, ⟨a, hac⟩, hyp, hd⟩, rfl⟩
    · exact (List.take_prefix _ _).trans hpa

/- **Counting cleaving positions in a block.** If cleaving positions coming from roots of
different groups never share a block, a block holds at most as many positions as one group has
roots. -/
theorem card_block_le {ι : Type*} (J : Finset ι) (ρ : ι → Finset (List Bool)) (m : ℕ)
    (hρ : ∀ j ∈ J, (ρ j).card ≤ m) (P : List Bool → Prop) [DecidablePred P]
    (φ : List Bool → List Bool) (B : List Bool → Prop) [DecidablePred B]
    (hsame : ∀ j ∈ J, ∀ j' ∈ J, ∀ r ∈ ρ j, ∀ r' ∈ ρ j', P r → P r' → B (φ r) → B (φ r') →
      φ r ≠ φ r' → (∃ r'' ∈ ρ j, φ r'' = φ r')) :
    ((((J.biUnion ρ).filter P).image φ).filter B).card ≤ m := by
  classical
  rcases (((J.biUnion ρ).filter P).image φ |>.filter B).eq_empty_or_nonempty with h | ⟨c₀, hc₀⟩
  · rw [h]; simp
  · simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_biUnion] at hc₀
    obtain ⟨⟨r₀, ⟨⟨j₀, hj₀, hr₀⟩, hP₀⟩, rfl⟩, hB₀⟩ := hc₀
    refine le_trans (Finset.card_le_card (t := (ρ j₀).image φ) fun c hc => ?_)
      (Finset.card_image_le.trans (hρ j₀ hj₀))
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_biUnion] at hc
    obtain ⟨⟨r, ⟨⟨j, hj, hr⟩, hP⟩, rfl⟩, hB⟩ := hc
    by_cases he : φ r₀ = φ r
    · exact Finset.mem_image.mpr ⟨r₀, hr₀, he⟩
    · obtain ⟨r'', hr'', h''⟩ := hsame j₀ hj₀ j hj r₀ hr₀ r hr hP₀ hP hB₀ hB he
      exact Finset.mem_image.mpr ⟨r'', hr'', h''⟩

theorem belowR_iff {T : UTree X} (hnd : T.labels.Nodup) {y : List Bool} (hy : y ≠ [])
    {t : RTree X} (ht : usub T y = some t) {x : X} (hx : x ∈ T.labels) (c : List Bool) :
    x ∈ belowR t c ↔ y ++ c <+: uaddr T x := by
  have hyc : y ++ c ≠ [] := by simp [hy]
  have hu : usub T (y ++ c) = rsub t c := by rw [usub_append hy, ht]; rfl
  unfold belowR
  rcases hr : rsub t c with _ | u
  · simp only [Option.elim, Finset.notMem_empty, false_iff]
    intro h
    have := usub_isSome_of_prefix h hyc (by rw [usub_uaddr hx]; rfl)
    rw [hu, hr] at this; simp at this
  · simp only [Option.elim]
    rw [← mem_ubelow_iff hnd hx hyc, ubelow_of_usub (hu.trans hr)]

/- **Cleaving one test subtree.** Removing the leaves below positions on the `ℓ`-levels of a
locally `(ℓ, 1)`-dense test subtree, at most four among the completed descendants of each
`ℓ`-vertex, leaves a locally `(ℓ, 5)`-dense test subtree. -/
theorem side_cleave (hℓ : 3 ≤ ℓ) {T : UTree X} (hnd : T.labels.Nodup) (hL : ∀ x, x ∈ T.labels)
    {y : List Bool} (hy : y ≠ []) {S : Finset X} {R : RTreeU X} (hR : testTree T y S = some R)
    (hlab : R.labels.toFinset = S) (hD : LocDense ℓ 1 R) {C : Finset (List Bool)}
    (hC : ∀ c ∈ C, y <+: c ∧ (c.length - y.length) % ℓ = 0 ∧ y.length + ℓ ≤ c.length)
    (hbud : ∀ q, y <+: q → (q.length - y.length) % ℓ = 0 →
      (C.filter fun c => q <+: c ∧ c.length = q.length + ℓ).card ≤ 4) :
    ∃ R', testTree T y (S.filter fun a => ∀ c ∈ C, ¬c <+: uaddr T a) = some R' ∧
      R'.labels.toFinset = S.filter (fun a => ∀ c ∈ C, ¬c <+: uaddr T a) ∧ LocDense ℓ 5 R' := by
  classical
  obtain ⟨t, ht, hpt⟩ : ∃ t, usub T y = some t ∧ prune S t = some R := by
    unfold testTree at hR
    rcases hu : usub T y with _ | t
    · rw [hu] at hR; simp at hR
    · rw [hu] at hR; exact ⟨t, rfl, hR⟩
  set K := C.image fun c => c.drop y.length
  have hdrop : ∀ c ∈ C, y ++ c.drop y.length = c := fun c hc =>
    (List.prefix_iff_eq_append.mp (hC c hc).1)
  have hndt := usub_labels_nodup hnd ht
  have hDT : DenseT ℓ 1 S ℓ t := (denseT_iff ℓ hpt).mp hD
  have hcut : ∀ c ∈ K, c.length % ℓ = ℓ % ℓ ∧ (ℓ ≤ c.length ∨ (ℓ = ℓ ∧ c = [])) := by
    intro c' hc'
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hc'
    obtain ⟨-, h2, h3⟩ := hC c hc
    simp only [List.length_drop, Nat.mod_self]
    exact ⟨h2, Or.inl (by omega)⟩
  have hbud' : ∀ p : List Bool, ((p = [] ∧ ℓ = ℓ) ∨ (p.length % ℓ = ℓ % ℓ ∧ ℓ ≤ p.length)) →
      (K.filter fun c => p <+: c ∧ c.length = p.length + ℓ).card ≤ 4 := by
    intro p hp
    have hq : ((y ++ p).length - y.length) % ℓ = 0 := by
      simp only [List.length_append, Nat.add_sub_cancel_left]
      rcases hp with ⟨rfl, -⟩ | ⟨h1, -⟩
      · simp
      · rw [h1, Nat.mod_self]
    refine le_trans ?_ (hbud (y ++ p) (List.prefix_append _ _) hq)
    rw [← Finset.card_image_of_injOn (f := fun c => y ++ c)
      (fun a _ b _ h => List.append_cancel_left h)]
    refine Finset.card_le_card fun c hc => ?_
    simp only [Finset.mem_image, Finset.mem_filter, K] at hc ⊢
    obtain ⟨c', ⟨⟨c, hcC, rfl⟩, h1, h2⟩, rfl⟩ := hc
    rw [hdrop c hcC]
    refine ⟨hcC, ?_, ?_⟩
    · rw [← hdrop c hcC]; exact (List.prefix_append_right_inj y).mpr h1
    · have := (hC c hcC).1.length_le
      simp only [List.length_drop] at h2
      simp only [List.length_append]; omega
  have hk : 1 + 4 + 1 ≤ 2 ^ ℓ := by
    have : 2 ^ 3 ≤ 2 ^ ℓ := Nat.pow_le_pow_right (by norm_num) hℓ
    norm_num at this; omega
  obtain ⟨hA, hB, -⟩ := cut_dense ℓ (by omega) hk t ℓ S K hndt (by omega) le_rfl hDT hcut hbud'
  have hK0 : [] ∉ K := by
    intro h
    obtain ⟨c, hc, he⟩ := Finset.mem_image.mp h
    have := congrArg List.length he
    have := (hC c hc).2.2
    simp at *; omega
  -- the kept leaves are the cut set of the full tree
  set S' := S.filter fun a => ∀ c ∈ C, ¬c <+: uaddr T a
  have hiff : ∀ x ∈ rtreeLeafset t, x ∈ cutS S t K ↔ x ∈ S' := by
    intro x _
    simp only [cutS, Finset.mem_filter, S', K, Finset.mem_image]
    refine and_congr_right fun _ => ⟨fun h c hc hcx => ?_, fun h c' hc' hx => ?_⟩
    · exact h _ ⟨c, hc, rfl⟩ ((belowR_iff hnd hy ht (hL x) _).mpr (by rw [hdrop c hc]; exact hcx))
    · obtain ⟨c, hc, rfl⟩ := hc'
      have := (belowR_iff hnd hy ht (hL x) _).mp hx
      rw [hdrop c hc] at this
      exact h c hc this
  have hp' : prune S' t = prune (cutS S t K) t := (prune_congr hiff).symm
  obtain ⟨R', hR'⟩ := Option.isSome_iff_exists.mp (hB rfl (by rw [hpt]; rfl) hK0)
  refine ⟨R', ?_, ?_, ?_⟩
  · unfold testTree; rw [ht]; exact hp'.trans hR'
  · rw [prune_labels (hp'.trans hR')]
    ext x
    simp only [Finset.mem_inter, and_iff_left_iff_imp]
    intro hx
    have hxS : x ∈ S := (Finset.mem_filter.mp hx).1
    rw [← hlab, prune_labels hpt] at hxS
    exact (Finset.mem_inter.mp hxS).2
  · exact (denseT_iff ℓ hR').mpr hA

/- A locally `(ℓ, 5)`-dense test subtree is a single leaf or has leaves below both children of
its root. -/
theorem two_sides (hℓ : 4 ≤ ℓ) {T : UTree X} (hnd : T.labels.Nodup) (hL : ∀ x, x ∈ T.labels)
    {y : List Bool} (hy : y ≠ []) {S : Finset X} {R : RTreeU X} (hR : testTree T y S = some R)
    (hD : LocDense ℓ 5 R) :
    (∃ x, usub T y = some (.leaf x)) ∨ ∀ b : Bool, ∃ a ∈ S, y ++ [b] <+: uaddr T a := by
  classical
  obtain ⟨t, ht, hpt⟩ : ∃ t, usub T y = some t ∧ prune S t = some R := by
    unfold testTree at hR
    rcases hu : usub T y with _ | t
    · rw [hu] at hR; simp at hR
    · rw [hu] at hR; exact ⟨t, rfl, hR⟩
  rcases t with x | ⟨a, l, b, r⟩
  · exact Or.inl ⟨x, ht⟩
  · right
    have big : 2 ^ (ℓ - 1) + 5 < 2 ^ ℓ := by
      have e : 2 ^ ℓ = 2 * 2 ^ (ℓ - 1) := by
        rw [← pow_succ']; congr 1; omega
      have : 2 ^ 3 ≤ 2 ^ (ℓ - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      norm_num at this; omega
    have both : (prune S l).isSome ∧ (prune S r).isSome := by
      simp only [prune] at hpt
      rcases hl : prune S l with _ | L <;> rcases hr : prune S r with _ | R' <;>
        rw [hl, hr] at hpt <;> simp only [reduceCtorEq, Option.some.injEq] at hpt
      · subst hpt
        have := (show DenseOff ℓ 5 ℓ (.unary b R') from hD).1 rfl
        obtain ⟨m, rfl⟩ : ∃ m, ℓ = m + 1 := ⟨ℓ - 1, by omega⟩
        simp only [cnt] at this
        have := cnt_le_pow R' m
        simp at big; omega
      · subst hpt
        have := (show DenseOff ℓ 5 ℓ (.unary a L) from hD).1 rfl
        obtain ⟨m, rfl⟩ : ∃ m, ℓ = m + 1 := ⟨ℓ - 1, by omega⟩
        simp only [cnt] at this
        have := cnt_le_pow L m
        simp at big; omega
      · exact ⟨rfl, rfl⟩
    intro c
    have hc : usub T (y ++ [c]) = some (if c then r else l) := by
      rw [usub_append hy, ht]; cases c <;> simp [rsub]
    have hs : (prune S (if c then r else l)).isSome := by cases c <;> simp [both.1, both.2]
    obtain ⟨x, hx⟩ : (S ∩ rtreeLeafset (if c then r else l)).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro h
      rw [(prune_eq_none_iff _ _).mpr h] at hs; simp at hs
    rw [Finset.mem_inter, ← ubelow_of_usub hc, mem_ubelow_iff hnd (hL x) (by simp)] at hx
    exact ⟨x, hx.1, hx.2⟩

variable (hpos₀ : ∀ w ∈ utreeEdgeLengths T₀, 0 < w) (hpos₁ : ∀ w ∈ utreeEdgeLengths T₁, 0 < w)
  (hL₀ : ∀ x : X, x ∈ T₀.labels) (hL₁ : ∀ x : X, x ∈ T₁.labels)
  (hnd₀ : T₀.labels.Nodup) (hnd₁ : T₁.labels.Nodup)

include hpos₀ hpos₁ hL₀ hL₁ hnd₀ in
/- An edge of a matched test subtree of `T#` separates two of its leaves. -/
theorem sep_of_edgesBelow (hℓ : 4 ≤ ℓ) {y₀ y₁ : List Bool} (hy₀ : y₀ ≠ []) (hy₁ : y₁ ≠ [])
    {S : Finset X} {R : RTreeU X} (hR : testTree T₀ y₀ S = some R) (hD : LocDense ℓ 5 R)
    (hS0 : ∀ a ∈ S, y₀ <+: uaddr T₀ a) (hS1 : ∀ a ∈ S, y₁ <+: uaddr T₁ a)
    (hmat : Matching T₀ T₁ y₀ y₁ S)
    {e : List Bool} (he : e ∈ edgesBelow T₁ y₁ S) : Sep₁ T₁ e S := by
  classical
  have hT₀ : ∀ w ∈ utreeEdgeLengths T₀, 0 ≤ w := fun w hw => (hpos₀ w hw).le
  have hT₁ : ∀ w ∈ utreeEdgeLengths T₁, 0 ≤ w := fun w hw => (hpos₁ w hw).le
  obtain ⟨hye, hne, x, hxS, hex⟩ := mem_edgesBelow_iff.mp he
  have hlen : y₁.length < e.length :=
    lt_of_le_of_ne hye.length_le fun h => hne (hye.eq_of_length h).symm
  have he0 : e ≠ [] := by rintro rfl; simp at hlen
  have he1 : e ≠ [false] := by
    rintro rfl
    rcases y₁ with _ | ⟨c, q⟩
    · exact hy₁ rfl
    · simp at hlen
  have hx0 : uaddr T₁ x ≠ [] := by rintro h; rw [h] at hex; exact he0 (List.prefix_nil.mp hex)
  have hexa : e ∈ ancE (uaddr T₁ x) := (mem_ancE_iff hx0).mpr ⟨hex, he0, he1⟩
  by_contra hsep
  have hall : ∀ a ∈ S, e <+: uaddr T₁ a := by
    intro a ha
    by_contra hna
    exact hsep ⟨x, hxS, a, ha, hexa, fun h => hna ((mem_ancE_iff (by
      rintro h'; rw [h'] at h; simp [ancE] at h)).mp h).1⟩
  -- the edge has positive length
  have hvy : ∃ t, usub T₁ y₁ = some t := Option.isSome_iff_exists.mp
    (usub_isSome_of_prefix (hS1 x hxS) hy₁ (by rw [usub_uaddr (hL₁ x)]; rfl))
  have hve : ∃ t, usub T₁ e = some t := Option.isSome_iff_exists.mp
    (usub_isSome_of_prefix hex he0 (by rw [usub_uaddr (hL₁ x)]; rfl))
  obtain ⟨ty, hty⟩ := hvy
  obtain ⟨te, hte⟩ := hve
  have hpos : 0 < edist T₁ y₁ e := by
    have h0 : 0 ≤ edist T₁ y₁ e := Finset.sum_nonneg fun f _ => uw_nonneg hT₁ f
    rcases h0.lt_or_eq with h | h
    · exact h
    · exact absurd (eq_of_edist_zero hpos₁ hty hte h.symm).symm hne
  rcases two_sides hℓ hnd₀ hL₀ hy₀ hR hD with ⟨x₀, hx₀⟩ | hboth
  · -- a single leaf: its image is the root of the subtree of `T#`
    have h1 : uaddr T₀ x = y₀ := eq_of_leaf_prefix hx₀ (hS0 x hxS) (by rw [usub_uaddr (hL₀ x)]; rfl)
    have h2 := hmat.2 x hxS
    rw [h1] at h2
    have h3 : edist T₀ y₀ y₀ = 0 := by simp [edist, pathE]
    rw [h3] at h2
    have := eq_of_edist_zero hpos₁ hty (usub_uaddr (hL₁ x)) h2.symm
    have := hex.length_le
    rw [← ‹y₁ = uaddr T₁ x›] at this
    omega
  · obtain ⟨a₁, ha₁, h1⟩ := hboth false
    obtain ⟨a₂, ha₂, h2⟩ := hboth true
    have g0 := gromov (T := T₀) (hS0 a₁ ha₁) (hS0 a₂ ha₂)
    have g1 := gromov (T := T₁) (hS1 a₁ ha₁) (hS1 a₂ ha₂)
    rw [hmat.2 a₁ ha₁, hmat.2 a₂ ha₂, hmat.1 a₁ ha₁ a₂ ha₂] at g0
    have r0 := rho_children (T := T₀) (List.prefix_refl y₀) h1 h2
    have h3 : edist T₀ y₀ y₀ = 0 := by simp [edist, pathE]
    have r1 := rho_below hT₁ hye (hall a₁ ha₁) (hall a₂ ha₂)
    linarith

/- **Cleaving positions from roots of `T⁰` sharing a block come from nearby roots.** -/
theorem close₀ (hℓ : 1 ≤ ℓ) {y q r r' : List Bool}
    (hyr : y <+: r) (hd : y.length + ℓ ≤ (tip γ r).length)
    (hq : q <+: algn ℓ y (tip γ r)) (hql : (algn ℓ y (tip γ r)).length = q.length + ℓ)
    (hyr' : y <+: r') (hd' : y.length + ℓ ≤ (tip γ r').length)
    (hq' : q <+: algn ℓ y (tip γ r')) (hql' : (algn ℓ y (tip γ r')).length = q.length + ℓ) :
    gdist r r' ≤ 2 * (2 * ℓ + γ + 2) := by
  have key : ∀ {r : List Bool}, y <+: r → y.length + ℓ ≤ (tip γ r).length →
      q <+: algn ℓ y (tip γ r) → (algn ℓ y (tip γ r)).length = q.length + ℓ →
      q <+: r ∧ r.length - q.length ≤ 2 * ℓ + γ + 2 := by
    intro r hyr hd hq hql
    have hyt : y <+: tip γ r := prefix_take_of_le hyr (by rw [tip_length] at hd; omega)
    obtain ⟨h1, -, h3, -, -⟩ := algn_facts hℓ hyt
    have := tip_length γ r
    exact ⟨hq.trans (h1.trans (tip_prefix γ r)), by omega⟩
  obtain ⟨k1, k2⟩ := key hyr hd hq hql
  obtain ⟨k3, k4⟩ := key hyr' hd' hq' hql'
  have := gdist_le_of_prefix k1 k3
  omega

omit [DecidableEq X] in
theorem wt_split {T : UTree X} {y t t' : List Bool} (h : y <+: t') :
    wt T (ancE t \ ancE y) = wt T ((ancE t ∩ ancE t') \ ancE y) + wt T (ancE t \ ancE t') := by
  classical
  have hy := ancE_subset_of_prefix' h
  unfold wt
  rw [← Finset.sum_union]
  · congr 1
    ext e; simp only [Finset.mem_sdiff, Finset.mem_inter, Finset.mem_union]
    constructor
    · rintro ⟨h1, h2⟩; by_cases h3 : e ∈ ancE t' <;> tauto
    · rintro (⟨⟨h1, _⟩, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨h1, h2⟩
      · exact ⟨h1, fun h' => h2 (hy h')⟩
  · rw [Finset.disjoint_left]; intro e h1 h2
    simp only [Finset.mem_sdiff, Finset.mem_inter] at h1 h2; exact h2.2 h1.1.2

omit [DecidableEq X] in
theorem edist_vert {T : UTree X} {y q v : List Bool} (h1 : y <+: q) (h2 : q <+: v) :
    edist T y v = edist T y q + edist T q v := by
  classical
  rw [edist_prefix (h1.trans h2), edist_prefix h1, edist_prefix h2]
  have hq := ancE_subset_of_prefix' h1
  have hv := ancE_subset_of_prefix' h2
  unfold wt
  rw [← Finset.sum_union]
  · congr 1
    ext e; simp only [Finset.mem_sdiff, Finset.mem_union]
    constructor
    · rintro ⟨h1, h2⟩; by_cases h3 : e ∈ ancE q
      · exact Or.inl ⟨h3, h2⟩
      · exact Or.inr ⟨h1, h3⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨hv h1, h2⟩
      · exact ⟨h1, fun h' => h2 (hq h')⟩
  · rw [Finset.disjoint_left]; intro e h1 h2
    simp only [Finset.mem_sdiff] at h1 h2; exact h2.2 h1.1

omit [DecidableEq X] in
theorem edist_eq_wt (T : UTree X) (t t' : List Bool) :
    edist T t t' = wt T (ancE t \ ancE t') + wt T (ancE t' \ ancE t) := by
  classical
  unfold edist wt pathE
  rw [symmDiff_def, ← Finset.sum_union]
  rw [Finset.disjoint_left]; intro e h1 h2
  simp only [Finset.mem_sdiff] at h1 h2; exact h2.2 h1.1

theorem eq_of_prefix_len {a b c : List Bool} (ha : a <+: c) (hb : b <+: c)
    (h : a.length = b.length) : a = b := by
  rcases prefix_or_prefix ha hb with k | k
  · exact k.eq_of_length h
  · exact (k.eq_of_length h.symm).symm

section geometry

variable (hpos₀ : ∀ w ∈ utreeEdgeLengths T₀, 0 < w) (hpos₁ : ∀ w ∈ utreeEdgeLengths T₁, 0 < w)
  (hL₀ : ∀ x : X, x ∈ T₀.labels) (hL₁ : ∀ x : X, x ∈ T₁.labels)
  {f g : ℝ} (hf : 0 < f) (hfg₀ : ∀ w ∈ utreeEdgeLengths T₀, f ≤ w ∧ w ≤ g)
  (hfg₁ : ∀ w ∈ utreeEdgeLengths T₁, f ≤ w ∧ w ≤ g)
  {S : Finset X} {y₀ y₁ : List Bool} (hy₀ : y₀ ≠ []) (hy₁ : y₁ ≠ [])
  (hS0 : ∀ a ∈ S, y₀ <+: uaddr T₀ a) (hS1 : ∀ a ∈ S, y₁ <+: uaddr T₁ a)
  (hmat : Matching T₀ T₁ y₀ y₁ S)

include hpos₀ hpos₁ hL₀ hL₁ hf hfg₀ hfg₁ hy₀ hy₁ hS0 hS1 hmat in
/- **A pulled-back clade is deep.** -/
theorem pull_deep {r : List Bool} (hyt : y₁ <+: tip γ r) (hne : y₁ ≠ tip γ r)
    (hA : (clade₁ γ T₁ S r).Nonempty) :
    y₀ <+: pull γ T₀ T₁ S r ∧
      f * ((tip γ r).length - y₁.length : ℕ) ≤ g * ((pull γ T₀ T₁ S r).length - y₀.length : ℕ) := by
  classical
  obtain ⟨-, hI3⟩ := pullback hpos₀ hpos₁ hL₀ hL₁ hy₁ hS0 hS1 hmat.1 hmat.2 hyt hne hA
  obtain ⟨a, ha⟩ := hA
  have ha' := Finset.mem_filter.mp ha
  have hne' : (clade₁ γ T₁ S r).toList.map (uaddr T₀) ≠ [] := by
    intro h0
    have : uaddr T₀ a ∈ (clade₁ γ T₁ S r).toList.map (uaddr T₀) :=
      List.mem_map.mpr ⟨a, Finset.mem_toList.mpr ha, rfl⟩
    rw [h0] at this; simp at this
  have hyv : y₀ <+: pull γ T₀ T₁ S r := (prefix_lcpL hne').mpr fun z hz => by
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hz
    exact hS0 b (Finset.mem_filter.mp (Finset.mem_toList.mp hb)).1
  have hva : pull γ T₀ T₁ S r <+: uaddr T₀ a := (prefix_lcpL hne').mp (List.prefix_refl _) _
    (List.mem_map.mpr ⟨a, Finset.mem_toList.mpr ha, rfl⟩)
  refine ⟨hyv, ?_⟩
  have hv0 : pull γ T₀ T₁ S r ≠ [] := fun h => hy₀ (List.prefix_nil.mp (h ▸ hyv))
  have ht0 : tip γ r ≠ [] := fun h => hy₁ (List.prefix_nil.mp (h ▸ hyt))
  obtain ⟨u1, hu1⟩ := Option.isSome_iff_exists.mp
    (usub_isSome_of_prefix (hS1 a ha'.1) hy₁ (by rw [usub_uaddr (hL₁ a)]; rfl))
  obtain ⟨u2, hu2⟩ := Option.isSome_iff_exists.mp
    (usub_isSome_of_prefix ha'.2 ht0 (by rw [usub_uaddr (hL₁ a)]; rfl))
  obtain ⟨u3, hu3⟩ := Option.isSome_iff_exists.mp
    (usub_isSome_of_prefix (hS0 a ha'.1) hy₀ (by rw [usub_uaddr (hL₀ a)]; rfl))
  obtain ⟨u4, hu4⟩ := Option.isSome_iff_exists.mp
    (usub_isSome_of_prefix hva hv0 (by rw [usub_uaddr (hL₀ a)]; rfl))
  have e1 := edist_ge (fun w hw => (hfg₁ w hw).1) hu1 hu2
  have e2 := edist_le (fun w hw => (hfg₀ w hw).2) hu3 hu4
  have g1 : ((tip γ r).length - y₁.length : ℕ) ≤ gdist y₁ (tip γ r) := gdist_prefix hy₁ hyt
  have g2 : gdist y₀ (pull γ T₀ T₁ S r) ≤ ((pull γ T₀ T₁ S r).length - y₀.length : ℕ) :=
    gdist_prefix_le hyv
  have hf0 : 0 ≤ f := hf.le
  have hI3' : edist T₁ y₁ (tip γ r) ≤ edist T₀ y₀ (pull γ T₀ T₁ S r) := hI3
  have hg0 : 0 ≤ g := le_trans hf0 (by
    obtain ⟨w, hw⟩ : ∃ w, w ∈ utreeEdgeLengths T₀ := ⟨T₀.len, List.mem_cons_self⟩
    exact (hfg₀ w hw).1.trans (hfg₀ w hw).2)
  have c1 : f * ((tip γ r).length - y₁.length : ℕ) ≤ f * gdist y₁ (tip γ r) :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast g1) hf0
  have c2 : g * gdist y₀ (pull γ T₀ T₁ S r) ≤ g * ((pull γ T₀ T₁ S r).length - y₀.length : ℕ) :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast g2) hg0
  linarith

include hpos₀ hpos₁ hL₀ hL₁ hf hfg₀ hfg₁ hy₀ hy₁ hS0 hS1 hmat in
/- One half of the closeness of the roots of `T#` behind two cleaving positions in a block. -/
theorem close₁_side (hℓ : 1 ≤ ℓ) {q r r' : List Bool} (hyq : y₀ <+: q)
    (hyt : y₁ <+: tip γ r) (hne : y₁ ≠ tip γ r) (hA : (clade₁ γ T₁ S r).Nonempty)
    (hq : q <+: algn ℓ y₀ (pull γ T₀ T₁ S r))
    (hql : (algn ℓ y₀ (pull γ T₀ T₁ S r)).length = q.length + ℓ)
    (hyt' : y₁ <+: tip γ r') (hne' : y₁ ≠ tip γ r') (hA' : (clade₁ γ T₁ S r').Nonempty)
    (hq' : q <+: algn ℓ y₀ (pull γ T₀ T₁ S r'))
    (hql' : (algn ℓ y₀ (pull γ T₀ T₁ S r')).length = q.length + ℓ)
    (hcc : algn ℓ y₀ (pull γ T₀ T₁ S r) ≠ algn ℓ y₀ (pull γ T₀ T₁ S r')) :
    wt T₁ (ancE (tip γ r) \ ancE (tip γ r')) ≤ 2 * ℓ * g := by
  classical
  have hT₀ : ∀ w ∈ utreeEdgeLengths T₀, 0 ≤ w := fun w hw => (hpos₀ w hw).le
  have hT₁ : ∀ w ∈ utreeEdgeLengths T₁, 0 ≤ w := fun w hw => (hpos₁ w hw).le
  obtain ⟨P2, P3⟩ := pullback hpos₀ hpos₁ hL₀ hL₁ hy₁ hS0 hS1 hmat.1 hmat.2 hyt hne hA
  obtain ⟨P2', -⟩ := pullback hpos₀ hpos₁ hL₀ hL₁ hy₁ hS0 hS1 hmat.1 hmat.2 hyt' hne' hA'
  set v := pull γ T₀ T₁ S r
  set v' := pull γ T₀ T₁ S r'
  have P2v : ∀ b ∈ S, v <+: uaddr T₀ b ↔ tip γ r <+: uaddr T₁ b := P2
  have P2v' : ∀ b ∈ S, v' <+: uaddr T₀ b ↔ tip γ r' <+: uaddr T₁ b := P2'
  have P3v : edist T₁ y₁ (tip γ r) ≤ edist T₀ y₀ v := P3
  obtain ⟨hyv, -⟩ := pull_deep (γ := γ) hpos₀ hpos₁ hL₀ hL₁ hf hfg₀ hfg₁ hy₀ hy₁ hS0 hS1 hmat
    hyt hne hA
  obtain ⟨hyv', -⟩ := pull_deep (γ := γ) hpos₀ hpos₁ hL₀ hL₁ hf hfg₀ hfg₁ hy₀ hy₁ hS0 hS1 hmat
    hyt' hne' hA'
  obtain ⟨c1, -, c3, -, -⟩ := algn_facts hℓ hyv
  obtain ⟨c1', -, -, -, -⟩ := algn_facts hℓ hyv'
  obtain ⟨a, ha⟩ := hA
  obtain ⟨a', ha'⟩ := hA'
  obtain ⟨haS, hat⟩ := Finset.mem_filter.mp ha
  obtain ⟨haS', hat'⟩ := Finset.mem_filter.mp ha'
  have hva := (P2v a haS).mpr hat
  have hva' := (P2v' a' haS').mpr hat'
  have hca := c1.trans hva
  have hca' := c1'.trans hva'
  have hnot : ¬tip γ r <+: uaddr T₁ a' := by
    intro h
    exact hcc (eq_of_prefix_len (c1.trans ((P2v a' haS').mpr h)) hca' (by rw [hql, hql']))
  -- Gromov products
  have g0 := gromov (T := T₀) (hS0 a haS) (hS0 a' haS')
  have g1 := gromov (T := T₁) (hS1 a haS) (hS1 a' haS')
  rw [hmat.2 a haS, hmat.2 a' haS', hmat.1 a haS a' haS'] at g0
  have k1 := rho_below hT₀ hyq (hq.trans hca) (hq'.trans hca')
  have hsub : (ancE (uaddr T₁ a) ∩ ancE (uaddr T₁ a')) \ ancE y₁ ⊆
      (ancE (tip γ r) ∩ ancE (tip γ r')) \ ancE y₁ := by
    intro e he
    simp only [Finset.mem_sdiff, Finset.mem_inter] at he ⊢
    obtain ⟨⟨hea, hea'⟩, hey⟩ := he
    have ha0 : uaddr T₁ a ≠ [] := by rintro h; rw [h] at hea; simp [ancE] at hea
    have ha0' : uaddr T₁ a' ≠ [] := by rintro h; rw [h] at hea'; simp [ancE] at hea'
    obtain ⟨hpa, he0, he1⟩ := (mem_ancE_iff ha0).mp hea
    obtain ⟨hpa', -, -⟩ := (mem_ancE_iff ha0').mp hea'
    have ht0 : tip γ r ≠ [] := fun h => hy₁ (List.prefix_nil.mp (h ▸ hyt))
    have ht0' : tip γ r' ≠ [] := fun h => hy₁ (List.prefix_nil.mp (h ▸ hyt'))
    refine ⟨⟨(mem_ancE_iff ht0).mpr ⟨?_, he0, he1⟩, (mem_ancE_iff ht0').mpr ⟨?_, he0, he1⟩⟩, hey⟩
    · rcases prefix_or_prefix hpa hat with k | k
      · exact k
      · exact absurd (k.trans hpa') hnot
    · have hnot' : ¬tip γ r' <+: uaddr T₁ a := by
        intro h
        exact hcc (eq_of_prefix_len hca (c1'.trans ((P2v' a haS).mpr h)) (by rw [hql, hql']))
      rcases prefix_or_prefix hpa' hat' with k | k
      · exact k
      · exact absurd (k.trans hpa) hnot'
  have k2 := wt_mono hT₁ hsub
  have k3 := wt_split (T := T₁) (t := tip γ r) hyt'
  rw [← edist_prefix hyt] at k3
  have k4 := edist_vert (T := T₀) hyq (hq.trans c1)
  -- the stretch from the block position to the pulled-back vertex is short
  have hv0 : v ≠ [] := fun h => hy₀ (List.prefix_nil.mp (h ▸ hyv))
  have hq0 : q ≠ [] := fun h => hy₀ (List.prefix_nil.mp (h ▸ hyq))
  obtain ⟨u1, hu1⟩ := Option.isSome_iff_exists.mp
    (usub_isSome_of_prefix (hq.trans hca) hq0 (by rw [usub_uaddr (hL₀ a)]; rfl))
  obtain ⟨u2, hu2⟩ := Option.isSome_iff_exists.mp
    (usub_isSome_of_prefix hva hv0 (by rw [usub_uaddr (hL₀ a)]; rfl))
  have k5 := edist_le (fun w hw => (hfg₀ w hw).2) hu1 hu2
  have k6 : gdist q v ≤ v.length - q.length := gdist_prefix_le (hq.trans c1)
  have hql2 : (algn ℓ y₀ v).length = q.length + ℓ := hql
  have c3' : v.length < (algn ℓ y₀ v).length + ℓ := c3
  have k7 : v.length - q.length ≤ 2 * ℓ := by omega
  have hg0 : 0 ≤ g := by
    have := hfg₀ T₀.len List.mem_cons_self; linarith
  have k67 : (gdist q v : ℝ) ≤ ((2 * ℓ : ℕ) : ℝ) := by exact_mod_cast k6.trans k7
  have k8 : g * gdist q v ≤ g * (2 * ℓ : ℕ) := mul_le_mul_of_nonneg_left k67 hg0
  push_cast at k8
  linarith

include hpos₀ hpos₁ hL₀ hL₁ hf hfg₀ hfg₁ hy₀ hy₁ hS0 hS1 hmat in
/- **Cleaving positions from roots of `T#` sharing a block come from nearby roots.** -/
theorem close₁ (hℓ : 1 ≤ ℓ) {q r r' : List Bool} (hyq : y₀ <+: q)
    (hyt : y₁ <+: tip γ r) (hne : y₁ ≠ tip γ r) (hA : (clade₁ γ T₁ S r).Nonempty)
    (hq : q <+: algn ℓ y₀ (pull γ T₀ T₁ S r))
    (hql : (algn ℓ y₀ (pull γ T₀ T₁ S r)).length = q.length + ℓ)
    (hyt' : y₁ <+: tip γ r') (hne' : y₁ ≠ tip γ r') (hA' : (clade₁ γ T₁ S r').Nonempty)
    (hq' : q <+: algn ℓ y₀ (pull γ T₀ T₁ S r'))
    (hql' : (algn ℓ y₀ (pull γ T₀ T₁ S r')).length = q.length + ℓ)
    (hcc : algn ℓ y₀ (pull γ T₀ T₁ S r) ≠ algn ℓ y₀ (pull γ T₀ T₁ S r')) :
    f * gdist r r' ≤ f * (2 * (γ + 2) : ℕ) + 4 * ℓ * g := by
  have s1 := close₁_side hpos₀ hpos₁ hL₀ hL₁ hf hfg₀ hfg₁ hy₀ hy₁ hS0 hS1 hmat hℓ hyq hyt hne hA
    hq hql hyt' hne' hA' hq' hql' hcc
  have s2 := close₁_side hpos₀ hpos₁ hL₀ hL₁ hf hfg₀ hfg₁ hy₀ hy₁ hS0 hS1 hmat hℓ hyq hyt' hne'
    hA' hq' hql' hyt hne hA hq hql (Ne.symm hcc)
  have he := edist_eq_wt T₁ (tip γ r) (tip γ r')
  obtain ⟨a, ha⟩ := hA
  obtain ⟨a', ha'⟩ := hA'
  have ht0 : tip γ r ≠ [] := fun h => hy₁ (List.prefix_nil.mp (h ▸ hyt))
  have ht0' : tip γ r' ≠ [] := fun h => hy₁ (List.prefix_nil.mp (h ▸ hyt'))
  obtain ⟨u1, hu1⟩ := Option.isSome_iff_exists.mp (usub_isSome_of_prefix
    (Finset.mem_filter.mp ha).2 ht0 (by rw [usub_uaddr (hL₁ a)]; rfl))
  obtain ⟨u2, hu2⟩ := Option.isSome_iff_exists.mp (usub_isSome_of_prefix
    (Finset.mem_filter.mp ha').2 ht0' (by rw [usub_uaddr (hL₁ a')]; rfl))
  have e1 := edist_ge (fun w hw => (hfg₁ w hw).1) hu1 hu2
  have t1 := gdist_triangle r (tip γ r) r'
  have t2 := gdist_triangle (tip γ r) (tip γ r') r'
  have d1 : gdist r (tip γ r) ≤ γ + 2 := by
    rw [gdist_comm]; have := gdist_prefix_le (tip_prefix γ r); rw [tip_length] at this; omega
  have d2 : gdist (tip γ r') r' ≤ γ + 2 := by
    have := gdist_prefix_le (tip_prefix γ r'); rw [tip_length] at this; omega
  have hsum : gdist r r' ≤ gdist (tip γ r) (tip γ r') + 2 * (γ + 2) := by omega
  have : (gdist r r' : ℝ) ≤ gdist (tip γ r) (tip γ r') + (2 * (γ + 2) : ℕ) := by
    exact_mod_cast hsum
  nlinarith

end geometry

end WantedExt.Biology.KestenStigumMaxLikelihoodWanted
