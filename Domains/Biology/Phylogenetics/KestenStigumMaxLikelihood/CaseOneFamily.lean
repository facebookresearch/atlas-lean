/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.KestenStigumMaxLikelihood.SparsifyMain

/-!
# Batteries from good red vertices

Each red vertex whose child clusters are clean carries a good panel near it; few of these panels
share a root, so sparsification turns them into a battery.
-/

@[expose] public section

namespace WantedExt.Biology.KestenStigumMaxLikelihoodWanted

open MathlibExt.Biology.Phylogenetics.BalancedMinimumEvolution

variable {X : Type*} [DecidableEq X]

omit [DecidableEq X] in
/- Distances between vertices are integer multiples of the branch-length grid. -/
theorem edist_mult {T : UTree X} {Δ : ℝ} (hΔ : ∀ w ∈ utreeEdgeLengths T, ∃ m : ℕ, w = m * Δ)
    {a b : List Bool} {ta tb : RTree X} (ha : usub T a = some ta) (hb : usub T b = some tb) :
    ∃ m : ℕ, edist T a b = m * Δ := by
  classical
  have hsub := pathE_subset_uaddrs ha hb
  have : ∀ e ∈ pathE a b, ∃ m : ℕ, uw T e = m * Δ := fun e he =>
    hΔ _ (uw_mem (List.mem_toFinset.mp (hsub he)))
  choose! m hm using this
  refine ⟨∑ e ∈ pathE a b, m e, ?_⟩
  unfold edist
  rw [Nat.cast_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl hm

omit [DecidableEq X] in
/- A nonzero difference of distances is at least the grid. -/
theorem gap_ge {T₀ T₁ : UTree X} {Δ : ℝ} (hΔ0 : 0 < Δ)
    (hΔ₀ : ∀ w ∈ utreeEdgeLengths T₀, ∃ m : ℕ, w = m * Δ)
    (hΔ₁ : ∀ w ∈ utreeEdgeLengths T₁, ∃ m : ℕ, w = m * Δ)
    {a b c d : List Bool} {ta tb tc td : RTree X} (ha : usub T₀ a = some ta)
    (hb : usub T₀ b = some tb) (hc : usub T₁ c = some tc) (hd : usub T₁ d = some td)
    (h : 0 < |edist T₀ a b - edist T₁ c d|) : Δ ≤ |edist T₀ a b - edist T₁ c d| := by
  obtain ⟨m, hm⟩ := edist_mult hΔ₀ ha hb
  obtain ⟨m', hm'⟩ := edist_mult hΔ₁ hc hd
  rw [hm, hm'] at h ⊢
  have e : (m : ℝ) * Δ - m' * Δ = ((m : ℤ) - m' : ℤ) * Δ := by push_cast; ring
  rw [e, abs_mul, abs_of_pos hΔ0] at h ⊢
  have hk : ((m : ℤ) - m' : ℤ) ≠ 0 := by
    intro h0; rw [h0] at h; simp at h
  have h2 : (1 : ℝ) ≤ |(((m : ℤ) - m' : ℤ) : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hk
  nlinarith

theorem pathE_child_eq {c : List Bool} (hc : c ≠ []) (b : Bool) :
    pathE c (c ++ [b]) = {c ++ [b]} := by
  have h1 := mem_pathE_child c b hc
  have h2 := gdist_child c b
  unfold gdist at h2
  exact (Finset.card_le_one_iff_subset_singleton.mp h2).elim fun x hx => by
    have := hx h1
    rw [Finset.mem_singleton] at this
    rw [this] at hx ⊢
    exact Finset.Subset.antisymm hx (Finset.singleton_subset_iff.mpr (this ▸ h1))

variable (ℓ : ℕ) (M : Finset X → Prop) [DecidablePred M] {T₀ T₁ : UTree X}

/- Clean clusters have split-disjoint images in `T#`. -/
theorem splitDisj_of_clean {c c' : List Bool} (hcl : Clean ℓ M T₀ T₁ c) (hc' : c' ∈ CR ℓ M T₀)
    (hne : c' ≠ c) :
    SplitDisj ((Scl ℓ M T₀ c).image (uaddr T₁)) ((Scl ℓ M T₀ c').image (uaddr T₁)) := by
  intro e x hx x' hx' z hz z' hz'
  by_contra h
  simp only [not_or] at h
  obtain ⟨h1, h2⟩ := h
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨a', ha', rfl⟩ := Finset.mem_image.mp hx'
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hz
  obtain ⟨b', hb', rfl⟩ := Finset.mem_image.mp hz'
  have sep : ∀ {S : Finset X} {a a' : X}, a ∈ S → a' ∈ S →
      ¬(e ∈ ancE (uaddr T₁ a) ↔ e ∈ ancE (uaddr T₁ a')) → Sep₁ T₁ e S := by
    intro S a a' ha ha' h
    by_cases k : e ∈ ancE (uaddr T₁ a)
    · exact ⟨a, ha, a', ha', k, fun k' => h ⟨fun _ => k', fun _ => k⟩⟩
    · exact ⟨a', ha', a, ha, by by_contra k'; exact h ⟨fun k'' => absurd k'' k,
        fun k'' => absurd k'' k'⟩, k⟩
  exact hcl e (sep ha ha' h1) c' hc' hne (sep hb hb' h2)

omit [DecidablePred M] in
theorem sep_of_not_iff {T : UTree X} {e : List Bool} {S : Finset X} {a a' : X} (ha : a ∈ S)
    (ha' : a' ∈ S) (h : ¬(e ∈ ancE (uaddr T a) ↔ e ∈ ancE (uaddr T a'))) : Sep₁ T e S := by
  by_cases k : e ∈ ancE (uaddr T a)
  · exact ⟨a, ha, a', ha', k, fun k' => h ⟨fun _ => k', fun _ => k⟩⟩
  · exact ⟨a', ha', a, ha, by by_contra k'; exact h ⟨fun k'' => absurd k'' k,
      fun k'' => absurd k'' k'⟩, k⟩

omit [DecidablePred M] in
theorem cand_distinct {a1 a2 w : X} {v : List Bool} (h1 : v ++ [false] <+: uaddr T₀ a1)
    (h2 : v ++ [true] <+: uaddr T₀ a2) (hw : ¬v <+: uaddr T₀ w) :
    a1 ≠ a2 ∧ a1 ≠ w ∧ a2 ≠ w := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · subst h; have := prefix_singleton_eq h1 h2; simp at this
  · subst h; exact hw ((List.prefix_append _ _).trans h1)
  · subst h; exact hw ((List.prefix_append _ _).trans h2)

variable (hL₀ : ∀ x : X, x ∈ T₀.labels) (hL₁ : ∀ x : X, x ∈ T₁.labels)

include hL₁ in
omit [DecidablePred M] in
/- The image of a branching candidate is no leaf, and its edges each separate two of the three
leaves. -/
theorem cand_branch_sep {S : Finset X} {a1 a2 w : X} (ha1 : a1 ∈ S) (ha2 : a2 ∈ S) (hw : w ∈ S)
    (hd : a1 ≠ a2 ∧ a1 ≠ w ∧ a2 ≠ w) {x : List Bool}
    (hx : x = med (uaddr T₁ a1) (uaddr T₁ a2) (uaddr T₁ w)) {tx : RTree X}
    (htx : usub T₁ x = some tx) :
    (∀ z, tx ≠ .leaf z) ∧ ∀ (m' : List Bool) (tm : RTree X), usub T₁ m' = some tm →
      ∀ f, pathE x m' = {f} → Sep₁ T₁ f S := by
  have i12 : uaddr T₁ a1 ≠ uaddr T₁ a2 := fun h => hd.1 (uaddr_inj (hL₁ _) (hL₁ _) h)
  have i13 : uaddr T₁ a1 ≠ uaddr T₁ w := fun h => hd.2.1 (uaddr_inj (hL₁ _) (hL₁ _) h)
  have i23 : uaddr T₁ a2 ≠ uaddr T₁ w := fun h => hd.2.2 (uaddr_inj (hL₁ _) (hL₁ _) h)
  subst hx
  refine ⟨fun z hz => ?_, fun m' tm hm' f hf => ?_⟩
  · subst hz
    exact med_not_leaf (usub_uaddr (hL₁ a1)) (usub_uaddr (hL₁ a2)) (usub_uaddr (hL₁ w)) i12 i13
      i23 htx
  · rcases med_edge_sep (usub_uaddr (hL₁ a1)) (usub_uaddr (hL₁ a2)) (usub_uaddr (hL₁ w)) i12 i13
      i23 htx hm' hf with k | k | k
    · exact sep_of_not_iff ha1 ha2 k
    · exact sep_of_not_iff ha1 hw k
    · exact sep_of_not_iff ha2 hw k

include hL₀ hL₁ in
/- **Images of candidates of a clean cluster are not images of candidates of another
cluster.** -/
theorem cand_clean_unique {c c' : List Bool} (hcl : Clean ℓ M T₀ T₁ c) (hc' : c' ∈ CR ℓ M T₀)
    (hne : c' ≠ c) {v v' x : List Bool} (h : Cand T₀ T₁ (Scl ℓ M T₀ c) v x)
    (h' : Cand T₀ T₁ (Scl ℓ M T₀ c') v' x) : False := by
  have sclc : ∀ {c a}, a ∈ Scl ℓ M T₀ c → croot ℓ M T₀ a = c := fun ha =>
    (Finset.mem_filter.mp ha).2
  obtain ⟨tx, htx⟩ := Option.isSome_iff_exists.mp (h.valid hL₀ hL₁).2
  rcases h with ⟨a, ha, rfl, rfl⟩ | ⟨a1, ha1, a2, ha2, w, hw, h1, h2, h3, hx⟩ <;>
    rcases h' with ⟨a', ha', -, hx'⟩ | ⟨b1, hb1, b2, hb2, w', hw', k1, k2, k3, hx'⟩
  · have := uaddr_inj (hL₁ _) (hL₁ _) hx'
    subst this
    exact hne ((sclc ha').symm.trans (sclc ha))
  · have := (cand_branch_sep hL₁ hb1 hb2 hw' (cand_distinct k1 k2 k3) hx' htx).1 a
    exact this (by rw [usub_uaddr (hL₁ a)] at htx; exact (Option.some.inj htx).symm)
  · subst hx'
    exact (cand_branch_sep hL₁ ha1 ha2 hw (cand_distinct h1 h2 h3) hx htx).1 a'
      (by rw [usub_uaddr (hL₁ a')] at htx; exact (Option.some.inj htx).symm)
  · obtain ⟨nl, sepc⟩ := cand_branch_sep hL₁ ha1 ha2 hw (cand_distinct h1 h2 h3) hx htx
    obtain ⟨-, sepc'⟩ := cand_branch_sep hL₁ hb1 hb2 hw' (cand_distinct k1 k2 k3) hx' htx
    rcases tx with z | ⟨p, l, q, r⟩
    · exact nl z rfl
    · have hx0 : x ≠ [] := by rintro rfl; simp [usub] at htx
      have hm' : usub T₁ (x ++ [false]) = some l := by
        rw [usub_append hx0, htx]; simp [rsub]
      have hf := pathE_child_eq hx0 false
      exact hcl _ (sepc _ l hm' _ hf) c' hc' hne (sepc' _ l hm' _ hf)

theorem usub_of_testTree {T : UTree X} {y : List Bool} {S : Finset X} {R : RTreeU X}
    (h : testTree T y S = some R) : ∃ t, usub T y = some t := by
  unfold testTree at h
  rcases hu : usub T y with _ | t
  · rw [hu] at h; simp at h
  · exact ⟨t, rfl⟩

variable (hpos₀ : ∀ w ∈ utreeEdgeLengths T₀, 0 < w) (hpos₁ : ∀ w ∈ utreeEdgeLengths T₁, 0 < w)
  (hnd₀ : T₀.labels.Nodup) (hnd₁ : T₁.labels.Nodup)
  (hMM : ∀ S, M S → ∀ y ∈ S, ∀ z ∈ S,
    edist T₀ (uaddr T₀ y) (uaddr T₀ z) = edist T₁ (uaddr T₁ y) (uaddr T₁ z))
  (hMM' : ∀ S : Finset X, (∀ y ∈ S, ∀ z ∈ S,
    edist T₀ (uaddr T₀ y) (uaddr T₀ z) = edist T₁ (uaddr T₁ y) (uaddr T₁ z)) → M S)
  {f g : ℝ} (hf : 0 < f) (hfg₀ : ∀ w ∈ utreeEdgeLengths T₀, f ≤ w ∧ w ≤ g)
  (hfg₁ : ∀ w ∈ utreeEdgeLengths T₁, f ≤ w ∧ w ≤ g)
  {Δ : ℝ} (hΔ0 : 0 < Δ) (hΔ₀ : ∀ w ∈ utreeEdgeLengths T₀, ∃ m : ℕ, w = m * Δ)
  (hΔ₁ : ∀ w ∈ utreeEdgeLengths T₁, ∃ m : ℕ, w = m * Δ)

include hpos₀ hpos₁ hL₀ hL₁ hnd₀ hnd₁ hMM hMM' hf hfg₀ hΔ0 hΔ₀ hΔ₁ in
/- **A good panel at a good red vertex.** -/
theorem exists_panel (hℓ : 3 ≤ ℓ) {K₀ Γ : ℕ} (hK₀ : (g + 2 * ℓ * g) / f < K₀ + 1)
    (hΓ : 2 * (K₀ + 3 * ℓ + 3) < Γ) {u : List Bool} (hu : u ∈ RedSet ℓ M T₀)
    (hgr : GoodRed ℓ M T₀ T₁ u) :
    ∃ P : GoodPanel ℓ M T₀ T₁ Γ Δ, (∃ s, P.y₀ = u ++ s ∧ s.length ≤ K₀ + 3 * ℓ + 3) ∧
      (∃ s, P.z₀ = u ++ s ∧ s.length ≤ K₀ + 3 * ℓ + 3) ∧
      (∃ c ∈ CR ℓ M T₀, Clean ℓ M T₀ T₁ c ∧ Cand T₀ T₁ (Scl ℓ M T₀ c) P.y₀ P.y₁) ∧
      (∃ c ∈ CR ℓ M T₀, Clean ℓ M T₀ T₁ c ∧ Cand T₀ T₁ (Scl ℓ M T₀ c) P.z₀ P.z₁) := by
  classical
  have hℓ1 : 1 ≤ ℓ := by omega
  obtain ⟨hul, hu0, a, c, W, hW, -, hnM⟩ := redSet_props ℓ M hℓ1 hu
  obtain ⟨x, hx, y, hy, hxy⟩ : ∃ x ∈ W.labels, ∃ y ∈ W.labels,
      edist T₀ (uaddr T₀ x) (uaddr T₀ y) ≠ edist T₁ (uaddr T₁ x) (uaddr T₁ y) := by
    by_contra h
    push Not at h
    exact hnM (hMM' _ fun x hx y hy => h x (List.mem_toFinset.mp hx) y (List.mem_toFinset.mp hy))
  have hcx := hgr a c W hW x hx
  have hcy := hgr a c W hW y hy
  have mCR : ∀ z : X, croot ℓ M T₀ z ∈ CR ℓ M T₀ := fun z =>
    Finset.mem_image.mpr ⟨z, List.mem_toFinset.mpr (hL₀ z), rfl⟩
  have hgood : croot ℓ M T₀ x ≠ croot ℓ M T₀ y → SplitDisj
      ((clLeaves ℓ M T₀ x).image (uaddr T₁)) ((clLeaves ℓ M T₀ y).image (uaddr T₁)) := by
    intro hne
    rw [← scl_croot ℓ M hL₀ hnd₀ hℓ1, ← scl_croot ℓ M hL₀ hnd₀ hℓ1]
    exact splitDisj_of_clean ℓ M hcx (mCR y) (Ne.symm hne)
  obtain ⟨R, hR, ⟨s, hs, hsl⟩, ⟨s', hs', hsl'⟩, hin⟩ := panel_at_red ℓ M hpos₀ hpos₁ hL₀ hL₁ hℓ hnd₀
    hnd₁ hMM hf (by have := hfg₀ T₀.len List.mem_cons_self; linarith)
    (fun w hw => (hfg₀ w hw).1) (fun w hw => (hfg₀ w hw).2) hul hu0 hW hx hy hxy hgood hK₀
  rw [← scl_croot ℓ M hL₀ hnd₀ hℓ1, ← scl_croot ℓ M hL₀ hnd₀ hℓ1] at hin
  obtain ⟨cY, cZ, sY, sZ⟩ := hin
  have clean : ∀ {z : X} {S : Finset X}, Clean ℓ M T₀ T₁ (croot ℓ M T₀ z) →
      S ⊆ Scl ℓ M T₀ (croot ℓ M T₀ z) → CleanPiece ℓ M T₀ T₁ S := by
    intro z S hcl hS
    exact ⟨_, mCR z, hS, fun e he c' hc' hne => hcl e (he.mono hS) c' hc' hne⟩
  obtain ⟨⟨RY', hRY', -, -⟩, ⟨RZ', hRZ', -, -⟩, -⟩ := R.pair₀
  obtain ⟨⟨RY₁, hRY₁, -⟩, ⟨RZ₁, hRZ₁, -⟩, -⟩ := R.pair₁
  obtain ⟨t1, ht1⟩ := usub_of_testTree hRY'
  obtain ⟨t2, ht2⟩ := usub_of_testTree hRZ'
  obtain ⟨t3, ht3⟩ := usub_of_testTree hRY₁
  obtain ⟨t4, ht4⟩ := usub_of_testTree hRZ₁
  refine ⟨{ R with
    gap := gap_ge hΔ0 hΔ₀ hΔ₁ ht1 ht2 ht3 ht4 hR
    prox := Or.inl ?_
    cleanY := clean hcx fun z hz => sY z (List.mem_toFinset.mp hz)
    cleanZ := clean hcy fun z hz => sZ z (List.mem_toFinset.mp hz) },
    ⟨s, hs, hsl⟩, ⟨s', hs', hsl'⟩, ⟨_, mCR x, hcx, cY⟩, ⟨_, mCR y, hcy, cZ⟩⟩
  have t1' := gdist_triangle R.y₀ u R.z₀
  have t2' := gdist_prefix_le (show u <+: R.y₀ from hs ▸ List.prefix_append u s)
  have t3' := gdist_prefix_le (show u <+: R.z₀ from hs' ▸ List.prefix_append u s')
  rw [gdist_comm R.y₀ u] at t1'
  have := congrArg List.length hs
  have := congrArg List.length hs'
  simp only [List.length_append] at *
  omega

/- Vertices with a given vertex at most `L` levels below them. -/
theorem card_prefixes_le {ι : Type*} (F : Finset ι) (φ : ι → List Bool) (hφ : Set.InjOn φ F)
    (v : List Bool) (L : ℕ) (h : ∀ i ∈ F, ∃ s, v = φ i ++ s ∧ s.length ≤ L) : F.card ≤ L + 1 := by
  classical
  have hsub : F.image φ ⊆ (Finset.range (L + 1)).image fun j => v.take (v.length - j) := by
    intro w hw
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨s, hs, hsl⟩ := h i hi
    refine Finset.mem_image.mpr ⟨s.length, Finset.mem_range.mpr (by omega), ?_⟩
    rw [hs]; simp
  rw [← Finset.card_image_of_injOn hφ]
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))

open scoped Classical in
include hpos₀ hpos₁ hL₀ hL₁ hnd₀ hnd₁ hMM hMM' hf hfg₀ hfg₁ hΔ0 hΔ₀ hΔ₁ in
/- **Case I** (the many-R case of the source's proof of Proposition 3, §5.5): the good red
vertices give a battery of comparable size. -/
theorem caseOne_battery (hℓ : 4 ≤ ℓ) {K₀ Γ γt D : ℕ} (hK₀ : (g + 2 * ℓ * g) / f < K₀ + 1)
    (hΓ : 2 * (K₀ + 3 * ℓ + 3) < Γ) (hD1 : 2 * γt + 4 * ℓ + 6 ≤ D)
    (hD2 : g * ℓ < f * (D - γt - 2 : ℕ)) (hD3 : f * (2 * (γt + 2) : ℕ) + 4 * ℓ * g < f * D) :
    ∃ I, Nonempty (Battery T₀ T₁ ℓ 5 Γ γt Δ I) ∧
      ((RedSet ℓ M T₀).filter fun u => GoodRed ℓ M T₀ T₁ u).card ≤
        4 * ((D + 2) * 2 ^ (D + 2)) * (K₀ + 3 * ℓ + 3 + 1) * I := by
  classical
  set GR := (RedSet ℓ M T₀).filter fun u => GoodRed ℓ M T₀ T₁ u
  set L := K₀ + 3 * ℓ + 3
  have ex : ∀ u : {u // u ∈ GR}, ∃ P : GoodPanel ℓ M T₀ T₁ Γ Δ,
      (∃ s, P.y₀ = u.1 ++ s ∧ s.length ≤ L) ∧ (∃ s, P.z₀ = u.1 ++ s ∧ s.length ≤ L) ∧
      (∃ c ∈ CR ℓ M T₀, Clean ℓ M T₀ T₁ c ∧ Cand T₀ T₁ (Scl ℓ M T₀ c) P.y₀ P.y₁) ∧
      (∃ c ∈ CR ℓ M T₀, Clean ℓ M T₀ T₁ c ∧ Cand T₀ T₁ (Scl ℓ M T₀ c) P.z₀ P.z₁) := fun u =>
    exists_panel ℓ M hL₀ hL₁ hpos₀ hpos₁ hnd₀ hnd₁ hMM hMM' hf hfg₀ hΔ0 hΔ₀ hΔ₁ (by omega)
      hK₀ hΓ (Finset.mem_filter.mp u.2).1 (Finset.mem_filter.mp u.2).2
  choose P hPy hPz hcy hcz using ex
  have inj : Set.InjOn (fun u : {u // u ∈ GR} => u.1) ↑(Finset.univ : Finset {u // u ∈ GR}) :=
    fun a _ b _ h => Subtype.ext h
  -- few panels at a vertex of `T⁰`
  have hm₀ : ∀ x, (Finset.univ.filter fun u => x ∈ (P u).roots₀).card ≤ L + 1 := by
    intro x
    refine card_prefixes_le _ (fun u => u.1) (inj.mono (by simp)) x L fun u hu => ?_
    simp only [Finset.mem_filter, GoodPanel.roots₀, Finset.mem_insert,
      Finset.mem_singleton] at hu
    rcases hu.2 with rfl | rfl
    · exact hPy u
    · exact hPz u
  -- few panels at a vertex of `T#`: their roots of `T⁰` there coincide
  have hm₁ : ∀ x, (Finset.univ.filter fun u => x ∈ (P u).roots₁).card ≤ L + 1 := by
    intro x
    have corr : ∀ u, x ∈ (P u).roots₁ → ∃ v c, c ∈ CR ℓ M T₀ ∧ Clean ℓ M T₀ T₁ c ∧
        Cand T₀ T₁ (Scl ℓ M T₀ c) v x ∧ ∃ s, v = u.1 ++ s ∧ s.length ≤ L := by
      intro u hu
      simp only [GoodPanel.roots₁, Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl
      · obtain ⟨c, hc, hcl, hC⟩ := hcy u
        exact ⟨_, c, hc, hcl, hC, hPy u⟩
      · obtain ⟨c, hc, hcl, hC⟩ := hcz u
        exact ⟨_, c, hc, hcl, hC, hPz u⟩
    rcases (Finset.univ.filter fun u => x ∈ (P u).roots₁).eq_empty_or_nonempty with h | ⟨u₀, hu₀⟩
    · rw [h]; simp
    · obtain ⟨v₀, c₀, hc₀, hcl₀, hC₀, -⟩ := corr u₀ (Finset.mem_filter.mp hu₀).2
      refine card_prefixes_le _ (fun u => u.1) (inj.mono (by simp)) v₀ L fun u hu => ?_
      obtain ⟨v, c, hc, hcl, hC, s, hs, hsl⟩ := corr u (Finset.mem_filter.mp hu).2
      have hcc : c = c₀ := by
        by_contra hne
        exact cand_clean_unique ℓ M hL₀ hL₁ hcl₀ hc hne hC₀ hC
      subst hcc
      obtain ⟨z, -, rfl⟩ := Finset.mem_image.mp hc
      have hM := scl_match ℓ M (T₁ := T₁) hL₀ hnd₀ (by omega) hMM z
      have e := Cand.vdist hpos₀ hpos₁ hL₀ hL₁ hM hC₀ hC
      rw [edist_self] at e
      obtain ⟨tv₀, htv₀⟩ := Option.isSome_iff_exists.mp (hC₀.valid hL₀ hL₁).1
      obtain ⟨tv, htv⟩ := Option.isSome_iff_exists.mp (hC.valid hL₀ hL₁).1
      have := eq_of_edist_zero hpos₀ htv₀ htv e.symm
      exact ⟨s, this.trans hs, hsl⟩
  obtain ⟨I, hB, hI⟩ := sparsify (Γ := Γ) (Δ := Δ) hℓ hpos₀ hpos₁ hL₀ hL₁ hnd₀ hnd₁ hf hfg₀
    hfg₁ hMM hD1 hD2 hD3 Finset.univ P (L + 1) hm₀ hm₁
  refine ⟨I, hB, ?_⟩
  have : (Finset.univ : Finset {u // u ∈ GR}).card = GR.card := by simp
  rw [this] at hI
  exact hI

end WantedExt.Biology.KestenStigumMaxLikelihoodWanted
