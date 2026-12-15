/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.KestenStigumMaxLikelihood.Pieces

/-!
# Test panels from a gap between two vertices

Two vertices `p`, `q` of matching pieces of `T⁰` whose distance differs from that of their images
in `T#` give a valid test panel with roots within `2ℓ + 1` levels below them: descending away
from the other vertex in the tree where the panel is shorter keeps the difference of root
distances at least as large, and among the candidates on the way one is good.
-/

@[expose] public section

namespace WantedExt.Biology.KestenStigumMaxLikelihoodWanted

open MathlibExt.Biology.Phylogenetics.BalancedMinimumEvolution

variable {X : Type*} [DecidableEq X] (ℓ : ℕ) (M : Finset X → Prop) [DecidablePred M]

variable {T₀ T₁ : UTree X} (hpos₀ : ∀ w ∈ utreeEdgeLengths T₀, 0 < w)
  (hpos₁ : ∀ w ∈ utreeEdgeLengths T₁, 0 < w)
  (hL₀ : ∀ x : X, x ∈ T₀.labels) (hL₁ : ∀ x : X, x ∈ T₁.labels)

omit [DecidableEq X] in
theorem locDense_leaf (℘ : ℕ) (x : X) : LocDense ℓ ℘ (.leaf x : RTreeU X) := by
  simp [LocDense, DenseOff]

include hpos₀ hpos₁ hL₀ hL₁ in
/- **A good test root below a vertex of a piece**, within `2ℓ` levels: a leaf or a green vertex
on an `ℓ`-level, good in both trees toward `SZ` and consistently rooted. -/
theorem good_root_below (hℓ : 3 ≤ ℓ) (hnd₀ : T₀.labels.Nodup) {S SZ : Finset X}
    (hM : ∀ y ∈ S, ∀ z ∈ S, edist T₀ (uaddr T₀ y) (uaddr T₀ z) = edist T₁ (uaddr T₁ y) (uaddr T₁ z))
    (hSD₀ : SplitDisj (S.image (uaddr T₀)) (SZ.image (uaddr T₀)))
    (hSD₁ : SplitDisj (S.image (uaddr T₁)) (SZ.image (uaddr T₁)))
    {w : List Bool} {W : RTreeU X} (h : gpA ℓ M T₀ w = some W) (hWS : ∀ x ∈ W.labels, x ∈ S) :
    ∃ y y₁ Y, (∃ s, y = w ++ s ∧ s.length ≤ 2 * ℓ) ∧ gpA ℓ M T₀ y = some Y ∧
      (∀ x ∈ Y.labels, x ∈ W.labels) ∧ LocDense ℓ 1 Y ∧ Cand T₀ T₁ S y y₁ ∧
      Good₀ T₀ S SZ y ∧ Good₁ T₀ T₁ S SZ y y₁ ∧ RootGood T₀ T₁ S y y₁ := by
  classical
  rcases cands_below ℓ M hℓ hnd₀ h with ⟨x, hx, s, hs, hl⟩ | ⟨F, hF5, hF⟩
  · -- a leaf
    refine ⟨uaddr T₀ x, uaddr T₁ x, .leaf x, ⟨s, hs, by omega⟩, ?_, ?_, locDense_leaf ℓ 1 x,
      Or.inl ⟨x, hWS x hx, rfl, rfl⟩, leaf_good hL₀⟩
    · simp [gpA, usub_uaddr (hL₀ x), gp]
    · intro x' hx'; simp only [RTreeU.labels, RTreeU.leaves, List.map_cons, List.map_nil,
        List.mem_cons, List.not_mem_nil, or_false] at hx'; rw [hx']; exact hx
  -- every element of `F` is a candidate
  have hcand : ∀ y ∈ F, ∃ y₁, Cand T₀ T₁ S y y₁ := by
    intro y hy
    obtain ⟨-, hyl, ⟨Y, hY, hYs⟩, hinc⟩ := hF y hy
    rcases green_branching ℓ M (by omega) hnd₀ hY hyl with ⟨x, hx, hxy⟩ | ⟨a1, ha1, a2, ha2, h1, h2⟩
    · exact ⟨uaddr T₁ x, Or.inl ⟨x, hWS x (hYs x hx), hxy.symm, rfl⟩⟩
    · obtain ⟨y', hy', hne⟩ : ∃ y' ∈ F, y' ≠ y := by
        by_contra hall; push Not at hall
        have : F ⊆ {y} := fun z hz => Finset.mem_singleton.mpr (hall z hz)
        have := Finset.card_le_card this; simp at this; omega
      obtain ⟨-, -, ⟨Y', hY', hY's⟩, -⟩ := hF y' hy'
      obtain ⟨x', hx'⟩ := List.exists_mem_of_ne_nil _ (labels_ne_nil' Y')
      have hb' := (gpA_labels_below ℓ M hnd₀ hY' hx').2
      exact ⟨_, Or.inr ⟨a1, hWS a1 (hYs a1 ha1), a2, hWS a2 (hYs a2 ha2), x',
        hWS x' (hY's x' hx'), h1, h2, not_prefix_of_incomp (hinc y' hy' hne.symm) hb', rfl⟩⟩
  let img : List Bool → List Bool := fun y => if hy : y ∈ F then (hcand y hy).choose else []
  have himg : ∀ y ∈ F, Cand T₀ T₁ S y (img y) := fun y hy => by
    simp only [img, dite_eq_left hy]; exact (hcand y hy).choose_spec
  set F' := F.image fun y => (y, img y)
  have hinj : Set.InjOn (fun y => (y, img y)) F := fun a _ b _ hab => (Prod.mk.inj hab).1
  have hcard : 5 ≤ F'.card := by rw [Finset.card_image_of_injOn hinj]; exact hF5
  have hmem : ∀ c ∈ F', c.1 ∈ F ∧ c.2 = img c.1 := fun c hc => by
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hc; exact ⟨hy, rfl⟩
  obtain ⟨c, hc, g0, g1, gr⟩ := exists_good hpos₀ hpos₁ hL₀ hL₁ hM hSD₀ hSD₁ F'
    (fun c hc => by rw [(hmem c hc).2]; exact himg _ (hmem c hc).1)
    (fun c hc c' hc' hne => (hF c.1 (hmem c hc).1).2.2.2 c'.1 (hmem c' hc').1 (fun h => hne (by
      rw [Prod.ext_iff]; exact ⟨h, by rw [(hmem c hc).2, (hmem c' hc').2, h]⟩)))
    (fun c hc => by
      obtain ⟨-, -, ⟨Y, hY, hYs⟩, -⟩ := hF c.1 (hmem c hc).1
      obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ (labels_ne_nil' Y)
      exact ⟨x, hWS x (hYs x hx), (gpA_labels_below ℓ M hnd₀ hY hx).2⟩) hcard
  obtain ⟨hcF, -⟩ := hmem c hc
  obtain ⟨hws, hyl, ⟨Y, hY, hYs⟩, -⟩ := hF c.1 hcF
  refine ⟨c.1, c.2, Y, hws, hY, hYs, ?_, by rw [(hmem c hc).2]; exact himg _ hcF, g0, g1, gr⟩
  obtain ⟨t, ht, hg⟩ : ∃ t, usub T₀ c.1 = some t ∧ gp ℓ M (offs ℓ c.1.length) t = some Y := by
    simp only [gpA] at hY
    rcases ht : usub T₀ c.1 with _ | t
    · rw [ht] at hY; simp at hY
    · rw [ht] at hY; exact ⟨t, rfl, hY⟩
  rw [(offs_eq_iff (by omega) _).mpr hyl] at hg
  exact locDense_gp hg

theorem splitDisj_comm {P Q : Finset (List Bool)} (h : SplitDisj P Q) : SplitDisj Q P :=
  fun e z hz z' hz' x hx x' hx' => (h e x hx x' hx' z hz z' hz').symm

include hpos₀ hpos₁ hL₀ hL₁ in
/- **One side of a panel**: a good test root below a child of a vertex of a piece, with its test
subtree. -/
theorem side (hℓ : 3 ≤ ℓ) (hnd₀ : T₀.labels.Nodup) {S SZ : Finset X}
    (hM : ∀ y ∈ S, ∀ z ∈ S, edist T₀ (uaddr T₀ y) (uaddr T₀ z) = edist T₁ (uaddr T₁ y) (uaddr T₁ z))
    (hSD₀ : SplitDisj (S.image (uaddr T₀)) (SZ.image (uaddr T₀)))
    (hSD₁ : SplitDisj (S.image (uaddr T₁)) (SZ.image (uaddr T₁)))
    {p : List Bool} {P : RTreeU X} (hP : gpA ℓ M T₀ p = some P) (hPS : ∀ x ∈ P.labels, x ∈ S)
    (b : Bool) (hb : ∃ x ∈ P.labels, p ++ [b] <+: uaddr T₀ x) :
    ∃ y y₁ Y, (∃ s, y = p ++ [b] ++ s ∧ s.length ≤ 2 * ℓ) ∧ gpA ℓ M T₀ y = some Y ∧
      (∀ x ∈ Y.labels, x ∈ S) ∧ LocDense ℓ 1 Y ∧ testTree T₀ y Y.labels.toFinset = some Y ∧
      (∀ x ∈ Y.labels, y <+: uaddr T₀ x) ∧ Y.labels.toFinset.Nonempty ∧ Cand T₀ T₁ S y y₁ ∧
      Good₀ T₀ S SZ y ∧ Good₁ T₀ T₁ S SZ y y₁ ∧ RootGood T₀ T₁ S y y₁ := by
  obtain ⟨x, hx, hpx⟩ := hb
  obtain ⟨Wc, hWc, -, hWcs⟩ := gpA_desc ℓ M (by omega) hnd₀ [b] hP hx hpx
  obtain ⟨y, y₁, Y, hys, hY, hYs, hD, hc, g0, g1, gr⟩ := good_root_below ℓ M hpos₀ hpos₁ hL₀ hL₁
    hℓ hnd₀ hM hSD₀ hSD₁ hWc (fun x hx => hPS x (hWcs x hx))
  obtain ⟨t, ht, hg⟩ : ∃ t, usub T₀ y = some t ∧ gp ℓ M (offs ℓ y.length) t = some Y := by
    simp only [gpA] at hY
    rcases ht : usub T₀ y with _ | t
    · rw [ht] at hY; simp at hY
    · rw [ht] at hY; exact ⟨t, rfl, hY⟩
  have hpr : prune Y.labels.toFinset t = some Y := gp_prune (ℓ := ℓ) (M := M)
      (usub_labels_nodup hnd₀ ht) hg
  refine ⟨y, y₁, Y, hys, hY, fun x hx => hPS x (hWcs x (hYs x hx)), hD, by simp [testTree, ht, hpr],
    fun x hx => (gpA_labels_below ℓ M hnd₀ hY hx).2, ?_, hc, g0, g1, gr⟩
  obtain ⟨x', hx'⟩ := List.exists_mem_of_ne_nil _ (labels_ne_nil' Y)
  exact ⟨x', List.mem_toFinset.mpr hx'⟩

omit [DecidableEq X] in
/- Distances along four vertices in order on a path. -/
theorem edist_order {T : UTree X} {y p q z : List Bool} {ty tp tq tz : RTree X}
    (hy : usub T y = some ty) (hp : usub T p = some tp) (hq : usub T q = some tq)
    (hz : usub T z = some tz) (h1 : btw y p q) (h2 : btw z q p) (hpq : p ≠ q) :
    edist T y z = edist T y p + edist T p q + edist T q z := by
  have k1 : btw y q z := btw_concat h1 (btw_symm h2) (exists_sep_of_ne hp hq hpq)
  have k2 : btw y p z := btw_trans h1 k1
  have k3 : btw p q z := by
    have := btw_trans_left h1 k1
    exact this
  rw [edist_btw hy hp hz k2, edist_btw hp hq hz k3]; ring

omit [DecidableEq X] in
theorem edist_le4 {T : UTree X} (hT : ∀ w ∈ utreeEdgeLengths T, 0 ≤ w) {y p q z : List Bool}
    {ty tp tq tz : RTree X} (hy : usub T y = some ty) (hp : usub T p = some tp)
    (hq : usub T q = some tq) (hz : usub T z = some tz) :
    edist T y z ≤ edist T y p + edist T p q + edist T q z := by
  have := edist_triangle hT hy hp hz
  have := edist_triangle hT hp hq hz
  linarith

/- A **raw panel**: test roots and leaf sets satisfying the pair requirements of a battery for
local `(ℓ, 1)`-density, with the test subtrees of `T⁰` green-pruned subtrees. -/
structure RawPanel (T₀ T₁ : UTree X) where
  y₀ : List Bool
  z₀ : List Bool
  y₁ : List Bool
  z₁ : List Bool
  RY : RTreeU X
  RZ : RTreeU X
  gY : gpA ℓ M T₀ y₀ = some RY
  gZ : gpA ℓ M T₀ z₀ = some RZ
  pair₀ : PairOK T₀ ℓ 1 y₀ z₀ RY.labels.toFinset RZ.labels.toFinset
  pair₁ : PairCoh T₁ y₁ z₁ RY.labels.toFinset RZ.labels.toFinset
  matchY : Matching T₀ T₁ y₀ y₁ RY.labels.toFinset
  matchZ : Matching T₀ T₁ z₀ z₁ RZ.labels.toFinset

/- The test roots of a raw panel are candidates for the leaf sets `S` and `SZ`, and its test
sets lie in them. -/
def PanelIn (R : RawPanel ℓ M T₀ T₁) (S SZ : Finset X) : Prop :=
  Cand T₀ T₁ S R.y₀ R.y₁ ∧ Cand T₀ T₁ SZ R.z₀ R.z₁ ∧ (∀ x ∈ R.RY.labels, x ∈ S) ∧
    ∀ x ∈ R.RZ.labels, x ∈ SZ

variable (T₀ T₁) in
/- The **shape** of a vertex of a piece: a leaf of the piece, or a vertex with leaves of its
pruned subtree below both children and a leaf of the piece outside its subtree. -/
def Shape (S : Finset X) (P : RTreeU X) (p p₁ : List Bool) : Prop :=
  (∃ x ∈ S, p = uaddr T₀ x ∧ p₁ = uaddr T₁ x ∧ P = .leaf x) ∨
    ((∀ b, ∃ x ∈ P.labels, p ++ [b] <+: uaddr T₀ x) ∧ ∃ a ∈ S, ¬p <+: uaddr T₀ a)

include hpos₀ hpos₁ hL₀ hL₁ in
/- **One side of a panel, descended from a vertex of a piece** toward a chosen child (or the
vertex itself, if it is a leaf). -/
theorem side' (hℓ : 3 ≤ ℓ) (hnd₀ : T₀.labels.Nodup) {S SZ : Finset X}
    (hM : ∀ y ∈ S, ∀ z ∈ S, edist T₀ (uaddr T₀ y) (uaddr T₀ z) = edist T₁ (uaddr T₁ y) (uaddr T₁ z))
    (hSD₀ : SplitDisj (S.image (uaddr T₀)) (SZ.image (uaddr T₀)))
    (hSD₁ : SplitDisj (S.image (uaddr T₁)) (SZ.image (uaddr T₁)))
    {p p₁ : List Bool} (hp : Cand T₀ T₁ S p p₁) {P : RTreeU X} (hP : gpA ℓ M T₀ p = some P)
    (hPS : ∀ x ∈ P.labels, x ∈ S) (hsh : Shape T₀ T₁ S P p p₁) (b : Bool) :
    ∃ y y₁ Y, ((y = p ∧ y₁ = p₁) ∨ ∃ s, y = p ++ [b] ++ s ∧ s.length ≤ 2 * ℓ) ∧
      gpA ℓ M T₀ y = some Y ∧ (∀ x ∈ Y.labels, x ∈ S ∧ y <+: uaddr T₀ x) ∧ LocDense ℓ 1 Y ∧
      testTree T₀ y Y.labels.toFinset = some Y ∧ Y.labels.toFinset.Nonempty ∧
      Cand T₀ T₁ S y y₁ ∧ Good₀ T₀ S SZ y ∧ Good₁ T₀ T₁ S SZ y y₁ ∧ RootGood T₀ T₁ S y y₁ ∧
      edist T₁ y₁ p₁ = edist T₀ y p ∧ ∀ x ∈ Y.labels, btw (uaddr T₁ x) y₁ p₁ := by
  rcases hsh with ⟨x, hx, rfl, rfl, rfl⟩ | ⟨hPb, a', ha', hpa'⟩
  · refine ⟨uaddr T₀ x, uaddr T₁ x, .leaf x, Or.inl ⟨rfl, rfl⟩, hP, fun x' hx' => ?_,
      locDense_leaf ℓ 1 x, ?_, ⟨x, by simp [RTreeU.labels, RTreeU.leaves]⟩, hp,
      (leaf_good (T₁ := T₁) (SZ := SZ) hL₀).1, (leaf_good (SZ := SZ) hL₀).2.1,
      (leaf_good (SZ := SZ) hL₀).2.2,
      by rw [edist_self, edist_self], fun x' _ => btw_right _ _⟩
    · simp only [RTreeU.labels, RTreeU.leaves, List.map_cons, List.map_nil, List.mem_cons,
        List.not_mem_nil, or_false] at hx'; subst hx'; exact ⟨hx, List.prefix_refl _⟩
    · simp [testTree, usub_uaddr (hL₀ x), prune, RTreeU.labels, RTreeU.leaves]
  · obtain ⟨y, y₁, Y, ⟨s, hys, hsl⟩, hY, hYS, hDY, hRY, hYb, hY0, hcy, gy0, gy1, gyr⟩ :=
      side ℓ M hpos₀ hpos₁ hL₀ hL₁ hℓ hnd₀ hM hSD₀ hSD₁ hP hPS b (hPb b)
    obtain ⟨x, hx⟩ := hY0
    rw [List.mem_toFinset] at hx
    have hpy : p <+: y := by rw [hys, List.append_assoc]; exact List.prefix_append _ _
    obtain ⟨-, k2⟩ := hp.dist_below hpos₀ hpos₁ hL₀ hL₁ hM hcy hpy (hYS x hx) (hYb x hx) ha' hpa'
    refine ⟨y, y₁, Y, Or.inr ⟨s, hys, hsl⟩, hY, fun x hx => ⟨hYS x hx, hYb x hx⟩, hDY, hRY,
      ⟨x, List.mem_toFinset.mpr hx⟩, hcy, gy0, gy1, gyr, k2, fun x' hx' =>
      (hp.dist_below hpos₀ hpos₁ hL₀ hL₁ hM hcy hpy (hYS x' hx') (hYb x' hx') ha' hpa').1⟩

include hpos₀ hpos₁ hL₀ hL₁ in
/- **A raw panel below two vertices with a distance gap.** Two vertices `p`, `q` of matching
pieces, each a leaf or a branching vertex, whose distance differs from that of their images give
a raw panel with roots within `2ℓ + 1` levels below them and a root-distance difference at least
as large. -/
theorem descent (hℓ : 3 ≤ ℓ) (hnd₀ : T₀.labels.Nodup) (hnd₁ : T₁.labels.Nodup) {S SZ : Finset X}
    (hM : ∀ y ∈ S, ∀ z ∈ S, edist T₀ (uaddr T₀ y) (uaddr T₀ z) = edist T₁ (uaddr T₁ y) (uaddr T₁ z))
    (hMZ : ∀ y ∈ SZ, ∀ z ∈ SZ,
      edist T₀ (uaddr T₀ y) (uaddr T₀ z) = edist T₁ (uaddr T₁ y) (uaddr T₁ z))
    (hSD₀ : SplitDisj (S.image (uaddr T₀)) (SZ.image (uaddr T₀)))
    (hSD₁ : SplitDisj (S.image (uaddr T₁)) (SZ.image (uaddr T₁)))
    {p p₁ q q₁ : List Bool} (hp : Cand T₀ T₁ S p p₁) (hq : Cand T₀ T₁ SZ q q₁)
    {P Q : RTreeU X} (hP : gpA ℓ M T₀ p = some P) (hPS : ∀ x ∈ P.labels, x ∈ S)
    (hQ : gpA ℓ M T₀ q = some Q) (hQS : ∀ x ∈ Q.labels, x ∈ SZ)
    (hshP : Shape T₀ T₁ S P p p₁) (hshQ : Shape T₀ T₁ SZ Q q q₁)
    (hG : edist T₀ p q - edist T₁ p₁ q₁ ≠ 0) :
    ∃ R : RawPanel ℓ M T₀ T₁, |edist T₀ p q - edist T₁ p₁ q₁| ≤
        |edist T₀ R.y₀ R.z₀ - edist T₁ R.y₁ R.z₁| ∧
      (∃ s, R.y₀ = p ++ s ∧ s.length ≤ 2 * ℓ + 1) ∧ (∃ s, R.z₀ = q ++ s ∧ s.length ≤ 2 * ℓ + 1) ∧
      PanelIn ℓ M R S SZ := by
  have hT₀ : ∀ w ∈ utreeEdgeLengths T₀, 0 ≤ w := fun w hw => (hpos₀ w hw).le
  have hT₁ : ∀ w ∈ utreeEdgeLengths T₁, 0 ≤ w := fun w hw => (hpos₁ w hw).le
  have hSD₀' := splitDisj_comm hSD₀
  have hSD₁' := splitDisj_comm hSD₁
  obtain ⟨tp, htp⟩ := Option.isSome_iff_exists.mp (hp.valid hL₀ hL₁).1
  obtain ⟨tq, htq⟩ := Option.isSome_iff_exists.mp (hq.valid hL₀ hL₁).1
  obtain ⟨tp1, htp1⟩ := Option.isSome_iff_exists.mp (hp.valid hL₀ hL₁).2
  obtain ⟨tq1, htq1⟩ := Option.isSome_iff_exists.mp (hq.valid hL₀ hL₁).2
  -- the two sides, from the chosen children
  have build : ∀ b c : Bool, ∃ y y₁ Y z z₁ Z,
      ((y = p ∧ y₁ = p₁) ∨ ∃ s, y = p ++ [b] ++ s ∧ s.length ≤ 2 * ℓ) ∧
      ((z = q ∧ z₁ = q₁) ∨ ∃ s, z = q ++ [c] ++ s ∧ s.length ≤ 2 * ℓ) ∧
      gpA ℓ M T₀ y = some Y ∧ gpA ℓ M T₀ z = some Z ∧ Cand T₀ T₁ S y y₁ ∧ Cand T₀ T₁ SZ z z₁ ∧
      (∀ x ∈ Y.labels, x ∈ S ∧ y <+: uaddr T₀ x) ∧ (∀ x ∈ Z.labels, x ∈ SZ ∧ z <+: uaddr T₀ x) ∧
      Y.labels.toFinset.Nonempty ∧ Z.labels.toFinset.Nonempty ∧
      PairOK T₀ ℓ 1 y z Y.labels.toFinset Z.labels.toFinset ∧
      PairCoh T₁ y₁ z₁ Y.labels.toFinset Z.labels.toFinset ∧
      Matching T₀ T₁ y y₁ Y.labels.toFinset ∧ Matching T₀ T₁ z z₁ Z.labels.toFinset ∧
      edist T₁ y₁ p₁ = edist T₀ y p ∧ edist T₁ z₁ q₁ = edist T₀ z q ∧
      (∀ x ∈ Y.labels, btw (uaddr T₁ x) y₁ p₁) ∧ (∀ x ∈ Z.labels, btw (uaddr T₁ x) z₁ q₁) := by
    intro b c
    obtain ⟨y, y₁, Y, hys, hY, hYb, hDY, hRY, hY0, hcy, gy0, gy1, gyr, dy, by'⟩ :=
      side' ℓ M hpos₀ hpos₁ hL₀ hL₁ hℓ hnd₀ hM hSD₀ hSD₁ hp hP hPS hshP b
    obtain ⟨z, z₁, Z, hzs, hZ, hZb, hDZ, hRZ, hZ0, hcz, gz0, gz1, gzr, dz, bz'⟩ :=
      side' ℓ M hpos₀ hpos₁ hL₀ hL₁ hℓ hnd₀ hMZ hSD₀' hSD₁' hq hQ hQS hshQ c
    obtain ⟨k1, k2, k3, k4, -⟩ := panel_of_good hpos₀ hpos₁ hL₀ hL₁ hnd₀ hnd₁ hM hMZ hcy hcz
      ⟨gy0, gy1, gyr⟩ ⟨gz0, gz1, gzr⟩ (fun x hx => (hYb x (List.mem_toFinset.mp hx)).1)
      (fun x hx => (hZb x (List.mem_toFinset.mp hx)).1)
      (fun x hx => (hYb x (List.mem_toFinset.mp hx)).2)
      (fun x hx => (hZb x (List.mem_toFinset.mp hx)).2) hY0 hZ0 hRY rfl hDY hRZ rfl hDZ
    exact ⟨y, y₁, Y, z, z₁, Z, hys, hzs, hY, hZ, hcy, hcz, hYb, hZb, hY0, hZ0, k1, k2, k3, k4,
      dy, dz, by', bz'⟩
  have depth : ∀ (v w : List Bool) (b : Bool),
      ((v = w ∧ True) ∨ ∃ s, v = w ++ [b] ++ s ∧ s.length ≤ 2 * ℓ) →
      ∃ s, v = w ++ s ∧ s.length ≤ 2 * ℓ + 1 := by
    rintro v w b (⟨rfl, -⟩ | ⟨s, rfl, hs⟩)
    · exact ⟨[], by simp, by simp⟩
    · exact ⟨[b] ++ s, by simp, by simp; omega⟩
  rcases lt_or_gt_of_ne hG with hneg | hpos
  · -- `T#` is longer: descend keeping the order in `T#`
    have choose : ∀ (v v₁ w₁ : List Bool) (U : Finset X), Cand T₀ T₁ U v v₁ →
        (∀ y ∈ U, ∀ z ∈ U,
          edist T₀ (uaddr T₀ y) (uaddr T₀ z) = edist T₁ (uaddr T₁ y) (uaddr T₁ z)) →
        ∃ b : Bool, ∀ a ∈ U, v ++ [b] <+: uaddr T₀ a → btw (uaddr T₁ a) v₁ w₁ := by
      intro v v₁ w₁ U hv hMU
      by_contra hall
      push Not at hall
      obtain ⟨a, ha, hva, hna⟩ := hall false
      obtain ⟨a2, ha2, hva2, hna2⟩ := hall true
      obtain ⟨tv, htv⟩ := Option.isSome_iff_exists.mp (hv.valid hL₀ hL₁).1
      obtain ⟨tv1, htv1⟩ := Option.isSome_iff_exists.mp (hv.valid hL₀ hL₁).2
      have e0 := edist_btw (usub_uaddr (hL₀ a)) htv (usub_uaddr (hL₀ a2)) (btw_children hva hva2)
      have hb : btw (uaddr T₁ a) v₁ (uaddr T₁ a2) := by
        refine btw_of_edist hpos₁ (usub_uaddr (hL₁ a)) htv1 (usub_uaddr (hL₁ a2)) ?_
        rw [edist_comm T₁ _ v₁, hv.dist_eq hpos₀ hpos₁ hL₀ hL₁ hMU ha,
          hv.dist_eq hpos₀ hpos₁ hL₀ hL₁ hMU ha2, ← hMU a ha a2 ha2, e0, edist_comm T₀ v]
      exact hna2 (btw_symm (btw_of_not_btw hb hna))
    obtain ⟨b, hb⟩ := choose p p₁ q₁ S hp hM
    obtain ⟨c, hc⟩ := choose q q₁ p₁ SZ hq hMZ
    obtain ⟨y, y₁, Y, z, z₁, Z, hys, hzs, hY, hZ, hcy, hcz, hYb, hZb, ⟨x, hx⟩, ⟨x', hx'⟩,
      k1, k2, k3, k4, dy, dz, by', bz'⟩ := build b c
    rw [List.mem_toFinset] at hx hx'
    have o1 : btw y₁ p₁ q₁ := by
      rcases hys with ⟨-, rfl⟩ | ⟨s, rfl, -⟩
      · exact btw_left _ _
      · exact btw_trans_left (by' x hx) (hb x (hYb x hx).1
          ((by simp : p ++ [b] <+: p ++ [b] ++ s).trans (hYb x hx).2))
    have o2 : btw z₁ q₁ p₁ := by
      rcases hzs with ⟨-, rfl⟩ | ⟨s, rfl, -⟩
      · exact btw_left _ _
      · exact btw_trans_left (bz' x' hx') (hc x' (hZb x' hx').1
          ((by simp : q ++ [c] <+: q ++ [c] ++ s).trans (hZb x' hx').2))
    have hpq1 : p₁ ≠ q₁ := fun h => by
      rw [h, edist_self] at hneg
      have : 0 ≤ edist T₀ p q := Finset.sum_nonneg fun e _ => uw_nonneg hT₀ e
      linarith
    obtain ⟨ty, hty⟩ := Option.isSome_iff_exists.mp (hcy.valid hL₀ hL₁).1
    obtain ⟨tz, htz⟩ := Option.isSome_iff_exists.mp (hcz.valid hL₀ hL₁).1
    obtain ⟨ty1, hty1⟩ := Option.isSome_iff_exists.mp (hcy.valid hL₀ hL₁).2
    obtain ⟨tz1, htz1⟩ := Option.isSome_iff_exists.mp (hcz.valid hL₀ hL₁).2
    have e1 := edist_order hty1 htp1 htq1 htz1 o1 o2 hpq1
    have e0 := edist_le4 hT₀ hty htp htq htz
    rw [edist_comm T₁ z₁ q₁, edist_comm T₀ z q] at dz
    refine ⟨⟨y, z, y₁, z₁, Y, Z, hY, hZ, k1, k2, k3, k4⟩, ?_,
      depth y p b (hys.imp (fun h => ⟨h.1, trivial⟩) id),
      depth z q c (hzs.imp (fun h => ⟨h.1, trivial⟩) id),
      hcy, hcz, fun x hx => (hYb x hx).1, fun x hx => (hZb x hx).1⟩
    simp only
    rw [abs_of_neg hneg, abs_of_neg (by linarith)]
    linarith
  · -- `T⁰` is longer: descend away from the other vertex in `T⁰`
    have choose : ∀ v w : List Bool, ∃ b : Bool, ¬v ++ [b] <+: w := fun v w => by
      by_cases h : v ++ [false] <+: w
      · exact ⟨true, fun h' => absurd (prefix_singleton_eq h' h) (by decide)⟩
      · exact ⟨false, h⟩
    obtain ⟨b, hb⟩ := choose p q
    obtain ⟨c, hc⟩ := choose q p
    obtain ⟨y, y₁, Y, z, z₁, Z, hys, hzs, hY, hZ, hcy, hcz, hYb, hZb, -, -,
      k1, k2, k3, k4, dy, dz, -, -⟩ := build b c
    have o1 : btw y p q := by
      rcases hys with ⟨rfl, -⟩ | ⟨s, rfl, -⟩
      · exact btw_left _ _
      · exact btw_child (by simp) hb
    have o2 : btw z q p := by
      rcases hzs with ⟨rfl, -⟩ | ⟨s, rfl, -⟩
      · exact btw_left _ _
      · exact btw_child (by simp) hc
    have hpq : p ≠ q := fun h => by
      rw [h, edist_self] at hpos
      have : 0 ≤ edist T₁ p₁ q₁ := Finset.sum_nonneg fun e _ => uw_nonneg hT₁ e
      linarith
    obtain ⟨ty, hty⟩ := Option.isSome_iff_exists.mp (hcy.valid hL₀ hL₁).1
    obtain ⟨tz, htz⟩ := Option.isSome_iff_exists.mp (hcz.valid hL₀ hL₁).1
    obtain ⟨ty1, hty1⟩ := Option.isSome_iff_exists.mp (hcy.valid hL₀ hL₁).2
    obtain ⟨tz1, htz1⟩ := Option.isSome_iff_exists.mp (hcz.valid hL₀ hL₁).2
    have e0 := edist_order hty htp htq htz o1 o2 hpq
    have e1 := edist_le4 hT₁ hty1 htp1 htq1 htz1
    rw [edist_comm T₁ z₁ q₁, edist_comm T₀ z q] at dz
    refine ⟨⟨y, z, y₁, z₁, Y, Z, hY, hZ, k1, k2, k3, k4⟩, ?_,
      depth y p b (hys.imp (fun h => ⟨h.1, trivial⟩) id),
      depth z q c (hzs.imp (fun h => ⟨h.1, trivial⟩) id),
      hcy, hcz, fun x hx => (hYb x hx).1, fun x hx => (hZb x hx).1⟩
    simp only
    rw [abs_of_pos hpos, abs_of_pos (by linarith)]
    linarith

end WantedExt.Biology.KestenStigumMaxLikelihoodWanted
