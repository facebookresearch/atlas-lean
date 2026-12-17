/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.KestenStigumMaxLikelihood.Panel

/-!
# Choosing test roots

Candidate test roots in a matching subtree of `T⁰` are its leaves and its vertices with leaves in
all three branches; the image of such a vertex in `T#` is the median of three such leaves. A
candidate is good if its subtree does not hold the way to the other subtree of the panel (in
either tree) or the root of `T#`. Among candidates with disjoint subtrees at most four are bad.
-/

@[expose] public section

namespace WantedExt.Biology.KestenStigumMaxLikelihoodWanted

open MathlibExt.Biology.Phylogenetics.BalancedMinimumEvolution

variable {X : Type*} [DecidableEq X]

omit [DecidableEq X] in
theorem usub_append {T : UTree X} {a : List Bool} (ha : a ≠ []) (s : List Bool) :
    usub T (a ++ s) = (usub T a).bind fun t => rsub t s := by
  rcases a with _ | ⟨c, p⟩
  · exact absurd rfl ha
  · cases c <;> simp only [usub, List.cons_append, rsub_append]

omit [DecidableEq X] in
theorem usub_leaf_append {T : UTree X} {a : List Bool} {x : X} (h : usub T a = some (.leaf x))
    {s : List Bool} (hs : s ≠ []) : usub T (a ++ s) = none := by
  rw [usub_append (ne_nil_of_usub h), h, Option.bind_some]
  rcases s with _ | ⟨c, s⟩
  · exact absurd rfl hs
  · rfl

omit [DecidableEq X] in
/- Distinct vertices are at positive distance. -/
theorem edist_pos {T : UTree X} (hpos : ∀ w ∈ utreeEdgeLengths T, 0 < w) {a b : List Bool}
    {ta tb : RTree X} (ha : usub T a = some ta) (hb : usub T b = some tb) (hne : a ≠ b) :
    0 < edist T a b := by
  obtain ⟨e, he⟩ := exists_sep_of_ne ha hb hne
  have hep : e ∈ pathE a b := Finset.mem_symmDiff.mpr (by by_cases h : e ∈ ancE a <;> simp_all)
  have hmem := pathE_subset_uaddrs ha hb hep
  have := hpos _ (uw_mem (List.mem_toFinset.mp hmem))
  exact lt_of_lt_of_le this (Finset.single_le_sum (fun e' _ => uw_nonneg
    (fun w hw => (hpos w hw).le) e') hep)

/- A vertex lies between a vertex below it and one not below it. -/
theorem btw_below {y a a' : List Bool} (ha : y <+: a) (ha' : ¬y <+: a') : btw a y a' := by
  intro e ⟨h1, h2⟩
  have mem : ∀ z : List Bool, e ∈ ancE z → e <+: z := fun z hz => by
    have hz0 : z ≠ [] := by rintro rfl; simp [ancE] at hz
    exact ((mem_ancE_iff hz0).mp hz).1
  by_cases hy : e ∈ ancE y
  · -- `e` is above `y`, hence above `a`
    exact h2 ⟨fun _ => ancE_subset_of_prefix' ha hy, fun _ => hy⟩
  · -- `e` is above `a` but not `y`: it is below `y`, so `a'` is below `y`
    have hea : e ∈ ancE a := by
      by_contra hn; exact h2 ⟨fun h => absurd h hy, fun h => absurd h hn⟩
    have hea' : e ∈ ancE a' := h1.mp hea
    rcases prefix_or_prefix (mem a hea) ha with h | h
    · have hy0 : y ≠ [] := by rintro rfl; exact ha' (List.nil_prefix)
      exact hy ((mem_ancE_iff hy0).mpr ⟨h, (ancE_ne hea).1, (ancE_ne hea).2⟩)
    · exact ha' (h.trans (mem a' hea'))

omit [DecidableEq X] in
theorem edist_triangle {T : UTree X} (hT : ∀ w ∈ utreeEdgeLengths T, 0 ≤ w) {a b c : List Bool}
    {ta tb tc : RTree X} (ha : usub T a = some ta) (hb : usub T b = some tb)
    (hc : usub T c = some tc) : edist T a c ≤ edist T a b + edist T b c := by
  rw [edist_eq_sum_sep ha hc, edist_eq_sum_sep ha hb, edist_eq_sum_sep hb hc,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun e he => ?_
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (sep_le _ _ _ _) (uw_nonneg hT e)

/- A vertex lies between vertices below its two children. -/
theorem btw_children {p a a' : List Bool} (h : p ++ [false] <+: a) (h' : p ++ [true] <+: a') :
    btw a p a' := by
  intro e ⟨h1, h2⟩
  have mem : ∀ z : List Bool, e ∈ ancE z → e <+: z := fun z hz => by
    have hz0 : z ≠ [] := by rintro rfl; simp [ancE] at hz
    exact ((mem_ancE_iff hz0).mp hz).1
  have hp : p <+: a := (List.prefix_append _ _).trans h
  by_cases hpe : e ∈ ancE p
  · exact h2 ⟨fun _ => ancE_subset_of_prefix' hp hpe, fun _ => hpe⟩
  · have hea : e ∈ ancE a := by
      by_contra hn; exact h2 ⟨fun h => absurd h hpe, fun h => absurd h hn⟩
    have hea' : e ∈ ancE a' := h1.mp hea
    rcases prefix_or_prefix (mem a hea) hp with k | k
    · have hp0' : p ≠ [] := by
        rintro rfl
        have := (ancE_ne hea); exact this.1 (List.prefix_nil.mp k)
      exact hpe ((mem_ancE_iff hp0').mpr ⟨k, (ancE_ne hea).1, (ancE_ne hea).2⟩)
    · -- `e` extends `p` by a bit, which must be both `false` and `true`
      obtain ⟨s, rfl⟩ := k
      rcases s with _ | ⟨c, s⟩
      · simp only [List.append_nil] at hpe hea
        have hp0 : p ≠ [] := by rintro rfl; exact (ancE_ne hea).1 rfl
        exact hpe ((mem_ancE_iff hp0).mpr ⟨List.prefix_refl _, (ancE_ne hea).1,
          (ancE_ne hea).2⟩)
      · have k0 : p ++ [c] <+: p ++ c :: s := ⟨s, by simp⟩
        have q1 := prefix_singleton_eq (k0.trans (mem a hea)) h
        have q2 := prefix_singleton_eq (k0.trans (mem a' hea')) h'
        rw [q1] at q2; exact absurd q2 (by decide)

/- A vertex lies between a vertex below one of its children and a vertex not below that
child. -/
theorem btw_child {p y q : List Bool} {b : Bool} (h : p ++ [b] <+: y) (hq : ¬p ++ [b] <+: q) :
    btw y p q := by
  intro e ⟨h1, h2⟩
  have mem : ∀ z : List Bool, e ∈ ancE z → e <+: z := fun z hz => by
    have hz0 : z ≠ [] := by rintro rfl; simp [ancE] at hz
    exact ((mem_ancE_iff hz0).mp hz).1
  have hp : p <+: y := (List.prefix_append _ _).trans h
  by_cases hpe : e ∈ ancE p
  · exact h2 ⟨fun _ => ancE_subset_of_prefix' hp hpe, fun _ => hpe⟩
  · have hey : e ∈ ancE y := by
      by_contra hn; exact h2 ⟨fun h => absurd h hpe, fun h => absurd h hn⟩
    have heq : e ∈ ancE q := h1.mp hey
    rcases prefix_or_prefix (mem y hey) hp with k | k
    · have hp0 : p ≠ [] := by
        rintro rfl; exact (ancE_ne hey).1 (List.prefix_nil.mp k)
      exact hpe ((mem_ancE_iff hp0).mpr ⟨k, (ancE_ne hey).1, (ancE_ne hey).2⟩)
    · obtain ⟨s, rfl⟩ := k
      rcases s with _ | ⟨c, s⟩
      · simp only [List.append_nil] at hpe hey
        have hp0 : p ≠ [] := by rintro rfl; exact (ancE_ne hey).1 rfl
        exact hpe ((mem_ancE_iff hp0).mpr ⟨List.prefix_refl _, (ancE_ne hey).1,
          (ancE_ne hey).2⟩)
      · have k0 : p ++ [c] <+: p ++ c :: s := ⟨s, by simp⟩
        have q1 := prefix_singleton_eq (k0.trans (mem y hey)) h
        subst q1
        exact hq (k0.trans (mem q heq))

/-! ### Candidates and their images -/

section Cand

variable (T₀ T₁ : UTree X)

/- A **candidate** test root `y` of `T⁰` for the leaf set `S`, with image `y₁` in `T#`: a leaf of
`S` (with its own image), or a vertex with leaves of `S` below both of its children and outside
its subtree (with the median image). -/
def Cand (S : Finset X) (y y₁ : List Bool) : Prop :=
  (∃ x ∈ S, y = uaddr T₀ x ∧ y₁ = uaddr T₁ x) ∨
    ∃ a1 ∈ S, ∃ a2 ∈ S, ∃ w ∈ S, y ++ [false] <+: uaddr T₀ a1 ∧ y ++ [true] <+: uaddr T₀ a2 ∧
      ¬y <+: uaddr T₀ w ∧ y₁ = med (uaddr T₁ a1) (uaddr T₁ a2) (uaddr T₁ w)

variable {T₀ T₁} (hpos₀ : ∀ w ∈ utreeEdgeLengths T₀, 0 < w)
  (hpos₁ : ∀ w ∈ utreeEdgeLengths T₁, 0 < w)
  (hL₀ : ∀ x : X, x ∈ T₀.labels) (hL₁ : ∀ x : X, x ∈ T₁.labels)

include hL₀ hL₁ in
/- A candidate is a vertex of `T⁰` and its image a vertex of `T#`. -/
theorem Cand.valid {S : Finset X} {y y₁ : List Bool} (h : Cand T₀ T₁ S y y₁) :
    (usub T₀ y).isSome ∧ (usub T₁ y₁).isSome := by
  rcases h with ⟨x, -, rfl, rfl⟩ | ⟨a1, -, a2, -, w, -, h1, -, hw', rfl⟩
  · exact ⟨by rw [usub_uaddr (hL₀ x)]; rfl, by rw [usub_uaddr (hL₁ x)]; rfl⟩
  · refine ⟨usub_isSome_of_prefix ((List.prefix_append _ _).trans h1) ?_
      (by rw [usub_uaddr (hL₀ a1)]; rfl), ?_⟩
    · rintro rfl; exact hw' List.nil_prefix
    · exact usub_med_isSome (by rw [usub_uaddr (hL₁ a1)]; rfl)
        (by rw [usub_uaddr (hL₁ a2)]; rfl) (c := uaddr T₁ w)

include hpos₀ hpos₁ hL₀ hL₁ in
/- **A candidate's image has the candidate's distances to the matching leaves.** -/
theorem Cand.dist_eq {S : Finset X}
    (hM : ∀ y ∈ S, ∀ z ∈ S, edist T₀ (uaddr T₀ y) (uaddr T₀ z) = edist T₁ (uaddr T₁ y) (uaddr T₁ z))
    {y y₁ : List Bool} (h : Cand T₀ T₁ S y y₁) {x : X} (hx : x ∈ S) :
    edist T₁ y₁ (uaddr T₁ x) = edist T₀ y (uaddr T₀ x) := by
  rcases h with ⟨x', hx', rfl, rfl⟩ | ⟨a1, ha1, a2, ha2, w, hw, h1, h2, hw', rfl⟩
  · exact (hM x' hx' x hx).symm
  · obtain ⟨tv, htv⟩ : ∃ t, usub T₀ y = some t := Option.isSome_iff_exists.mp
      (Cand.valid hL₀ hL₁ (Or.inr ⟨a1, ha1, a2, ha2, w, hw, h1, h2, hw', rfl⟩)).1
    refine edist_img (fun w hw => (hpos₀ w hw).le) hpos₁ hL₀ hL₁ hM htv h1 h2 hw' ha1 ha2 hw hx ?_
    by_cases hyx : y <+: uaddr T₀ x
    · obtain ⟨s, hs⟩ := hyx
      rcases s with _ | ⟨c, s⟩
      · -- `x` would be a leaf at `y`, which has a vertex below it
        exfalso
        have hl := usub_uaddr (hL₀ x) (T := T₀)
        rw [← hs, List.append_nil] at hl
        have hy1 : usub T₀ (y ++ [false]) = none := usub_leaf_append hl (by simp)
        have := usub_isSome_of_prefix h1 (by simp) (by rw [usub_uaddr (hL₀ a1)]; rfl)
        rw [hy1] at this; exact absurd this (by simp)
      · cases c
        · left; exact ⟨s, by rw [← hs]; simp⟩
        · right; left; exact ⟨s, by rw [← hs]; simp⟩
    · right; right; exact hyx

include hpos₀ hpos₁ hL₀ hL₁ in
/- **The image lies between a leaf below the candidate and a leaf outside it.** -/
theorem Cand.btw₁ {S : Finset X}
    (hM : ∀ y ∈ S, ∀ z ∈ S, edist T₀ (uaddr T₀ y) (uaddr T₀ z) = edist T₁ (uaddr T₁ y) (uaddr T₁ z))
    {y y₁ : List Bool} (h : Cand T₀ T₁ S y y₁) {a a' : X} (ha : a ∈ S) (ha' : a' ∈ S)
    (hya : y <+: uaddr T₀ a) (hya' : ¬y <+: uaddr T₀ a') :
    btw (uaddr T₁ a) y₁ (uaddr T₁ a') := by
  obtain ⟨ty, hty⟩ := Option.isSome_iff_exists.mp (h.valid hL₀ hL₁).1
  obtain ⟨ty1, hty1⟩ := Option.isSome_iff_exists.mp (h.valid hL₀ hL₁).2
  have e0 := edist_btw (usub_uaddr (hL₀ a)) hty (usub_uaddr (hL₀ a')) (btw_below hya hya')
  have k1 := h.dist_eq hpos₀ hpos₁ hL₀ hL₁ hM ha
  have k2 := h.dist_eq hpos₀ hpos₁ hL₀ hL₁ hM ha'
  refine btw_of_edist hpos₁ (usub_uaddr (hL₁ a)) hty1 (usub_uaddr (hL₁ a')) ?_
  rw [edist_comm T₁ (uaddr T₁ a) y₁, k1, k2, ← hM a ha a' ha', e0, edist_comm T₀ y]

include hL₀ in
/- The median image of a candidate in `T⁰` is the candidate itself. -/
theorem Cand.spanned₀ {S : Finset X} {y y₁ : List Bool} (h : Cand T₀ T₁ S y y₁) :
    Spanned (S.image (uaddr T₀)) y := by
  rcases h with ⟨x, hx, rfl, -⟩ | ⟨a1, ha1, a2, ha2, w, -, h1, h2, hw', -⟩
  · exact spanned_mem (Finset.mem_image_of_mem _ hx)
  · have hv : y ≠ [] := by rintro rfl; exact hw' List.nil_prefix
    have n : ∀ x : X, uaddr T₀ x ≠ [] := fun x => ne_nil_of_usub (usub_uaddr (hL₀ x))
    rw [← med_of_branches hv h1 h2 hw' (n w)]
    exact spanned_med (Finset.mem_image_of_mem _ ha1) (Finset.mem_image_of_mem _ ha2)
      (n _) (n _) (n _)

include hL₁ in
theorem Cand.spanned₁ {S : Finset X} {y y₁ : List Bool} (h : Cand T₀ T₁ S y y₁) :
    Spanned (S.image (uaddr T₁)) y₁ := by
  have n : ∀ x : X, uaddr T₁ x ≠ [] := fun x => ne_nil_of_usub (usub_uaddr (hL₁ x))
  rcases h with ⟨x, hx, -, rfl⟩ | ⟨a1, ha1, a2, ha2, w, -, -, -, -, rfl⟩
  · exact spanned_mem (Finset.mem_image_of_mem _ hx)
  · exact spanned_med (Finset.mem_image_of_mem _ ha1) (Finset.mem_image_of_mem _ ha2)
      (n _) (n _) (n _)

variable (T₀ T₁) in
/- **Good in `T#`** toward the leaf set `SZ`: the image lies between every leaf below the
candidate and every leaf of `SZ`. -/
def Good₁ (S SZ : Finset X) (y y₁ : List Bool) : Prop :=
  ∀ a ∈ S, y <+: uaddr T₀ a → ∀ b ∈ SZ, btw (uaddr T₁ a) y₁ (uaddr T₁ b)

variable (T₀) in
/- **Good in `T⁰`** toward the leaf set `SZ`. -/
def Good₀ (S SZ : Finset X) (y : List Bool) : Prop :=
  ∀ a ∈ S, y <+: uaddr T₀ a → ∀ b ∈ SZ, btw (uaddr T₀ a) y (uaddr T₀ b)

variable (T₀ T₁) in
/- **Consistently rooted**: the leaves below the candidate in `T⁰` are below its image in
`T#`. -/
def RootGood (S : Finset X) (y y₁ : List Bool) : Prop :=
  ∀ a ∈ S, y <+: uaddr T₀ a → y₁ <+: uaddr T₁ a

/- Two incomparable vertices. -/
def Incomp (y y' : List Bool) : Prop := ¬y <+: y' ∧ ¬y' <+: y

include hpos₀ hpos₁ hL₀ hL₁ in
-- The candidate is strictly closer than another, incomparable one to the leaves below it.
theorem Cand.lt {S : Finset X}
    (hM : ∀ y ∈ S, ∀ z ∈ S, edist T₀ (uaddr T₀ y) (uaddr T₀ z) = edist T₁ (uaddr T₁ y) (uaddr T₁ z))
    {y y₁ y' y₁' : List Bool} (h : Cand T₀ T₁ S y y₁) (h' : Cand T₀ T₁ S y' y₁')
    (hinc : Incomp y y') {a : X} (ha : a ∈ S) (hya : y <+: uaddr T₀ a) :
    edist T₀ (uaddr T₀ a) y < edist T₀ (uaddr T₀ a) y' ∧
      edist T₁ (uaddr T₁ a) y₁ < edist T₁ (uaddr T₁ a) y₁' := by
  obtain ⟨ty, hty⟩ := Option.isSome_iff_exists.mp (h.valid hL₀ hL₁).1
  obtain ⟨ty', hty'⟩ := Option.isSome_iff_exists.mp (h'.valid hL₀ hL₁).1
  have e := edist_btw (usub_uaddr (hL₀ a)) hty hty' (btw_below hya hinc.1)
  have hp := edist_pos hpos₀ hty hty' (fun hh => hinc.1 (hh ▸ List.prefix_refl _))
  have k0 : edist T₀ (uaddr T₀ a) y < edist T₀ (uaddr T₀ a) y' := by linarith
  refine ⟨k0, ?_⟩
  rw [edist_comm T₁ _ y₁, edist_comm T₁ _ y₁', h.dist_eq hpos₀ hpos₁ hL₀ hL₁ hM ha,
    h'.dist_eq hpos₀ hpos₁ hL₀ hL₁ hM ha, edist_comm T₀ y, edist_comm T₀ y']
  exact k0

theorem not_prefix_of_incomp {y y' a : List Bool} (hinc : Incomp y y') (h' : y' <+: a) :
    ¬y <+: a := fun h => by
  rcases prefix_or_prefix h h' with k | k
  · exact hinc.1 k
  · exact hinc.2 k

include hpos₀ hpos₁ hL₀ hL₁ in
/- **Two incomparable candidates are not both bad in `T#`.** -/
theorem two_bad₁ {S SZ : Finset X}
    (hM : ∀ y ∈ S, ∀ z ∈ S, edist T₀ (uaddr T₀ y) (uaddr T₀ z) = edist T₁ (uaddr T₁ y) (uaddr T₁ z))
    (hSD : SplitDisj (S.image (uaddr T₁)) (SZ.image (uaddr T₁)))
    {y y₁ y' y₁' : List Bool} (h : Cand T₀ T₁ S y y₁) (h' : Cand T₀ T₁ S y' y₁')
    (hinc : Incomp y y') (bad : ¬Good₁ T₀ T₁ S SZ y y₁) (bad' : ¬Good₁ T₀ T₁ S SZ y' y₁') :
    False := by
  simp only [Good₁, not_forall] at bad bad'
  obtain ⟨a, ha, hya, b, hb, hn⟩ := bad
  obtain ⟨a', ha', hya', b', hb', hn'⟩ := bad'
  have hn'' : ¬btw (uaddr T₁ a') y₁' (uaddr T₁ b) := fun k => hn' (btw_uniform hSD
    (Finset.mem_image_of_mem _ ha') (h'.spanned₁ hL₁) (Finset.mem_image_of_mem _ hb)
    (Finset.mem_image_of_mem _ hb') k)
  obtain ⟨ty1, hty1⟩ := Option.isSome_iff_exists.mp (h.valid hL₀ hL₁).2
  obtain ⟨ty1', hty1'⟩ := Option.isSome_iff_exists.mp (h'.valid hL₀ hL₁).2
  exact not_both_bad (fun w hw => (hpos₁ w hw).le) (usub_uaddr (hL₁ a)) hty1 hty1'
    (h.btw₁ hpos₀ hpos₁ hL₀ hL₁ hM ha ha' hya (not_prefix_of_incomp hinc hya'))
    (h'.btw₁ hpos₀ hpos₁ hL₀ hL₁ hM ha' ha hya' (not_prefix_of_incomp ⟨hinc.2, hinc.1⟩ hya))
    (h.lt hpos₀ hpos₁ hL₀ hL₁ hM h' hinc ha hya).2 hn hn''

include hpos₀ hpos₁ hL₀ hL₁ in
/- **Two incomparable candidates are not both bad in `T⁰`.** -/
theorem two_bad₀ {S SZ : Finset X}
    (hM : ∀ y ∈ S, ∀ z ∈ S, edist T₀ (uaddr T₀ y) (uaddr T₀ z) = edist T₁ (uaddr T₁ y) (uaddr T₁ z))
    (hSD : SplitDisj (S.image (uaddr T₀)) (SZ.image (uaddr T₀)))
    {y y₁ y' y₁' : List Bool} (h : Cand T₀ T₁ S y y₁) (h' : Cand T₀ T₁ S y' y₁')
    (hinc : Incomp y y') (bad : ¬Good₀ T₀ S SZ y) (bad' : ¬Good₀ T₀ S SZ y') : False := by
  simp only [Good₀, not_forall] at bad bad'
  obtain ⟨a, ha, hya, b, hb, hn⟩ := bad
  obtain ⟨a', ha', hya', b', hb', hn'⟩ := bad'
  have hn'' : ¬btw (uaddr T₀ a') y' (uaddr T₀ b) := fun k => hn' (btw_uniform hSD
    (Finset.mem_image_of_mem _ ha') (h'.spanned₀ hL₀) (Finset.mem_image_of_mem _ hb)
    (Finset.mem_image_of_mem _ hb') k)
  obtain ⟨ty, hty⟩ := Option.isSome_iff_exists.mp (h.valid hL₀ hL₁).1
  obtain ⟨ty', hty'⟩ := Option.isSome_iff_exists.mp (h'.valid hL₀ hL₁).1
  exact not_both_bad (fun w hw => (hpos₀ w hw).le) (usub_uaddr (hL₀ a)) hty hty'
    (btw_below hya (not_prefix_of_incomp hinc hya'))
    (btw_below hya' (not_prefix_of_incomp ⟨hinc.2, hinc.1⟩ hya))
    (h.lt hpos₀ hpos₁ hL₀ hL₁ hM h' hinc ha hya).1 hn hn''

include hpos₀ hpos₁ hL₀ hL₁ in
/- **Two incomparable candidates with images other than `[false]` are not both inconsistently
rooted.** -/
theorem two_badR {S : Finset X}
    (hM : ∀ y ∈ S, ∀ z ∈ S, edist T₀ (uaddr T₀ y) (uaddr T₀ z) = edist T₁ (uaddr T₁ y) (uaddr T₁ z))
    {y y₁ y' y₁' : List Bool} (h : Cand T₀ T₁ S y y₁) (h' : Cand T₀ T₁ S y' y₁')
    (hinc : Incomp y y') (n1 : y₁ ≠ [false]) (n1' : y₁' ≠ [false])
    (bad : ¬RootGood T₀ T₁ S y y₁) (bad' : ¬RootGood T₀ T₁ S y' y₁') : False := by
  simp only [RootGood, not_forall] at bad bad'
  obtain ⟨a, ha, hya, hn⟩ := bad
  obtain ⟨a', ha', hya', hn'⟩ := bad'
  obtain ⟨ty1, hty1⟩ := Option.isSome_iff_exists.mp (h.valid hL₀ hL₁).2
  obtain ⟨ty1', hty1'⟩ := Option.isSome_iff_exists.mp (h'.valid hL₀ hL₁).2
  have r : ∀ {m : List Bool} {x : X}, usub T₁ m = some ty1 ∨ usub T₁ m = some ty1' →
      m ≠ [false] → ¬m <+: uaddr T₁ x → ¬btw (uaddr T₁ x) m [false] := by
    intro m x hm hm1 hnp hb
    have hm0 : m ≠ [] := by rcases hm with hm | hm <;> exact ne_nil_of_usub hm
    exact hnp (prefix_of_ancE_subset hm0 hm1 (btw_root_iff.mp hb))
  exact not_both_bad (fun w hw => (hpos₁ w hw).le) (usub_uaddr (hL₁ a)) hty1 hty1'
    (h.btw₁ hpos₀ hpos₁ hL₀ hL₁ hM ha ha' hya (not_prefix_of_incomp hinc hya'))
    (h'.btw₁ hpos₀ hpos₁ hL₀ hL₁ hM ha' ha hya' (not_prefix_of_incomp ⟨hinc.2, hinc.1⟩ hya))
    (h.lt hpos₀ hpos₁ hL₀ hL₁ hM h' hinc ha hya).2 (r (Or.inl hty1) n1 hn)
    (r (Or.inr hty1') n1' hn')

include hpos₀ hpos₁ hL₀ hL₁ in
/- Two incomparable candidates do not both have image `[false]`. -/
theorem two_false {S : Finset X}
    (hM : ∀ y ∈ S, ∀ z ∈ S, edist T₀ (uaddr T₀ y) (uaddr T₀ z) = edist T₁ (uaddr T₁ y) (uaddr T₁ z))
    {y y₁ y' y₁' : List Bool} (h : Cand T₀ T₁ S y y₁) (h' : Cand T₀ T₁ S y' y₁')
    (hinc : Incomp y y') {a : X} (ha : a ∈ S) (hya : y <+: uaddr T₀ a) (e : y₁ = y₁') : False := by
  have := (h.lt hpos₀ hpos₁ hL₀ hL₁ hM h' hinc ha hya).2
  rw [e] at this; exact lt_irrefl _ this

include hL₀ in
/- **Leaves are good candidates.** -/
theorem leaf_good {S SZ : Finset X} {x : X} :
    Good₀ T₀ S SZ (uaddr T₀ x) ∧ Good₁ T₀ T₁ S SZ (uaddr T₀ x) (uaddr T₁ x) ∧
      RootGood T₀ T₁ S (uaddr T₀ x) (uaddr T₁ x) := by
  have eq : ∀ a : X, uaddr T₀ x <+: uaddr T₀ a → a = x := fun a h =>
    uaddr_inj (hL₀ a) (hL₀ x) (eq_of_leaf_prefix (usub_uaddr (hL₀ x)) h
      (by rw [usub_uaddr (hL₀ a)]; rfl))
  refine ⟨fun a _ h b _ => ?_, fun a _ h b _ => ?_, fun a _ h => ?_⟩
  · rw [eq a h]; exact btw_left _ _
  · rw [eq a h]; exact btw_left _ _
  · rw [eq a h]

include hpos₀ hpos₁ hL₀ hL₁ in
/- **Among five incomparable candidates one is good** in both trees and consistently
rooted. -/
theorem exists_good {S SZ : Finset X}
    (hM : ∀ y ∈ S, ∀ z ∈ S, edist T₀ (uaddr T₀ y) (uaddr T₀ z) = edist T₁ (uaddr T₁ y) (uaddr T₁ z))
    (hSD₀ : SplitDisj (S.image (uaddr T₀)) (SZ.image (uaddr T₀)))
    (hSD₁ : SplitDisj (S.image (uaddr T₁)) (SZ.image (uaddr T₁)))
    (F : Finset (List Bool × List Bool)) (hF : ∀ c ∈ F, Cand T₀ T₁ S c.1 c.2)
    (hinc : ∀ c ∈ F, ∀ c' ∈ F, c ≠ c' → Incomp c.1 c'.1)
    (hA : ∀ c ∈ F, ∃ a ∈ S, c.1 <+: uaddr T₀ a) (hcard : 5 ≤ F.card) :
    ∃ c ∈ F, Good₀ T₀ S SZ c.1 ∧ Good₁ T₀ T₁ S SZ c.1 c.2 ∧ RootGood T₀ T₁ S c.1 c.2 := by
  classical
  set B0 := F.filter fun c => ¬Good₀ T₀ S SZ c.1
  set B1 := F.filter fun c => ¬Good₁ T₀ T₁ S SZ c.1 c.2
  set BR := F.filter fun c => ¬RootGood T₀ T₁ S c.1 c.2 ∧ c.2 ≠ [false]
  set BF := F.filter fun c => ¬RootGood T₀ T₁ S c.1 c.2 ∧ c.2 = [false]
  have one : ∀ (B : Finset (List Bool × List Bool)), B ⊆ F →
      (∀ c ∈ B, ∀ c' ∈ B, c ≠ c' → False) → B.card ≤ 1 := fun B _ h =>
    Finset.card_le_one.mpr fun c hc c' hc' => by by_contra hne; exact h c hc c' hc' hne
  have c0 : B0.card ≤ 1 := one B0 (Finset.filter_subset _ _) fun c hc c' hc' hne => by
    rw [Finset.mem_filter] at hc hc'
    exact two_bad₀ hpos₀ hpos₁ hL₀ hL₁ hM hSD₀ (hF c hc.1) (hF c' hc'.1)
      (hinc c hc.1 c' hc'.1 hne) hc.2 hc'.2
  have c1 : B1.card ≤ 1 := one B1 (Finset.filter_subset _ _) fun c hc c' hc' hne => by
    rw [Finset.mem_filter] at hc hc'
    exact two_bad₁ hpos₀ hpos₁ hL₀ hL₁ hM hSD₁ (hF c hc.1) (hF c' hc'.1)
      (hinc c hc.1 c' hc'.1 hne) hc.2 hc'.2
  have cR : BR.card ≤ 1 := one BR (Finset.filter_subset _ _) fun c hc c' hc' hne => by
    rw [Finset.mem_filter] at hc hc'
    exact two_badR hpos₀ hpos₁ hL₀ hL₁ hM (hF c hc.1) (hF c' hc'.1)
      (hinc c hc.1 c' hc'.1 hne) hc.2.2 hc'.2.2 hc.2.1 hc'.2.1
  have cF : BF.card ≤ 1 := one BF (Finset.filter_subset _ _) fun c hc c' hc' hne => by
    rw [Finset.mem_filter] at hc hc'
    obtain ⟨a, ha, hya⟩ := hA c hc.1
    exact two_false hpos₀ hpos₁ hL₀ hL₁ hM (hF c hc.1) (hF c' hc'.1)
      (hinc c hc.1 c' hc'.1 hne) ha hya (hc.2.2.trans hc'.2.2.symm)
  by_contra hall
  push Not at hall
  have hsub : F ⊆ B0 ∪ B1 ∪ BR ∪ BF := by
    intro c hc
    simp only [Finset.mem_union, Finset.mem_filter, B0, B1, BR, BF]
    by_cases g0 : Good₀ T₀ S SZ c.1
    · by_cases g1 : Good₁ T₀ T₁ S SZ c.1 c.2
      · have gr := hall c hc g0 g1
        by_cases hf : c.2 = [false]
        · right; exact ⟨hc, gr, hf⟩
        · left; right; exact ⟨hc, gr, hf⟩
      · left; left; right; exact ⟨hc, g1⟩
    · left; left; left; exact ⟨hc, g0⟩
  have := Finset.card_le_card hsub
  have u1 := Finset.card_union_le (B0 ∪ B1 ∪ BR) BF
  have u2 := Finset.card_union_le (B0 ∪ B1) BR
  have u3 := Finset.card_union_le B0 B1
  omega

include hL₀ in
theorem Cand.btw_of_all₀ {S : Finset X} {z z₁ x m : List Bool} (h : Cand T₀ T₁ S z z₁)
    (hb : ∀ b ∈ S, btw x m (uaddr T₀ b)) : btw x m z := by
  have n : ∀ x : X, uaddr T₀ x ≠ [] := fun x => ne_nil_of_usub (usub_uaddr (hL₀ x))
  rcases h with ⟨b, hbS, rfl, -⟩ | ⟨a1, ha1, a2, ha2, w, hw, h1, h2, hw', -⟩
  · exact hb b hbS
  · have hv : z ≠ [] := by rintro rfl; exact hw' List.nil_prefix
    rw [← med_of_branches hv h1 h2 hw' (n w)]
    exact btw_med (n _) (n _) (n _) (hb a1 ha1) (hb a2 ha2) (hb w hw)

include hL₁ in
theorem Cand.btw_of_all₁ {S : Finset X} {z z₁ x m : List Bool} (h : Cand T₀ T₁ S z z₁)
    (hb : ∀ b ∈ S, btw x m (uaddr T₁ b)) : btw x m z₁ := by
  have n : ∀ x : X, uaddr T₁ x ≠ [] := fun x => ne_nil_of_usub (usub_uaddr (hL₁ x))
  rcases h with ⟨b, hbS, -, rfl⟩ | ⟨a1, ha1, a2, ha2, w, hw, -, -, -, rfl⟩
  · exact hb b hbS
  · exact btw_med (n _) (n _) (n _) (hb a1 ha1) (hb a2 ha2) (hb w hw)

include hpos₀ hpos₁ hL₀ hL₁ in
/- **A panel from two good candidates.** -/
theorem panel_of_good (hnd₀ : T₀.labels.Nodup) (hnd₁ : T₁.labels.Nodup) {S SZ : Finset X}
    (hM : ∀ y ∈ S, ∀ z ∈ S, edist T₀ (uaddr T₀ y) (uaddr T₀ z) = edist T₁ (uaddr T₁ y) (uaddr T₁ z))
    (hMZ : ∀ y ∈ SZ, ∀ z ∈ SZ,
      edist T₀ (uaddr T₀ y) (uaddr T₀ z) = edist T₁ (uaddr T₁ y) (uaddr T₁ z))
    {y y₁ z z₁ : List Bool} (hy : Cand T₀ T₁ S y y₁) (hz : Cand T₀ T₁ SZ z z₁)
    (gy : Good₀ T₀ S SZ y ∧ Good₁ T₀ T₁ S SZ y y₁ ∧ RootGood T₀ T₁ S y y₁)
    (gz : Good₀ T₀ SZ S z ∧ Good₁ T₀ T₁ SZ S z z₁ ∧ RootGood T₀ T₁ SZ z z₁)
    {ℓ ℘ : ℕ} {SY' SZ' : Finset X} (hSY' : SY' ⊆ S) (hSZ' : SZ' ⊆ SZ)
    (bY : ∀ a ∈ SY', y <+: uaddr T₀ a) (bZ : ∀ b ∈ SZ', z <+: uaddr T₀ b)
    (hSY0 : SY'.Nonempty) (hSZ0 : SZ'.Nonempty) {RY RZ : RTreeU X}
    (hRY : testTree T₀ y SY' = some RY) (hSY : RY.labels.toFinset = SY') (hDY : LocDense ℓ ℘ RY)
    (hRZ : testTree T₀ z SZ' = some RZ) (hSZ : RZ.labels.toFinset = SZ') (hDZ : LocDense ℓ ℘ RZ) :
    PairOK T₀ ℓ ℘ y z SY' SZ' ∧ PairCoh T₁ y₁ z₁ SY' SZ' ∧ Matching T₀ T₁ y y₁ SY' ∧
      Matching T₀ T₁ z z₁ SZ' ∧ ∀ a ∈ SY', ∀ b ∈ SZ', edist T₀ y z - edist T₁ y₁ z₁ =
        edist T₀ (uaddr T₀ a) (uaddr T₀ b) - edist T₁ (uaddr T₁ a) (uaddr T₁ b) := by
  have hMY : Matching T₀ T₁ y y₁ SY' := ⟨fun a ha b hb => hM a (hSY' ha) b (hSY' hb),
    fun a ha => (hy.dist_eq hpos₀ hpos₁ hL₀ hL₁ hM (hSY' ha)).symm⟩
  have hMZ' : Matching T₀ T₁ z z₁ SZ' := ⟨fun a ha b hb => hMZ a (hSZ' ha) b (hSZ' hb),
    fun a ha => (hz.dist_eq hpos₀ hpos₁ hL₀ hL₁ hMZ (hSZ' ha)).symm⟩
  have h0 : ∀ a ∈ SY', ∀ b ∈ SZ', btw (uaddr T₀ a) y (uaddr T₀ b) ∧ btw y z (uaddr T₀ b) :=
    fun a ha b hb => by
      refine ⟨gy.1 a (hSY' ha) (bY a ha) b (hSZ' hb), ?_⟩
      have k1 : btw (uaddr T₀ a) y z :=
        hz.btw_of_all₀ hL₀ fun b' hb' => gy.1 a (hSY' ha) (bY a ha) b' hb'
      exact btw_trans_left k1 (btw_symm (gz.1 b (hSZ' hb) (bZ b hb) a (hSY' ha)))
  have h1 : ∀ a ∈ SY', ∀ b ∈ SZ', btw (uaddr T₁ a) y₁ (uaddr T₁ b) ∧ btw y₁ z₁ (uaddr T₁ b) :=
    fun a ha b hb => by
      refine ⟨gy.2.1 a (hSY' ha) (bY a ha) b (hSZ' hb), ?_⟩
      have k1 : btw (uaddr T₁ a) y₁ z₁ :=
        hz.btw_of_all₁ hL₁ fun b' hb' => gy.2.1 a (hSY' ha) (bY a ha) b' hb'
      exact btw_trans_left k1 (btw_symm (gz.2.1 b (hSZ' hb) (bZ b hb) a (hSY' ha)))
  obtain ⟨ty1, hty1⟩ := Option.isSome_iff_exists.mp (hy.valid hL₀ hL₁).2
  obtain ⟨tz1, htz1⟩ := Option.isSome_iff_exists.mp (hz.valid hL₀ hL₁).2
  obtain ⟨k1, k2, k3⟩ := panel_valid hnd₀ hnd₁ hL₀ hL₁ hRY hSY hDY hRZ hSZ hDZ hSY0 hSZ0 h0
    (ne_nil_of_usub hty1) (ne_nil_of_usub htz1) (fun a ha => gy.2.2 a (hSY' ha) (bY a ha))
    (fun b hb => gz.2.2 b (hSZ' hb) (bZ b hb)) h1 hMY hMZ'
  exact ⟨k1, k2, hMY, hMZ', k3⟩

include hpos₀ hpos₁ hL₀ hL₁ in
/- **Images of a candidate and a candidate below it**: they are at the distance of the
candidates, and the upper image lies on the far side of the lower one from the leaves below. -/
theorem Cand.dist_below {S : Finset X}
    (hM : ∀ y ∈ S, ∀ z ∈ S, edist T₀ (uaddr T₀ y) (uaddr T₀ z) = edist T₁ (uaddr T₁ y) (uaddr T₁ z))
    {p p₁ y y₁ : List Bool} (hp : Cand T₀ T₁ S p p₁) (hy : Cand T₀ T₁ S y y₁) (hpy : p <+: y)
    {a a' : X} (ha : a ∈ S) (hya : y <+: uaddr T₀ a) (ha' : a' ∈ S) (hpa' : ¬p <+: uaddr T₀ a') :
    btw (uaddr T₁ a) y₁ p₁ ∧ edist T₁ y₁ p₁ = edist T₀ y p := by
  obtain ⟨ty, hty⟩ := Option.isSome_iff_exists.mp (hy.valid hL₀ hL₁).1
  obtain ⟨tp, htp⟩ := Option.isSome_iff_exists.mp (hp.valid hL₀ hL₁).1
  obtain ⟨ty1, hty1⟩ := Option.isSome_iff_exists.mp (hy.valid hL₀ hL₁).2
  obtain ⟨tp1, htp1⟩ := Option.isSome_iff_exists.mp (hp.valid hL₀ hL₁).2
  have hT₁ : ∀ w ∈ utreeEdgeLengths T₁, 0 ≤ w := fun w hw => (hpos₁ w hw).le
  have hya' : ¬y <+: uaddr T₀ a' := fun h => hpa' (hpy.trans h)
  have b1 := hy.btw₁ hpos₀ hpos₁ hL₀ hL₁ hM ha ha' hya hya'
  have b2 := hp.btw₁ hpos₀ hpos₁ hL₀ hL₁ hM ha ha' (hpy.trans hya) hpa'
  -- distances from `a`
  have d0 : edist T₀ (uaddr T₀ a) p = edist T₀ (uaddr T₀ a) y + edist T₀ y p := by
    by_cases hyp : y = p
    · subst hyp; rw [edist_self, add_zero]
    · have : ¬y <+: p := fun h => hyp (h.eq_of_length (le_antisymm h.length_le hpy.length_le))
      exact edist_btw (usub_uaddr (hL₀ a)) hty htp (btw_below hya this)
  have k1 : edist T₁ (uaddr T₁ a) y₁ = edist T₀ (uaddr T₀ a) y := by
    rw [edist_comm, hy.dist_eq hpos₀ hpos₁ hL₀ hL₁ hM ha, edist_comm]
  have k2 : edist T₁ (uaddr T₁ a) p₁ = edist T₀ (uaddr T₀ a) p := by
    rw [edist_comm, hp.dist_eq hpos₀ hpos₁ hL₀ hL₁ hM ha, edist_comm]
  have nn : 0 ≤ edist T₀ y p := Finset.sum_nonneg fun e _ => uw_nonneg
    (fun w hw => (hpos₀ w hw).le) e
  rcases btw_nested b1 b2 with h | h
  · have e := edist_btw (usub_uaddr (hL₁ a)) hty1 htp1 h
    exact ⟨h, by linarith⟩
  · have e := edist_btw (usub_uaddr (hL₁ a)) htp1 hty1 h
    have nn1 : 0 ≤ edist T₁ p₁ y₁ := Finset.sum_nonneg fun e _ => uw_nonneg hT₁ e
    have z0 : edist T₀ y p = 0 := by linarith
    have z1 : edist T₁ p₁ y₁ = 0 := by linarith
    have hyp : y₁ = p₁ := by
      by_contra hne
      have := edist_pos hpos₁ htp1 hty1 (Ne.symm hne); linarith
    subst hyp
    exact ⟨btw_right _ _, by rw [edist_self, z0]⟩

end Cand

end WantedExt.Biology.KestenStigumMaxLikelihoodWanted
