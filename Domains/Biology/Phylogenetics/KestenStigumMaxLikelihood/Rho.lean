/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.KestenStigumMaxLikelihood.Cleave

/-!
# Gromov products at a test root

For leaves below a vertex `y`, the Gromov product `(d(y,a) + d(y,b) - d(a,b))/2` is the length of
the common part of their paths from `y`. Matching subtrees have equal Gromov products at
corresponding roots; this carries a clade below a vertex of `T#` back to a clade below a vertex
of `T⁰`, at least as far from the root.
-/

@[expose] public section

namespace WantedExt.Biology.KestenStigumMaxLikelihoodWanted

open MathlibExt.Biology.Phylogenetics.BalancedMinimumEvolution

variable {X : Type*} [DecidableEq X]

/- The weight of a set of edges. -/
noncomputable def wt (T : UTree X) (E : Finset (List Bool)) : ℝ := ∑ e ∈ E, uw T e

theorem pathE_of_prefix {y a : List Bool} (h : y <+: a) : pathE y a = ancE a \ ancE y := by
  unfold pathE
  rw [symmDiff_def, Finset.sdiff_eq_empty_iff_subset.mpr
    (ancE_subset_of_prefix' h), Finset.empty_union]

omit [DecidableEq X] in
/- **The Gromov product identity.** -/
theorem gromov {T : UTree X} {y a b : List Bool} (ha : y <+: a) (hb : y <+: b) :
    edist T y a + edist T y b - edist T a b = 2 * wt T ((ancE a ∩ ancE b) \ ancE y) := by
  classical
  unfold edist wt
  rw [pathE_of_prefix ha, pathE_of_prefix hb]
  unfold pathE
  have hya := ancE_subset_of_prefix' ha
  have hyb := ancE_subset_of_prefix' hb
  -- split each sum over the common part and the private parts
  have e1 : ancE a \ ancE y = ((ancE a ∩ ancE b) \ ancE y) ∪ (ancE a \ ancE b) := by
    ext e; simp only [Finset.mem_sdiff, Finset.mem_inter, Finset.mem_union]
    constructor
    · rintro ⟨h1, h2⟩; by_cases h3 : e ∈ ancE b <;> tauto
    · rintro (⟨⟨h1, _⟩, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨h1, h2⟩
      · exact ⟨h1, fun h => h2 (hyb h)⟩
  have e2 : ancE b \ ancE y = ((ancE a ∩ ancE b) \ ancE y) ∪ (ancE b \ ancE a) := by
    ext e; simp only [Finset.mem_sdiff, Finset.mem_inter, Finset.mem_union]
    constructor
    · rintro ⟨h1, h2⟩; by_cases h3 : e ∈ ancE a <;> tauto
    · rintro (⟨⟨_, h1⟩, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨h1, h2⟩
      · exact ⟨h1, fun h => h2 (hya h)⟩
  have e3 : symmDiff (ancE a) (ancE b) = (ancE a \ ancE b) ∪ (ancE b \ ancE a) := by
    rw [symmDiff_def]
  have d1 : Disjoint ((ancE a ∩ ancE b) \ ancE y) (ancE a \ ancE b) := by
    rw [Finset.disjoint_left]; intro e h1 h2
    simp only [Finset.mem_sdiff, Finset.mem_inter] at h1 h2; exact h2.2 h1.1.2
  have d2 : Disjoint ((ancE a ∩ ancE b) \ ancE y) (ancE b \ ancE a) := by
    rw [Finset.disjoint_left]; intro e h1 h2
    simp only [Finset.mem_sdiff, Finset.mem_inter] at h1 h2; exact h2.2 h1.1.1
  have d3 : Disjoint (ancE a \ ancE b) (ancE b \ ancE a) := by
    rw [Finset.disjoint_left]; intro e h1 h2
    simp only [Finset.mem_sdiff] at h1 h2; exact h2.2 h1.1
  rw [e1, e2, e3, Finset.sum_union d1, Finset.sum_union d2, Finset.sum_union d3]
  ring

omit [DecidableEq X] in
theorem wt_mono {T : UTree X} (hT : ∀ w ∈ utreeEdgeLengths T, 0 ≤ w) {E F : Finset (List Bool)}
    (h : E ⊆ F) : wt T E ≤ wt T F :=
  Finset.sum_le_sum_of_subset_of_nonneg h fun e _ _ => uw_nonneg hT e

omit [DecidableEq X] in
theorem edist_prefix {T : UTree X} {y t : List Bool} (h : y <+: t) :
    edist T y t = wt T (ancE t \ ancE y) := by
  unfold edist wt; rw [pathE_of_prefix h]

omit [DecidableEq X] in
/- Leaves below a common vertex have Gromov product at least its distance from the root. -/
theorem rho_below {T : UTree X} (hT : ∀ w ∈ utreeEdgeLengths T, 0 ≤ w) {y t a b : List Bool}
    (hyt : y <+: t) (ha : t <+: a) (hb : t <+: b) :
    edist T y t ≤ wt T ((ancE a ∩ ancE b) \ ancE y) := by
  rw [edist_prefix hyt]
  refine wt_mono hT fun e he => ?_
  simp only [Finset.mem_sdiff, Finset.mem_inter] at he ⊢
  exact ⟨⟨ancE_subset_of_prefix' ha he.1, ancE_subset_of_prefix' hb he.1⟩, he.2⟩

omit [DecidableEq X] in
/- Leaves on two sides of an edge `t` below the root have Gromov product less than the distance
of `t` from the root. -/
theorem rho_split {T : UTree X} (hT : ∀ w ∈ utreeEdgeLengths T, 0 ≤ w) {y t a b : List Bool}
    (hyt : y <+: t) (hty : t ∉ ancE y) (ht : t ∈ ancE t) (ha : t <+: a) (hb : ¬t <+: b) :
    wt T ((ancE a ∩ ancE b) \ ancE y) + uw T t ≤ edist T y t := by
  classical
  rw [edist_prefix hyt]
  have hsub : (ancE a ∩ ancE b) \ ancE y ⊆ (ancE t \ ancE y).erase t := by
    intro e he
    simp only [Finset.mem_sdiff, Finset.mem_inter, Finset.mem_erase] at he ⊢
    obtain ⟨⟨hea, heb⟩, hey⟩ := he
    have ha0 : a ≠ [] := by rintro rfl; simp [ancE] at hea
    have hb0 : b ≠ [] := by rintro rfl; simp [ancE] at heb
    obtain ⟨hpa, he0, he1⟩ := (mem_ancE_iff ha0).mp hea
    obtain ⟨hpb, -, -⟩ := (mem_ancE_iff hb0).mp heb
    have ht0 : t ≠ [] := by rintro rfl; simp [ancE] at ht
    rcases prefix_or_prefix hpa ha with h | h
    · refine ⟨fun het => hb (het ▸ hpb), (mem_ancE_iff ht0).mpr ⟨h, he0, he1⟩, hey⟩
    · exact absurd (h.trans hpb) hb
  have := wt_mono hT hsub
  unfold wt at this ⊢
  rw [← Finset.add_sum_erase _ _ (Finset.mem_sdiff.mpr ⟨ht, hty⟩)]
  linarith

omit [DecidableEq X] in
/- Leaves in the two children of a vertex below the root have Gromov product its distance from
the root. -/
theorem rho_children {T : UTree X} {y v a b : List Bool} (hyv : y <+: v)
    (ha : v ++ [false] <+: a) (hb : v ++ [true] <+: b) :
    wt T ((ancE a ∩ ancE b) \ ancE y) = edist T y v := by
  rw [edist_prefix hyv]
  congr 1
  ext e
  simp only [Finset.mem_sdiff, Finset.mem_inter]
  have ha0 : a ≠ [] := by rintro rfl; simp at ha
  have hb0 : b ≠ [] := by rintro rfl; simp at hb
  have hva : v <+: a := (List.prefix_append _ _).trans ha
  have hvb : v <+: b := (List.prefix_append _ _).trans hb
  refine and_congr_left fun _ => ⟨fun ⟨hea, heb⟩ => ?_, fun hev =>
    ⟨ancE_subset_of_prefix' hva hev, ancE_subset_of_prefix' hvb hev⟩⟩
  obtain ⟨hpa, he0, he1⟩ := (mem_ancE_iff ha0).mp hea
  obtain ⟨hpb, -, -⟩ := (mem_ancE_iff hb0).mp heb
  have hev : e <+: v := by
    rcases prefix_or_prefix hpa hva with h | h
    · exact h
    · by_cases hve : v = e
      · exact hve ▸ List.prefix_refl _
      · exfalso
        obtain ⟨c, hc⟩ := exists_child_prefix h hve
        have k1 := prefix_singleton_eq (hc.trans hpa) ha
        have k2 := prefix_singleton_eq (hc.trans hpb) hb
        rw [k1] at k2; simp at k2
  by_cases hv0 : v = []
  · exact absurd (List.prefix_nil.mp (hv0 ▸ hev)) he0
  · exact (mem_ancE_iff hv0).mpr ⟨hev, he0, he1⟩

variable {T₀ T₁ : UTree X} (hpos₀ : ∀ w ∈ utreeEdgeLengths T₀, 0 < w)
  (hpos₁ : ∀ w ∈ utreeEdgeLengths T₁, 0 < w)
  (hL₀ : ∀ x : X, x ∈ T₀.labels) (hL₁ : ∀ x : X, x ∈ T₁.labels)

include hpos₀ hpos₁ hL₀ hL₁ in
/- **Pulling a clade back**: for matching subtrees rooted at `y₀` and `y₁`, the leaves below a
vertex `t₁` strictly below `y₁` are the leaves below a vertex `v` of `T⁰` (the longest common
prefix of their addresses), at least as far from `y₀` as `t₁` is from `y₁`. -/
theorem pullback {S : Finset X} {y₀ y₁ : List Bool} (hy₁ : y₁ ≠ [])
    (hS0 : ∀ a ∈ S, y₀ <+: uaddr T₀ a) (hS1 : ∀ a ∈ S, y₁ <+: uaddr T₁ a)
    (hM : ∀ a ∈ S, ∀ b ∈ S, edist T₀ (uaddr T₀ a) (uaddr T₀ b) = edist T₁ (uaddr T₁ a) (uaddr T₁ b))
    (hR : ∀ a ∈ S, edist T₀ y₀ (uaddr T₀ a) = edist T₁ y₁ (uaddr T₁ a))
    {t₁ : List Bool} (hyt : y₁ <+: t₁) (hne : y₁ ≠ t₁)
    (hA : (S.filter fun a => t₁ <+: uaddr T₁ a).Nonempty) :
    (∀ b ∈ S, (lcpL ((S.filter fun a => t₁ <+: uaddr T₁ a).toList.map (uaddr T₀)) <+: uaddr T₀ b
      ↔ t₁ <+: uaddr T₁ b)) ∧
    edist T₁ y₁ t₁ ≤
      edist T₀ y₀ (lcpL ((S.filter fun a => t₁ <+: uaddr T₁ a).toList.map (uaddr T₀))) := by
  classical
  have hT₀ : ∀ w ∈ utreeEdgeLengths T₀, 0 ≤ w := fun w hw => (hpos₀ w hw).le
  have hT₁ : ∀ w ∈ utreeEdgeLengths T₁, 0 ≤ w := fun w hw => (hpos₁ w hw).le
  set A := S.filter fun a => t₁ <+: uaddr T₁ a
  set L := A.toList.map (uaddr T₀)
  set v := lcpL L
  have hL : L ≠ [] := by
    obtain ⟨a, ha⟩ := hA
    intro h
    have : uaddr T₀ a ∈ L := List.mem_map.mpr ⟨a, Finset.mem_toList.mpr ha, rfl⟩
    rw [h] at this; simp at this
  have hvA : ∀ a ∈ A, v <+: uaddr T₀ a := fun a ha =>
    (prefix_lcpL hL).mp (List.prefix_refl _) _ (List.mem_map.mpr ⟨a, Finset.mem_toList.mpr ha, rfl⟩)
  have hyv : y₀ <+: v := (prefix_lcpL hL).mpr fun z hz => by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hz
    exact hS0 a (Finset.mem_filter.mp (Finset.mem_toList.mp ha)).1
  -- Gromov products agree
  have rho : ∀ a ∈ S, ∀ b ∈ S, wt T₀ ((ancE (uaddr T₀ a) ∩ ancE (uaddr T₀ b)) \ ancE y₀) =
      wt T₁ ((ancE (uaddr T₁ a) ∩ ancE (uaddr T₁ b)) \ ancE y₁) := by
    intro a ha b hb
    have g0 := gromov (T := T₀) (hS0 a ha) (hS0 b hb)
    have g1 := gromov (T := T₁) (hS1 a ha) (hS1 b hb)
    rw [hR a ha, hR b hb, hM a ha b hb] at g0
    linarith
  -- `t₁` is an edge of positive length not above `y₁`
  obtain ⟨a₀, ha₀⟩ := hA
  have ha₀' := Finset.mem_filter.mp ha₀
  have ht0 : t₁ ≠ [] := fun h => hy₁ (List.prefix_nil.mp (h ▸ hyt))
  have ht1 : t₁ ≠ [false] := by
    intro h; subst h
    rcases y₁ with _ | ⟨c, y⟩
    · exact hy₁ rfl
    · have := hyt.length_le; simp only [List.length_cons, List.length_nil, zero_add,
        add_le_iff_nonpos_left, nonpos_iff_eq_zero, List.length_eq_zero_iff] at this
      subst this; simp only [List.cons_prefix_cons, List.prefix_rfl,
          and_true] at hyt; exact hne (by rw [hyt])
  have htt : t₁ ∈ ancE t₁ := (mem_ancE_iff ht0).mpr ⟨List.prefix_refl _, ht0, ht1⟩
  have hty : t₁ ∉ ancE y₁ := fun h => by
    have := ((mem_ancE_iff hy₁).mp h).1
    exact hne (hyt.eq_of_length (le_antisymm hyt.length_le this.length_le))
  have hwt : 0 < uw T₁ t₁ := by
    have hmem : t₁ ∈ pathE y₁ (uaddr T₁ a₀) := by
      rw [pathE_of_prefix (hS1 a₀ ha₀'.1)]
      exact Finset.mem_sdiff.mpr ⟨ancE_subset_of_prefix' ha₀'.2 htt, hty⟩
    obtain ⟨ty, hty'⟩ : ∃ t, usub T₁ y₁ = some t := Option.isSome_iff_exists.mp
      (usub_isSome_of_prefix (hS1 a₀ ha₀'.1) hy₁ (by rw [usub_uaddr (hL₁ a₀)]; rfl))
    exact hpos₁ _ (uw_mem (List.mem_toFinset.mp (pathE_subset_uaddrs hty'
      (usub_uaddr (hL₁ a₀)) hmem)))
  -- the shape of the common prefix: a leaf of `A`, or two leaves of `A` in its two children
  have shape : (∃ a ∈ A, v = uaddr T₀ a) ∨
      ∃ a ∈ A, ∃ a' ∈ A, v ++ [false] <+: uaddr T₀ a ∧ v ++ [true] <+: uaddr T₀ a' := by
    by_cases h : ∃ a ∈ A, v = uaddr T₀ a
    · exact Or.inl h
    · right
      push Not at h
      have side : ∀ c : Bool, ∃ a ∈ A, v ++ [c] <+: uaddr T₀ a := by
        intro c
        obtain ⟨z, hz, hnz⟩ := exists_not_prefix_lcpL hL (!c)
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hz
        rw [Finset.mem_toList] at ha
        obtain ⟨d, hd⟩ := exists_child_prefix (hvA a ha) (h a ha)
        refine ⟨a, ha, ?_⟩
        cases c <;> cases d
        · exact hd
        · exact absurd hd hnz
        · exact absurd hd hnz
        · exact hd
      obtain ⟨a, ha, h1⟩ := side false
      obtain ⟨a', ha', h2⟩ := side true
      exact ⟨a, ha, a', ha', h1, h2⟩
  have memA : ∀ a ∈ A, a ∈ S ∧ t₁ <+: uaddr T₁ a := fun a ha => Finset.mem_filter.mp ha
  refine ⟨fun b hb => ⟨fun hvb => ?_, fun htb => hvA b (Finset.mem_filter.mpr ⟨hb, htb⟩)⟩, ?_⟩
  · by_contra htb
    rcases shape with ⟨a, ha, hva⟩ | ⟨a, ha, a', ha', h1, h2⟩
    · -- `v` is a leaf: `b` is that leaf
      have hvl : usub T₀ v = some (.leaf a) := by rw [hva]; exact usub_uaddr (hL₀ a)
      have e := eq_of_leaf_prefix hvl hvb (by rw [usub_uaddr (hL₀ b)]; rfl)
      have : b = a := uaddr_inj (hL₀ _) (hL₀ _) (e.trans hva)
      subst this; exact htb (memA b ha).2
    · have r1 := rho a (memA a ha).1 a' (memA a' ha').1
      have r2 := rho a (memA a ha).1 b hb
      rw [rho_children hyv h1 h2] at r1
      have k1 := rho_below hT₀ hyv ((List.prefix_append _ _).trans h1) hvb
      have k2 := rho_below hT₁ hyt (memA a ha).2 (memA a' ha').2
      have k3 := rho_split hT₁ hyt hty htt (memA a ha).2 htb
      linarith
  · rcases shape with ⟨a, ha, hva⟩ | ⟨a, ha, a', ha', h1, h2⟩
    · rw [hva, hR a (memA a ha).1, edist_prefix (hS1 a (memA a ha).1), edist_prefix hyt]
      refine wt_mono hT₁ fun e he => ?_
      simp only [Finset.mem_sdiff] at he ⊢
      exact ⟨ancE_subset_of_prefix' (memA a ha).2 he.1, he.2⟩
    · have r1 := rho a (memA a ha).1 a' (memA a' ha').1
      rw [rho_children hyv h1 h2] at r1
      have k2 := rho_below hT₁ hyt (memA a ha).2 (memA a' ha').2
      linarith

end WantedExt.Biology.KestenStigumMaxLikelihoodWanted
