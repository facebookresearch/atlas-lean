/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.KestenStigumMaxLikelihood.Witness

/-!
# Quartets of vertices

The four-point comparison for vertices: when no edge separates `{a, c}` from `{b, d}`, the sum
`d(a,b) + d(c,d)` is at most `d(a,c) + d(b,d)`; an edge separating them adds twice its length the
other way.
-/

@[expose] public section

namespace WantedExt.Biology.KestenStigumMaxLikelihoodWanted

open MathlibExt.Biology.Phylogenetics.BalancedMinimumEvolution

variable {X : Type*} [DecidableEq X]

theorem sep_term_le (A B C D : Prop) [Decidable A] [Decidable B] [Decidable C] [Decidable D]
    (h : ¬((A ↔ C) ∧ (B ↔ D) ∧ ¬(A ↔ B))) :
    ((if (A ↔ B) then (0 : ℝ) else 1) + (if (C ↔ D) then 0 else 1)) ≤
      ((if (A ↔ C) then (0 : ℝ) else 1) + (if (B ↔ D) then 0 else 1)) := by
  by_cases hA : A <;> by_cases hB : B <;> by_cases hC : C <;> by_cases hD : D <;>
    simp_all

theorem sep_term_ge (A B C D : Prop) [Decidable A] [Decidable B] [Decidable C] [Decidable D]
    (h : ¬((A ↔ B) ∧ (C ↔ D) ∧ ¬(A ↔ C))) :
    ((if (A ↔ C) then (0 : ℝ) else 1) + (if (B ↔ D) then 0 else 1)) ≤
      ((if (A ↔ B) then (0 : ℝ) else 1) + (if (C ↔ D) then 0 else 1)) := by
  by_cases hA : A <;> by_cases hB : B <;> by_cases hC : C <;> by_cases hD : D <;>
    simp_all

theorem sep_term_eq (A B C D : Prop) [Decidable A] [Decidable B] [Decidable C] [Decidable D]
    (h : (A ↔ C) ∧ (B ↔ D) ∧ ¬(A ↔ B)) :
    ((if (A ↔ C) then (0 : ℝ) else 1) + (if (B ↔ D) then 0 else 1)) + 2 =
      ((if (A ↔ B) then (0 : ℝ) else 1) + (if (C ↔ D) then 0 else 1)) := by
  by_cases hA : A <;> by_cases hB : B <;> by_cases hC : C <;> by_cases hD : D <;>
    simp_all <;> norm_num

omit [DecidableEq X] in
/- **Four-point comparison, no separating edge.** -/
theorem four_le {T : UTree X} {a b c d : List Bool} {ta tb tc td : RTree X}
    (ha : usub T a = some ta) (hb : usub T b = some tb) (hc : usub T c = some tc)
    (hd : usub T d = some td) (hT : ∀ w ∈ utreeEdgeLengths T, 0 ≤ w)
    (h : ∀ e ∈ edgesT T, ¬((e ∈ ancE a ↔ e ∈ ancE c) ∧ (e ∈ ancE b ↔ e ∈ ancE d) ∧
      ¬(e ∈ ancE a ↔ e ∈ ancE b))) :
    edist T a b + edist T c d ≤ edist T a c + edist T b d := by
  classical
  rw [edist_eq_sum_sep ha hb, edist_eq_sum_sep hc hd, edist_eq_sum_sep ha hc,
    edist_eq_sum_sep hb hd, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun e he => ?_
  rw [← mul_add, ← mul_add]
  exact mul_le_mul_of_nonneg_left (by unfold sep; exact sep_term_le _ _ _ _ (h e he))
    (uw_nonneg hT e)

theorem mem_ancE_iff_prefix {e u : List Bool} (he0 : e ≠ []) (he1 : e ≠ [false]) (hu : u ≠ []) :
    e ∈ ancE u ↔ e <+: u := by
  rw [mem_ancE_iff hu]; exact ⟨fun h => h.1, fun h => ⟨h, he0, he1⟩⟩

/- Two edges cannot induce the two crossing splits of four vertices. -/
theorem no_cross {e f a b c d : List Bool} (he0 : e ≠ []) (he1 : e ≠ [false]) (hf0 : f ≠ [])
    (hf1 : f ≠ [false]) (ha : a ≠ []) (hb : b ≠ []) (hc : c ≠ []) (hd : d ≠ [])
    (hE : (e ∈ ancE a ↔ e ∈ ancE b) ∧ (e ∈ ancE c ↔ e ∈ ancE d) ∧ ¬(e ∈ ancE a ↔ e ∈ ancE c))
    (hF : (f ∈ ancE a ↔ f ∈ ancE c) ∧ (f ∈ ancE b ↔ f ∈ ancE d) ∧ ¬(f ∈ ancE a ↔ f ∈ ancE b)) :
    False := by
  simp only [mem_ancE_iff_prefix he0 he1, mem_ancE_iff_prefix hf0 hf1, ha, hb, hc, hd,
    ne_eq, not_false_eq_true] at hE hF
  obtain ⟨e1, e2, e3⟩ := hE
  obtain ⟨f1, f2, f3⟩ := hF
  have nb : ∀ {P Q : Prop}, ¬(P ↔ Q) → ¬P → Q := fun h hp => by
    by_contra hq; exact h ⟨fun x => absurd x hp, fun x => absurd x hq⟩
  have nb' : ∀ {P Q : Prop}, ¬(P ↔ Q) → P → ¬Q := fun h hp hq => h ⟨fun _ => hq, fun _ => hp⟩
  obtain ⟨u, hu1, hu2⟩ : ∃ u, e <+: u ∧ f <+: u := by
    by_cases hea : e <+: a <;> by_cases hfa : f <+: a
    · exact ⟨a, hea, hfa⟩
    · exact ⟨b, e1.mp hea, nb f3 hfa⟩
    · exact ⟨c, nb e3 hea, f1.mp hfa⟩
    · exact ⟨d, e2.mp (nb e3 hea), f2.mp (nb f3 hfa)⟩
  obtain ⟨v, hv1, hv2⟩ : ∃ v, f <+: v ∧ ¬e <+: v := by
    by_cases hea : e <+: a <;> by_cases hfa : f <+: a
    · exact ⟨c, f1.mp hfa, nb' e3 hea⟩
    · exact ⟨d, f2.mp (nb f3 hfa), fun h => nb' e3 hea (e2.mpr h)⟩
    · exact ⟨a, hfa, hea⟩
    · exact ⟨b, nb f3 hfa, fun h => hea (e1.mpr h)⟩
  obtain ⟨w, hw1, hw2⟩ : ∃ w, e <+: w ∧ ¬f <+: w := by
    by_cases hea : e <+: a <;> by_cases hfa : f <+: a
    · exact ⟨b, e1.mp hea, nb' f3 hfa⟩
    · exact ⟨a, hea, hfa⟩
    · exact ⟨d, e2.mp (nb e3 hea), fun h => nb' f3 hfa (f2.mpr h)⟩
    · exact ⟨c, nb e3 hea, fun h => hfa (f1.mpr h)⟩
  rcases prefix_or_prefix hu1 hu2 with k | k
  · exact hv2 (k.trans hv1)
  · exact hw2 (k.trans hw1)

omit [DecidableEq X] in
/- **Four-point comparison, a separating edge.** An edge `f` separating `{a, c}` from `{b, d}`
makes `d(a,b) + d(c,d)` exceed `d(a,c) + d(b,d)` by at least twice its length. -/
theorem four_ge {T : UTree X} {a b c d : List Bool} {ta tb tc td : RTree X}
    (ha : usub T a = some ta) (hb : usub T b = some tb) (hc : usub T c = some tc)
    (hd : usub T d = some td) (hT : ∀ w ∈ utreeEdgeLengths T, 0 ≤ w) {f : List Bool}
    (hf : f ∈ edgesT T)
    (hF : (f ∈ ancE a ↔ f ∈ ancE c) ∧ (f ∈ ancE b ↔ f ∈ ancE d) ∧ ¬(f ∈ ancE a ↔ f ∈ ancE b)) :
    edist T a c + edist T b d + 2 * uw T f ≤ edist T a b + edist T c d := by
  classical
  have na := ne_nil_of_usub ha
  have nb := ne_nil_of_usub hb
  have nc := ne_nil_of_usub hc
  have nd := ne_nil_of_usub hd
  have hedge : ∀ e ∈ edgesT T, e ≠ [] ∧ e ≠ [false] := fun e he => by
    have := (mem_uaddrs_iff T e).mp (List.mem_toFinset.mp he); exact ⟨this.1, this.2.1⟩
  rw [edist_eq_sum_sep ha hb, edist_eq_sum_sep hc hd, edist_eq_sum_sep ha hc,
    edist_eq_sum_sep hb hd, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
    ← Finset.add_sum_erase _ _ hf, ← Finset.add_sum_erase _ _ hf]
  have k1 : uw T f * sep a c f + uw T f * sep b d f + 2 * uw T f =
      uw T f * sep a b f + uw T f * sep c d f := by
    have := sep_term_eq _ _ _ _ hF
    unfold sep
    linear_combination uw T f * this
  have k2 : ∑ e ∈ (edgesT T).erase f, (uw T e * sep a c e + uw T e * sep b d e) ≤
      ∑ e ∈ (edgesT T).erase f, (uw T e * sep a b e + uw T e * sep c d e) := by
    refine Finset.sum_le_sum fun e he => ?_
    obtain ⟨hef, he⟩ := Finset.mem_erase.mp he
    rw [← mul_add, ← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (uw_nonneg hT e)
    unfold sep
    refine sep_term_ge _ _ _ _ fun hE => ?_
    exact no_cross (hedge e he).1 (hedge e he).2 (hedge f hf).1 (hedge f hf).2 na nb nc nd hE hF
  linarith

theorem Cand.mono {T₀ T₁ : UTree X} {S S' : Finset X} {y y₁ : List Bool} (h : Cand T₀ T₁ S y y₁)
    (hS : S ⊆ S') : Cand T₀ T₁ S' y y₁ := by
  rcases h with ⟨x, hx, h1, h2⟩ | ⟨a1, ha1, a2, ha2, w, hw, h1, h2, h3, h4⟩
  · exact Or.inl ⟨x, hS hx, h1, h2⟩
  · exact Or.inr ⟨a1, hS ha1, a2, hS ha2, w, hS hw, h1, h2, h3, h4⟩

theorem spanned_mono {P P' : Finset (List Bool)} {m : List Bool} (h : Spanned P m)
    (hP : P.Nonempty) (hPP : P ⊆ P') : Spanned P' m := by
  intro e x hx hm
  obtain ⟨x₀, hx₀⟩ := hP
  by_cases h0 : e ∈ ancE x₀ ↔ e ∈ ancE x
  · have hm0 : ¬(e ∈ ancE m ↔ e ∈ ancE x₀) := fun k => hm (k.trans h0)
    obtain ⟨x', hx', hne⟩ := h e x₀ hx₀ hm0
    exact ⟨x', hPP hx', fun k => hne (k.trans h0.symm)⟩
  · exact ⟨x₀, hPP hx₀, h0⟩

theorem splitDisj_mono {P Q P' Q' : Finset (List Bool)} (h : SplitDisj P Q) (hP : P' ⊆ P)
    (hQ : Q' ⊆ Q) : SplitDisj P' Q' := fun e x hx x' hx' z hz z' hz' =>
  h e x (hP hx) x' (hP hx') z (hQ hz) z' (hQ hz')

/- Two vertices on either side of an edge, both spanned by a set, split the set. -/
theorem split_of_spanned {P : Finset (List Bool)} {m m' e : List Bool} (h : Spanned P m)
    (h' : Spanned P m') (hP : P.Nonempty) (hmm : ¬(e ∈ ancE m ↔ e ∈ ancE m')) :
    ∃ x ∈ P, ∃ x' ∈ P, ¬(e ∈ ancE x ↔ e ∈ ancE x') := by
  obtain ⟨x, hx⟩ := hP
  by_cases k : e ∈ ancE m ↔ e ∈ ancE x
  · have k' : ¬(e ∈ ancE m' ↔ e ∈ ancE x) := fun k' => hmm (k.trans k'.symm)
    obtain ⟨x', hx', hne⟩ := h' e x hx k'
    exact ⟨x', hx', x, hx, hne⟩
  · obtain ⟨x', hx', hne⟩ := h e x hx k
    exact ⟨x', hx', x, hx, hne⟩

variable (ℓ : ℕ) (M : Finset X → Prop) [DecidablePred M] {T₀ T₁ : UTree X}

/- A clean leaf set is split-disjoint in `T#` from any leaf set of another cluster. -/
theorem splitDisj_of_cleanPiece {S S' : Finset X} {c' : List Bool}
    (hS : CleanPiece ℓ M T₀ T₁ S) (hc' : c' ∈ CR ℓ M T₀) (hS' : S' ⊆ Scl ℓ M T₀ c')
    (hne : ∀ c ∈ CR ℓ M T₀, S ⊆ Scl ℓ M T₀ c → (S.Nonempty) → c ≠ c') (hSn : S.Nonempty) :
    SplitDisj (S.image (uaddr T₁)) (S'.image (uaddr T₁)) := by
  obtain ⟨c, hc, hSc, hcl⟩ := hS
  intro e x hx x' hx' z hz z' hz'
  by_contra h
  simp only [not_or] at h
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨a', ha', rfl⟩ := Finset.mem_image.mp hx'
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hz
  obtain ⟨b', hb', rfl⟩ := Finset.mem_image.mp hz'
  exact hcl e (sep_of_not_iff ha ha' h.1) c' hc' (hne c hc hSc hSn).symm
    ((sep_of_not_iff hb hb' h.2).mono hS')

variable (hpos₀ : ∀ w ∈ utreeEdgeLengths T₀, 0 < w) (hpos₁ : ∀ w ∈ utreeEdgeLengths T₁, 0 < w)
  (hL₀ : ∀ x : X, x ∈ T₀.labels) (hL₁ : ∀ x : X, x ∈ T₁.labels)
  (hnd₀ : T₀.labels.Nodup) (hnd₁ : T₁.labels.Nodup)
  (hMM : ∀ S, M S → ∀ y ∈ S, ∀ z ∈ S,
    edist T₀ (uaddr T₀ y) (uaddr T₀ z) = edist T₁ (uaddr T₁ y) (uaddr T₁ z))

theorem scl_eq_of_sub {S : Finset X} (hS : S.Nonempty) {c c₁ : List Bool}
    (h : S ⊆ Scl ℓ M T₀ c) (h₁ : S ⊆ Scl ℓ M T₀ c₁) : c₁ = c := by
  obtain ⟨x, hx⟩ := hS
  exact (Finset.mem_filter.mp (h₁ hx)).2.symm.trans (Finset.mem_filter.mp (h hx)).2

theorem cand_nonempty {S : Finset X} {y y₁ : List Bool} (h : Cand T₀ T₁ S y y₁) : S.Nonempty := by
  rcases h with ⟨x, hx, -⟩ | ⟨a1, ha1, -⟩
  · exact ⟨x, hx⟩
  · exact ⟨a1, ha1⟩

include hpos₀ hpos₁ hL₀ hL₁ hnd₀ hnd₁ hMM in
/- **A panel from a crossing quartet of witnesses** (the source's §5.6, steps 4–5, with clean test
sets): witnesses `y, z` of one cluster and `y', z'` of another, with an edge of `T#` separating the
images of `y, y'` from those of `z, z'`, give a raw panel with a nonzero gap rooted near `y, y'` or
near `z, z'`, its test sets in the witnesses' clean leaf sets. -/
theorem quartet_panel (hℓ : 3 ≤ ℓ) {c c' : List Bool} (hc : c ∈ CR ℓ M T₀) (hc' : c' ∈ CR ℓ M T₀)
    (hne : c ≠ c') {y z y' z' y₁ z₁ y₁' z₁' : List Bool} {Sy Sz Sy' Sz' : Finset X}
    {Y Z Y' Z' : RTreeU X} (wy : IsWit ℓ M T₀ T₁ c y Sy y₁ Y) (wz : IsWit ℓ M T₀ T₁ c z Sz z₁ Z)
    (wy' : IsWit ℓ M T₀ T₁ c' y' Sy' y₁' Y') (wz' : IsWit ℓ M T₀ T₁ c' z' Sz' z₁' Z')
    {f : List Bool} (hf : f ∈ edgesT T₁)
    (hF : (f ∈ ancE y₁ ↔ f ∈ ancE y₁') ∧ (f ∈ ancE z₁ ↔ f ∈ ancE z₁') ∧
      ¬(f ∈ ancE y₁ ↔ f ∈ ancE z₁)) :
    ∃ R : RawPanel ℓ M T₀ T₁, 0 < |edist T₀ R.y₀ R.z₀ - edist T₁ R.y₁ R.z₁| ∧
      ((((∃ s, R.y₀ = y ++ s ∧ s.length ≤ 2 * ℓ + 1) ∧
          (∃ s, R.z₀ = y' ++ s ∧ s.length ≤ 2 * ℓ + 1)) ∧ PanelIn ℓ M R Sy Sy') ∨
        (((∃ s, R.y₀ = z ++ s ∧ s.length ≤ 2 * ℓ + 1) ∧
          (∃ s, R.z₀ = z' ++ s ∧ s.length ≤ 2 * ℓ + 1)) ∧ PanelIn ℓ M R Sz Sz')) := by
  classical
  have hT₀ : ∀ w ∈ utreeEdgeLengths T₀, 0 ≤ w := fun w hw => (hpos₀ w hw).le
  have hT₁ : ∀ w ∈ utreeEdgeLengths T₁, 0 ≤ w := fun w hw => (hpos₁ w hw).le
  obtain ⟨sy, clY, cy, gy, ly, shy, -⟩ := wy
  obtain ⟨sz, clZ, cz, gz, lz, shz, -⟩ := wz
  obtain ⟨sy', -, cy', gy', ly', shy', -⟩ := wy'
  obtain ⟨sz', -, cz', gz', lz', shz', -⟩ := wz'
  obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hc
  obtain ⟨b, -, rfl⟩ := Finset.mem_image.mp hc'
  have hM := scl_match ℓ M (T₁ := T₁) hL₀ hnd₀ hℓ hMM a
  have hM' := scl_match ℓ M (T₁ := T₁) hL₀ hnd₀ hℓ hMM b
  -- vertices
  obtain ⟨t1, ht1⟩ := Option.isSome_iff_exists.mp (cy.valid hL₀ hL₁).1
  obtain ⟨t2, ht2⟩ := Option.isSome_iff_exists.mp (cz.valid hL₀ hL₁).1
  obtain ⟨t3, ht3⟩ := Option.isSome_iff_exists.mp (cy'.valid hL₀ hL₁).1
  obtain ⟨t4, ht4⟩ := Option.isSome_iff_exists.mp (cz'.valid hL₀ hL₁).1
  obtain ⟨u1, hu1⟩ := Option.isSome_iff_exists.mp (cy.valid hL₀ hL₁).2
  obtain ⟨u2, hu2⟩ := Option.isSome_iff_exists.mp (cz.valid hL₀ hL₁).2
  obtain ⟨u3, hu3⟩ := Option.isSome_iff_exists.mp (cy'.valid hL₀ hL₁).2
  obtain ⟨u4, hu4⟩ := Option.isSome_iff_exists.mp (cz'.valid hL₀ hL₁).2
  -- distances within each cluster match
  have d1 := Cand.vdist hpos₀ hpos₁ hL₀ hL₁ hM (cy.mono sy) (cz.mono sz)
  have d2 := Cand.vdist hpos₀ hpos₁ hL₀ hL₁ hM' (cy'.mono sy') (cz'.mono sz')
  -- no edge of `T⁰` separates `y, y'` from `z, z'`
  have hSD₀ := splitDisj_clusters ℓ M hL₀ hnd₀ (by omega : 1 ≤ ℓ) (a := a) (b := b) hne
  rw [← scl_croot ℓ M hL₀ hnd₀ (by omega), ← scl_croot ℓ M hL₀ hnd₀ (by omega)] at hSD₀
  have k0 := four_le ht1 ht2 ht3 ht4 hT₀ fun e _ ⟨h1, h2, h3⟩ => by
    have spy := spanned_mono (cy.spanned₀ hL₀) ((cand_nonempty cy).image _)
      (Finset.image_subset_image sy)
    have spz := spanned_mono (cz.spanned₀ hL₀) ((cand_nonempty cz).image _)
      (Finset.image_subset_image sz)
    have spy' := spanned_mono (cy'.spanned₀ hL₀) ((cand_nonempty cy').image _)
      (Finset.image_subset_image sy')
    have spz' := spanned_mono (cz'.spanned₀ hL₀) ((cand_nonempty cz').image _)
      (Finset.image_subset_image sz')
    obtain ⟨x, hx, x', hx', hxx⟩ := split_of_spanned spy spz
      (((cand_nonempty cy).mono sy).image _) h3
    obtain ⟨w, hw, w', hw', hww⟩ := split_of_spanned spy' spz'
      (((cand_nonempty cy').mono sy').image _) fun k => h3 (h1.trans (k.trans h2.symm))
    rcases hSD₀ e x hx x' hx' w hw w' hw' with k | k
    · exact hxx k
    · exact hww k
  -- an edge of `T#` separates them
  have k1 := four_ge hu1 hu2 hu3 hu4 hT₁ hf hF
  have hwf : 0 < uw T₁ f := hpos₁ _ (uw_mem (List.mem_toFinset.mp hf))
  have hsum : 0 < (edist T₀ y y' - edist T₁ y₁ y₁') + (edist T₀ z z' - edist T₁ z₁ z₁') := by
    linarith
  -- the leaf sets split-disjoint in both trees
  have sd₀ : ∀ {S S' : Finset X}, S ⊆ Scl ℓ M T₀ (croot ℓ M T₀ a) →
      S' ⊆ Scl ℓ M T₀ (croot ℓ M T₀ b) →
      SplitDisj (S.image (uaddr T₀)) (S'.image (uaddr T₀)) := fun h h' =>
    splitDisj_mono hSD₀ (Finset.image_subset_image h) (Finset.image_subset_image h')
  have sd₁ : ∀ {S S' : Finset X} {y y₁ : List Bool}, Cand T₀ T₁ S y y₁ →
      CleanPiece ℓ M T₀ T₁ S → S ⊆ Scl ℓ M T₀ (croot ℓ M T₀ a) →
      S' ⊆ Scl ℓ M T₀ (croot ℓ M T₀ b) →
      SplitDisj (S.image (uaddr T₁)) (S'.image (uaddr T₁)) := fun hC hcl h h' =>
    splitDisj_of_cleanPiece ℓ M hcl hc' h' (fun c₁ _ h₁ hn => by
      rw [scl_eq_of_sub ℓ M hn h h₁]; exact hne) (cand_nonempty hC)
  rcases lt_or_ge 0 (edist T₀ y y' - edist T₁ y₁ y₁') with hpos | hle
  · obtain ⟨R, hR, hy, hz, hin⟩ := descent ℓ M hpos₀ hpos₁ hL₀ hL₁ hℓ hnd₀ hnd₁
      (fun u hu v hv => hM u (sy hu) v (sy hv)) (fun u hu v hv => hM' u (sy' hu) v (sy' hv))
      (sd₀ sy sy') (sd₁ cy clY sy sy') cy cy' gy ly gy' ly' shy shy' hpos.ne'
    exact ⟨R, lt_of_lt_of_le (abs_pos.mpr hpos.ne') hR, Or.inl ⟨⟨hy, hz⟩, hin⟩⟩
  · have hpos : 0 < edist T₀ z z' - edist T₁ z₁ z₁' := by linarith
    obtain ⟨R, hR, hy, hz, hin⟩ := descent ℓ M hpos₀ hpos₁ hL₀ hL₁ hℓ hnd₀ hnd₁
      (fun u hu v hv => hM u (sz hu) v (sz hv)) (fun u hu v hv => hM' u (sz' hu) v (sz' hv))
      (sd₀ sz sz') (sd₁ cz clZ sz sz') cz cz' gz lz gz' lz' shz shz' hpos.ne'
    exact ⟨R, lt_of_lt_of_le (abs_pos.mpr hpos.ne') hR, Or.inr ⟨⟨hy, hz⟩, hin⟩⟩

end WantedExt.Biology.KestenStigumMaxLikelihoodWanted
