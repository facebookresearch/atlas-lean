/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.KestenStigumMaxLikelihood.LawIdentity

/-!
# Matching test subtrees have the same law

The odd-side sum of a set `A` of leaves of a rooted test subtree expands, by inclusion–exclusion
over the subsets `B ⊆ A`, into the depths `h(B)` of their last common ancestors. The ancestral
edges of the leaves below a fixed one form a chain, so `h(B)` is the depth `h({a, b})` of a pair,
and `2 h({a, b}) = d(y, a) + d(y, b) - d(a, b)`. Matching test subtrees therefore have the same
odd-side sums, the same root-conditioned leaf laws, and the same ancestral-state estimate.
-/

@[expose] public section

namespace WantedExt.Biology.KestenStigumMaxLikelihoodWanted

open MathlibExt.Biology.Phylogenetics.BalancedMinimumEvolution RTreeU

variable {X : Type*} [DecidableEq X]

/-! ### Inclusion–exclusion -/

omit [DecidableEq X] in
theorem odd_ind_eq (C : Finset X) :
    (if Odd C.card then (1 : ℝ) else 0) = -(1 / 2) * (∑ B ∈ C.powerset, (-2 : ℝ) ^ B.card - 1) := by
  have h : ∑ B ∈ C.powerset, (-2 : ℝ) ^ B.card = (-1) ^ C.card := by
    have := Finset.prod_one_add (s := C) (f := fun _ => (-2 : ℝ))
    simp only [Finset.prod_const] at this
    rw [← this]; norm_num
  rw [h]
  split_ifs with hc
  · rw [hc.neg_one_pow]; norm_num
  · rw [(Nat.not_odd_iff_even.mp hc).neg_one_pow]; norm_num

-- The depth of the last common ancestor of `B` within the test subtree at `y` with leaves `S`.
noncomputable def hT (T : UTree X) (y : List Bool) (S B : Finset X) : ℝ :=
  ∑ e ∈ (edgesBelow T y S).filter (fun e => B ⊆ ubelow T e), uw T e

/- The odd-side sum of a set of leaves of a test subtree, by inclusion–exclusion over the
depths of last common ancestors. -/
theorem oddW_testTree_eq {T : UTree X} (hnd : T.labels.Nodup) {y : List Bool} {t : RTree X}
    (hy : usub T y = some t) {S : Finset X} {R : RTreeU X} (hR : prune S t = some R)
    (hS : R.labels.toFinset = S) {A : Finset X} (hA : A ⊆ S) :
    oddW (edgesU R) A =
      -(1 / 2) * ∑ B ∈ A.powerset, if B = ∅ then 0 else (-2 : ℝ) ^ B.card * hT T y S B := by
  rw [oddW_prune hR hA, sum_raddrs_testTree hnd hy hR hS hA]
  have hB : ∀ B : Finset X, (if B = ∅ then (0 : ℝ) else (-2 : ℝ) ^ B.card * hT T y S B) =
      ∑ e ∈ edgesBelow T y S,
        (if B = ∅ then 0 else if B ⊆ ubelow T e then (-2 : ℝ) ^ B.card * uw T e else 0) := by
    intro B
    split_ifs with h
    · simp
    · simp only [hT, Finset.sum_filter, Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      split_ifs <;> ring
  simp only [hB]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  have key : (if Odd (A ∩ ubelow T e).card then uw T e else 0) =
      (if Odd (A ∩ ubelow T e).card then (1 : ℝ) else 0) * uw T e := by split_ifs <;> ring
  rw [key, odd_ind_eq]
  have hsplit : ∑ B ∈ (A ∩ ubelow T e).powerset, (-2 : ℝ) ^ B.card - 1 =
      ∑ B ∈ A.powerset, if B = ∅ then 0 else if B ⊆ ubelow T e then (-2 : ℝ) ^ B.card else 0 := by
    have hps : (A ∩ ubelow T e).powerset = A.powerset.filter (· ⊆ ubelow T e) := by
      ext B; simp [Finset.subset_inter_iff]
    rw [hps, Finset.sum_filter]
    rw [← Finset.sum_erase_add _ _ (Finset.empty_mem_powerset A)]
    rw [← Finset.sum_erase_add _ _ (Finset.empty_mem_powerset A)]
    simp only [Finset.empty_subset, ite_true, Finset.card_empty, pow_zero, add_sub_cancel_right]
    rw [add_zero]
    refine Finset.sum_congr rfl fun B hB => ?_
    simp [Finset.ne_of_mem_erase hB]
  rw [hsplit]
  simp only [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun B _ => ?_
  split_ifs <;> ring

/-! ### Depths of last common ancestors -/

-- The edges of the test subtree at `y` with leaves `S` above every leaf of `B`.
def Fset (T : UTree X) (y : List Bool) (S B : Finset X) : Finset (List Bool) :=
  (edgesBelow T y S).filter fun e => B ⊆ ubelow T e

theorem hT_eq_sum_Fset (T : UTree X) (y : List Bool) (S B : Finset X) :
    hT T y S B = ∑ e ∈ Fset T y S B, uw T e := rfl

theorem Fset_anti (T : UTree X) (y : List Bool) (S : Finset X) {B B' : Finset X}
    (h : B ⊆ B') : Fset T y S B' ⊆ Fset T y S B := fun e he => by
  simp only [Fset, Finset.mem_filter] at he ⊢
  exact ⟨he.1, h.trans he.2⟩

theorem ne_nil_of_mem_edgesBelow {T : UTree X} {y : List Bool} {S : Finset X} {e : List Bool}
    (hy : y ≠ []) (he : e ∈ edgesBelow T y S) : e ≠ [] := by
  obtain ⟨hye, -⟩ := mem_edgesBelow_iff.mp he
  intro h; rw [h] at hye; exact hy (List.prefix_nil.mp hye)

/- The sets of edges above pairs `{a, b}` and `{a, c}` are nested. -/
theorem Fset_pair_total {T : UTree X} (hnd : T.labels.Nodup) {y : List Bool} (hy : y ≠ [])
    {S : Finset X} (hS : ∀ x ∈ S, x ∈ T.labels) {a b c : X} (ha : a ∈ S) (hb : b ∈ S)
    (hc : c ∈ S) :
    Fset T y S {a, b} ⊆ Fset T y S {a, c} ∨ Fset T y S {a, c} ⊆ Fset T y S {a, b} := by
  by_contra hcon
  push Not at hcon
  obtain ⟨h1, h2⟩ := hcon
  obtain ⟨e1, he1, hne1⟩ := Finset.not_subset.mp h1
  obtain ⟨e2, he2, hne2⟩ := Finset.not_subset.mp h2
  simp only [Fset, Finset.mem_filter, Finset.insert_subset_iff, Finset.singleton_subset_iff]
    at he1 he2 hne1 hne2
  have h10 := ne_nil_of_mem_edgesBelow hy he1.1
  have h20 := ne_nil_of_mem_edgesBelow hy he2.1
  have ha1 := (mem_ubelow_iff hnd (hS a ha) h10).mp he1.2.1
  have ha2 := (mem_ubelow_iff hnd (hS a ha) h20).mp he2.2.1
  rcases prefix_or_prefix ha1 ha2 with h12 | h21
  · have hc2 := (mem_ubelow_iff hnd (hS c hc) h20).mp he2.2.2
    exact hne1 ⟨he1.1, he1.2.1, (mem_ubelow_iff hnd (hS c hc) h10).mpr (h12.trans hc2)⟩
  · have hb1 := (mem_ubelow_iff hnd (hS b hb) h10).mp he1.2.2
    exact hne2 ⟨he2.1, he2.2.1, (mem_ubelow_iff hnd (hS b hb) h20).mpr (h21.trans hb1)⟩

/- The edges above a nonempty set of leaves are those above a pair of them. -/
theorem exists_Fset_eq_pair {T : UTree X} (hnd : T.labels.Nodup) {y : List Bool} (hy : y ≠ [])
    {S : Finset X} (hS : ∀ x ∈ S, x ∈ T.labels) {B : Finset X} (hBS : B ⊆ S)
    (hB : B.Nonempty) : ∃ a ∈ B, ∃ b ∈ B, Fset T y S B = Fset T y S {a, b} := by
  obtain ⟨a, ha⟩ := hB
  obtain ⟨b, hb, hmin⟩ := Finset.exists_min_image B (fun b => (Fset T y S {a, b}).card) ⟨a, ha⟩
  refine ⟨a, ha, b, hb, le_antisymm (Fset_anti T y S (by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact ha
    · exact hb)) ?_⟩
  intro e he
  simp only [Fset, Finset.mem_filter] at he ⊢
  refine ⟨he.1, fun c hc => ?_⟩
  have hsub : Fset T y S {a, b} ⊆ Fset T y S {a, c} := by
    rcases Fset_pair_total hnd hy hS (hBS ha) (hBS hb) (hBS hc) with h | h
    · exact h
    · have hcard := hmin c hc
      exact (Finset.eq_of_subset_of_card_le h hcard).symm ▸ le_rfl
  have := hsub (by simp only [Fset, Finset.mem_filter]; exact he)
  simp only [Fset, Finset.mem_filter] at this
  exact this.2 (by simp)

theorem length_two_le_of_mem_edgesBelow {T : UTree X} {y : List Bool} {S : Finset X}
    {e : List Bool} (hy : y ≠ []) (he : e ∈ edgesBelow T y S) : 2 ≤ e.length := by
  obtain ⟨hye, hne, -⟩ := mem_edgesBelow_iff.mp he
  have h1 : 1 ≤ y.length := List.length_pos_of_ne_nil hy
  have h2 : y.length < e.length :=
    lt_of_le_of_ne hye.length_le fun h => hne (hye.eq_of_length h).symm
  omega

theorem uaddr_ne_nil (T : UTree X) (x : X) : uaddr T x ≠ [] := by
  unfold uaddr; split <;> simp

theorem ancE_subset_of_prefix {y w : List Bool} (hy : y ≠ []) (hw : w ≠ []) (h : y <+: w) :
    ancE y ⊆ ancE w := fun e he => by
  obtain ⟨hey, he0, he1⟩ := (mem_ancE_iff hy).mp he
  exact (mem_ancE_iff hw).mpr ⟨hey.trans h, he0, he1⟩

theorem Fset_pair_eq {T : UTree X} (hnd : T.labels.Nodup) {y : List Bool} (hy : y ≠ [])
    {S : Finset X} (hS : ∀ x ∈ S, x ∈ T.labels ∧ y <+: uaddr T x) {a b : X} (ha : a ∈ S)
    (hb : b ∈ S) :
    Fset T y S {a, b} = (ancE (uaddr T a) ∩ ancE (uaddr T b)) \ ancE y := by
  ext e
  simp only [Fset, Finset.mem_filter, Finset.insert_subset_iff, Finset.singleton_subset_iff,
    Finset.mem_sdiff, Finset.mem_inter]
  constructor
  · rintro ⟨he, hae, hbe⟩
    have he0 := ne_nil_of_mem_edgesBelow hy he
    have he2 := length_two_le_of_mem_edgesBelow hy he
    have he1 : e ≠ [false] := fun h => by rw [h] at he2; simp at he2
    refine ⟨⟨(mem_ancE_iff (uaddr_ne_nil T a)).mpr ⟨(mem_ubelow_iff hnd (hS a ha).1 he0).mp hae,
      he0, he1⟩, (mem_ancE_iff (uaddr_ne_nil T b)).mpr
      ⟨(mem_ubelow_iff hnd (hS b hb).1 he0).mp hbe, he0, he1⟩⟩,
      notMem_ancE_of_edgesBelow he⟩
  · rintro ⟨⟨hea, heb⟩, hny⟩
    obtain ⟨hea', he0, he1⟩ := (mem_ancE_iff (uaddr_ne_nil T a)).mp hea
    obtain ⟨heb', -, -⟩ := (mem_ancE_iff (uaddr_ne_nil T b)).mp heb
    have hye : y <+: e ∧ e ≠ y := by
      rcases prefix_or_prefix hea' (hS a ha).2 with hey | hye
      · exact absurd ((mem_ancE_iff hy).mpr ⟨hey, he0, he1⟩) hny
      · refine ⟨hye, fun h => hny ?_⟩
        rw [h]; exact (mem_ancE_iff hy).mpr ⟨List.prefix_refl _, h ▸ he0, h ▸ he1⟩
    exact ⟨mem_edgesBelow_iff.mpr ⟨hye.1, hye.2, a, ha, hea'⟩,
      (mem_ubelow_iff hnd (hS a ha).1 he0).mpr hea', (mem_ubelow_iff hnd (hS b hb).1 he0).mpr heb'⟩

/- **The depth of the last common ancestor of two leaves** of a test subtree:
`2 h({a, b}) = d(y, a) + d(y, b) - d(a, b)`. -/
theorem two_mul_hT_pair {T : UTree X} (hnd : T.labels.Nodup) {y : List Bool} (hy : y ≠ [])
    {S : Finset X} (hS : ∀ x ∈ S, x ∈ T.labels ∧ y <+: uaddr T x) {a b : X} (ha : a ∈ S)
    (hb : b ∈ S) :
    2 * hT T y S {a, b} = edist T y (uaddr T a) + edist T y (uaddr T b) -
      edist T (uaddr T a) (uaddr T b) := by
  set Y := ancE y
  set P := ancE (uaddr T a)
  set Q := ancE (uaddr T b)
  have hYP : Y ⊆ P := ancE_subset_of_prefix hy (uaddr_ne_nil T a) (hS a ha).2
  have hYQ : Y ⊆ Q := ancE_subset_of_prefix hy (uaddr_ne_nil T b) (hS b hb).2
  have e1 : edist T y (uaddr T a) = ∑ e ∈ P \ Y, uw T e := by
    unfold edist pathE
    rw [symmDiff_def, Finset.sdiff_eq_empty_iff_subset.mpr hYP,
      Finset.empty_union]
  have e2 : edist T y (uaddr T b) = ∑ e ∈ Q \ Y, uw T e := by
    unfold edist pathE
    rw [symmDiff_def, Finset.sdiff_eq_empty_iff_subset.mpr hYQ,
      Finset.empty_union]
  have e3 : edist T (uaddr T a) (uaddr T b) = ∑ e ∈ symmDiff (P \ Y) (Q \ Y), uw T e := by
    unfold edist pathE
    congr 1
    ext e
    have hp : e ∈ Y → e ∈ P := fun h => hYP h
    have hq : e ∈ Y → e ∈ Q := fun h => hYQ h
    simp only [Finset.mem_symmDiff, Finset.mem_sdiff]
    tauto
  rw [hT_eq_sum_Fset, Fset_pair_eq hnd hy hS ha hb, e1, e2, e3]
  have hinter : (P ∩ Q) \ Y = (P \ Y) ∩ (Q \ Y) := by ext e; simp; tauto
  rw [hinter]
  have hsd : ∑ e ∈ symmDiff (P \ Y) (Q \ Y), uw T e =
      ∑ e ∈ (P \ Y) ∪ (Q \ Y), uw T e - ∑ e ∈ (P \ Y) ∩ (Q \ Y), uw T e := by
    have hdisj : Disjoint (symmDiff (P \ Y) (Q \ Y)) ((P \ Y) ∩ (Q \ Y)) := by
      rw [Finset.disjoint_left]; intro e h1 h2
      simp only [Finset.mem_symmDiff, Finset.mem_inter] at h1 h2; tauto
    have hu : (P \ Y) ∪ (Q \ Y) = symmDiff (P \ Y) (Q \ Y) ∪ ((P \ Y) ∩ (Q \ Y)) := by
      ext e; simp only [Finset.mem_union, Finset.mem_symmDiff, Finset.mem_inter]; tauto
    rw [hu, Finset.sum_union hdisj]; ring
  rw [hsd]
  have := Finset.sum_union_inter (s₁ := P \ Y) (s₂ := Q \ Y) (f := uw T)
  linarith

/-! ### Matching test subtrees -/

theorem edgesBelow_subset_uaddrs {T : UTree X} {y : List Bool} (hy : y ≠ []) {S : Finset X}
    (hS : ∀ x ∈ S, x ∈ T.labels ∧ y <+: uaddr T x) : edgesBelow T y S ⊆ (uaddrs T).toFinset := by
  intro e he
  have he0 := ne_nil_of_mem_edgesBelow hy he
  have he2 := length_two_le_of_mem_edgesBelow hy he
  obtain ⟨-, -, x, hx, hex⟩ := mem_edgesBelow_iff.mp he
  refine List.mem_toFinset.mpr ((mem_uaddrs_iff T e).mpr ⟨he0, fun h => by
    rw [h] at he2; simp at he2, usub_isSome_of_prefix hex he0 (by
      rw [usub_uaddr (hS x hx).1]; rfl)⟩)

theorem hT_le_pair {T : UTree X} (hT0 : ∀ w ∈ utreeEdgeLengths T, 0 ≤ w) {y : List Bool}
    (hy : y ≠ []) {S : Finset X} (hS : ∀ x ∈ S, x ∈ T.labels ∧ y <+: uaddr T x)
    {B B' : Finset X} (h : B ⊆ B') : hT T y S B' ≤ hT T y S B := by
  rw [hT_eq_sum_Fset, hT_eq_sum_Fset]
  refine Finset.sum_le_sum_of_subset_of_nonneg (Fset_anti T y S h) fun e he _ => ?_
  have : e ∈ edgesBelow T y S := (Finset.mem_filter.mp he).1
  exact hT0 _ (uw_mem (List.mem_toFinset.mp (edgesBelow_subset_uaddrs hy hS this)))

theorem matching_symm {T T' : UTree X} {y y' : List Bool} {S : Finset X}
    (h : Matching T T' y y' S) : Matching T' T y' y S :=
  ⟨fun a ha b hb => (h.1 a ha b hb).symm, fun a ha => (h.2 a ha).symm⟩

theorem hT_le_of_matching {T T' : UTree X} (hnd : T.labels.Nodup)
    (hT0' : ∀ w ∈ utreeEdgeLengths T', 0 ≤ w) {y y' : List Bool} (hy : y ≠ []) (hy' : y' ≠ [])
    {S : Finset X} (hS : ∀ x ∈ S, x ∈ T.labels ∧ y <+: uaddr T x)
    (hS' : ∀ x ∈ S, x ∈ T'.labels ∧ y' <+: uaddr T' x) (hnd' : T'.labels.Nodup)
    (hm : Matching T T' y y' S) {B : Finset X} (hBS : B ⊆ S) (hB : B.Nonempty) :
    hT T' y' S B ≤ hT T y S B := by
  obtain ⟨a, ha, b, hb, hF⟩ := exists_Fset_eq_pair hnd hy (fun x hx => (hS x hx).1) hBS hB
  have h1 : hT T y S B = hT T y S {a, b} := by rw [hT_eq_sum_Fset, hF]; rfl
  have h2 : 2 * hT T y S {a, b} = 2 * hT T' y' S {a, b} := by
    rw [two_mul_hT_pair hnd hy hS (hBS ha) (hBS hb), two_mul_hT_pair hnd' hy' hS' (hBS ha) (hBS hb),
      hm.2 a (hBS ha), hm.2 b (hBS hb), hm.1 a (hBS ha) b (hBS hb)]
  have h3 : hT T' y' S B ≤ hT T' y' S {a, b} := hT_le_pair hT0' hy' hS' (by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact ha
    · exact hb)
  linarith

/- **Matching test subtrees have the same odd-side sums.** -/
theorem oddW_eq_of_matching {T T' : UTree X} (hnd : T.labels.Nodup) (hnd' : T'.labels.Nodup)
    (hT0 : ∀ w ∈ utreeEdgeLengths T, 0 ≤ w) (hT0' : ∀ w ∈ utreeEdgeLengths T', 0 ≤ w)
    {y y' : List Bool} {S : Finset X} {t t' : RTree X} {R R' : RTreeU X}
    (hy : usub T y = some t) (hy' : usub T' y' = some t')
    (hR : prune S t = some R) (hR' : prune S t' = some R')
    (hS : R.labels.toFinset = S) (hS' : R'.labels.toFinset = S)
    (hm : Matching T T' y y' S) {A : Finset X} (hA : A ⊆ S) :
    oddW (edgesU R) A = oddW (edgesU R') A := by
  have bY := below_of_prune hnd hy hR hS
  have bY' := below_of_prune hnd' hy' hR' hS'
  have hy0 := ne_nil_of_usub hy
  have hy0' := ne_nil_of_usub hy'
  rw [oddW_testTree_eq hnd hy hR hS hA, oddW_testTree_eq hnd' hy' hR' hS' hA]
  congr 1
  refine Finset.sum_congr rfl fun B hB => ?_
  split_ifs with h0
  · rfl
  · have hBS : B ⊆ S := (Finset.mem_powerset.mp hB).trans hA
    have hne : B.Nonempty := Finset.nonempty_iff_ne_empty.mpr h0
    rw [le_antisymm (hT_le_of_matching hnd' hT0 hy0' hy0 bY' bY hnd (matching_symm hm) hBS hne)
      (hT_le_of_matching hnd hT0' hy0 hy0' bY bY' hnd' hm hBS hne)]

omit [DecidableEq X] in
theorem chi_projS [DecidableEq X] (S A : Finset X) (σ : X → Bool) :
    chi A (projS S σ) = (-1) ^ (A \ S).card * chi (A ∩ S) σ := by
  unfold chi
  rw [← Finset.prod_sdiff (Finset.inter_subset_left : A ∩ S ⊆ A)]
  have h1 : ∏ x ∈ A \ (A ∩ S), spin (projS S σ x) = (-1) ^ (A \ S).card := by
    rw [Finset.sdiff_inter_self_left, ← Finset.prod_const]
    refine Finset.prod_congr rfl fun x hx => ?_
    simp [projS, (Finset.mem_sdiff.mp hx).2, spin]
  have h2 : ∏ x ∈ A ∩ S, spin (projS S σ x) = ∏ x ∈ A ∩ S, spin (σ x) :=
    Finset.prod_congr rfl fun x hx => by simp [projS, (Finset.mem_inter.mp hx).2]
  rw [h1, h2]

-- Only the proof uses `Fintype X`.
set_option linter.unusedFintypeInType false in
/- **Matching test subtrees have the same root-conditioned leaf laws.** -/
theorem margU_eq_of_matching [Fintype X] {T T' : UTree X} (hnd : T.labels.Nodup)
    (hnd' : T'.labels.Nodup) (hT0 : ∀ w ∈ utreeEdgeLengths T, 0 ≤ w)
    (hT0' : ∀ w ∈ utreeEdgeLengths T', 0 ≤ w) {y y' : List Bool} {S : Finset X}
    {t t' : RTree X} {R R' : RTreeU X} (hy : usub T y = some t) (hy' : usub T' y' = some t')
    (hR : prune S t = some R) (hR' : prune S t' = some R')
    (hS : R.labels.toFinset = S) (hS' : R'.labels.toFinset = S)
    (hm : Matching T T' y y' S) (c : Bool) : margU R c = margU R' c := by
  have hlen : ∀ w ∈ R.lengths, 0 ≤ w := fun w hw =>
    hT0 w (usub_lengths_subset hy w (prune_lengths_subset hR w hw))
  have hlen' : ∀ w ∈ R'.lengths, 0 ≤ w := fun w hw =>
    hT0' w (usub_lengths_subset hy' w (prune_lengths_subset hR' w hw))
  have hndR := prune_labels_nodup hR (usub_labels_nodup hnd hy)
  have hndR' := prune_labels_nodup hR' (usub_labels_nodup hnd' hy')
  refine pmf_ext_of_chi fun A => ?_
  simp only [margU, pmfExp_map, Function.comp_def, hS, hS', chi_projS, pmfExp_const_mul]
  rw [pmfExp_lawU_chi R hlen hndR _ (hS ▸ Finset.inter_subset_right),
    pmfExp_lawU_chi R' hlen' hndR' _ (hS' ▸ Finset.inter_subset_right),
    oddW_eq_of_matching hnd hnd' hT0 hT0' hy hy' hR hR' hS hS' hm Finset.inter_subset_right]

-- Only the proof uses `Fintype X`.
set_option linter.unusedFintypeInType false in
/- **Matching test subtrees have the same ancestral-state estimate.** -/
theorem sHat_eq_of_matching [Fintype X] {T T' : UTree X} (hnd : T.labels.Nodup)
    (hnd' : T'.labels.Nodup) (hT0 : ∀ w ∈ utreeEdgeLengths T, 0 ≤ w)
    (hT0' : ∀ w ∈ utreeEdgeLengths T', 0 ≤ w) {y y' : List Bool} {S : Finset X}
    {t t' : RTree X} {R R' : RTreeU X} (hy : usub T y = some t) (hy' : usub T' y' = some t')
    (hR : prune S t = some R) (hR' : prune S t' = some R')
    (hS : R.labels.toFinset = S) (hS' : R'.labels.toFinset = S)
    (hm : Matching T T' y y' S) : sHat R = sHat R' := by
  funext σ
  simp only [sHat, hS, hS', margU_eq_of_matching hnd hnd' hT0 hT0' hy hy' hR hR' hS hS' hm]

end WantedExt.Biology.KestenStigumMaxLikelihoodWanted
