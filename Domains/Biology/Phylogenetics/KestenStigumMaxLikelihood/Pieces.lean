/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.KestenStigumMaxLikelihood.Extraction

/-!
# Pieces of green clusters

The green-pruned subtree at a vertex `w` below a green vertex `p` holds exactly the leaves of the
pruned subtree at `p` that lie below `w`, as long as it holds one of them. Below any vertex of a
cluster, within `2ℓ` levels, there is a leaf of the cluster or there are at least `2^ℓ - 1`
incomparable green vertices on an `ℓ`-level.
-/

@[expose] public section

namespace WantedExt.Biology.KestenStigumMaxLikelihoodWanted

open MathlibExt.Biology.Phylogenetics.BalancedMinimumEvolution

variable {X : Type*} [DecidableEq X] (ℓ : ℕ) (M : Finset X → Prop) [DecidablePred M]

theorem gpA_labels_below {T : UTree X} (hnd : T.labels.Nodup) {w : List Bool} {Q : RTreeU X}
    (h : gpA ℓ M T w = some Q) {x : X} (hx : x ∈ Q.labels) :
    x ∈ T.labels ∧ w <+: uaddr T x := by
  obtain ⟨t, ht, hg⟩ : ∃ t, usub T w = some t ∧ gp ℓ M (offs ℓ w.length) t = some Q := by
    simp only [gpA] at h
    rcases ht : usub T w with _ | t
    · rw [ht] at h; simp at h
    · rw [ht] at h; exact ⟨t, rfl, h⟩
  have hxt : x ∈ rtreeLeafset t := gp_labels_subset hg (List.mem_toFinset.mpr hx)
  have hw0 := ne_nil_of_usub ht
  have hxl : x ∈ T.labels := by
    have := ubelow_subset_labels T w (by rw [ubelow_of_usub ht]; exact hxt)
    simpa [labelSet] using this
  exact ⟨hxl, (mem_ubelow_iff hnd hxl hw0).mp (by rw [ubelow_of_usub ht]; exact hxt)⟩

/- **Descending in a pruned subtree**: a leaf of the pruned subtree at `p` lying below `p ++ s`
is a leaf of the pruned subtree at `p ++ s`, whose leaves are leaves of the one at `p`. -/
theorem gpA_desc (hℓ : 1 ≤ ℓ) {T : UTree X} (hnd : T.labels.Nodup) (s : List Bool) :
    ∀ {p : List Bool} {P : RTreeU X}, gpA ℓ M T p = some P → ∀ {x : X}, x ∈ P.labels →
      p ++ s <+: uaddr T x → ∃ Q, gpA ℓ M T (p ++ s) = some Q ∧ x ∈ Q.labels ∧
        ∀ y ∈ Q.labels, y ∈ P.labels := by
  induction s with
  | nil => intro p P h x hx _; exact ⟨P, by simpa using h, hx, fun _ h => h⟩
  | cons b s ih =>
    intro p P h x hx hpx
    obtain ⟨t, ht⟩ : ∃ t, usub T p = some t := by
      simp only [gpA] at h
      rcases ht : usub T p with _ | t
      · rw [ht] at h; simp at h
      · exact ⟨t, rfl⟩
    have hxl := (gpA_labels_below ℓ M hnd h hx).1
    have k0 : p ++ [b] <+: p ++ b :: s := by
      simp
    have hpb : p ++ [b] <+: uaddr T x := k0.trans hpx
    -- `p` is not a leaf, since `x` lies strictly below it
    rcases t with y | ⟨a, l, c, r⟩
    · exfalso
      have e := eq_of_leaf_prefix ht ((List.prefix_append p [b]).trans hpb)
        (by rw [usub_uaddr hxl]; rfl)
      rw [e] at hpb
      have := hpb.length_le
      simp at this
    · have hcomb : comb a (gpA ℓ M T (p ++ [false])) c (gpA ℓ M T (p ++ [true])) = some P := by
        rw [gpA_node (M := M) hℓ ht] at h
        split_ifs at h
        · exact (Option.filter_eq_some_iff.mp h).1
        · exact h
      have hlab := oLabels_comb a c (gpA ℓ M T (p ++ [false])) (gpA ℓ M T (p ++ [true]))
      rw [hcomb, oLabels_some] at hlab
      -- `x` is a leaf of the pruned subtree at the child `p ++ [b]`
      obtain ⟨Q1, hQ1, hxQ1⟩ : ∃ Q1, gpA ℓ M T (p ++ [b]) = some Q1 ∧ x ∈ Q1.labels := by
        rw [hlab] at hx
        rcases List.mem_append.mp hx with hx' | hx'
        · cases b
          · rcases hq : gpA ℓ M T (p ++ [false]) with _ | q
            · rw [hq] at hx'; simp at hx'
            · rw [hq] at hx'; exact ⟨q, rfl, hx'⟩
          · exfalso
            rcases hq : gpA ℓ M T (p ++ [false]) with _ | q
            · rw [hq] at hx'; simp at hx'
            · rw [hq] at hx'
              have := (gpA_labels_below ℓ M hnd hq hx').2
              exact absurd (prefix_singleton_eq hpb this) (by decide)
        · cases b
          · exfalso
            rcases hq : gpA ℓ M T (p ++ [true]) with _ | q
            · rw [hq] at hx'; simp at hx'
            · rw [hq] at hx'
              have := (gpA_labels_below ℓ M hnd hq hx').2
              exact absurd (prefix_singleton_eq hpb this) (by decide)
          · rcases hq : gpA ℓ M T (p ++ [true]) with _ | q
            · rw [hq] at hx'; simp at hx'
            · rw [hq] at hx'; exact ⟨q, rfl, hx'⟩
      have hsub1 : ∀ y ∈ Q1.labels, y ∈ P.labels := fun y hy => by
        rw [hlab]
        cases b
        · exact List.mem_append_left _ (by simp [hQ1, oLabels, hy])
        · exact List.mem_append_right _ (by simp [hQ1, oLabels, hy])
      obtain ⟨Q, hQ, hxQ, hsub⟩ := ih hQ1 hxQ1 (by simpa using hpx)
      exact ⟨Q, by simpa using hQ, hxQ, fun y hy => hsub1 y (hsub y hy)⟩

theorem incomp_children {w s s' : List Bool} : Incomp (w ++ false :: s) (w ++ true :: s') := by
  have kf : w ++ [false] <+: w ++ false :: s := ⟨s, by simp⟩
  have kt : w ++ [true] <+: w ++ true :: s' := ⟨s', by simp⟩
  constructor
  · intro h
    exact absurd (prefix_singleton_eq (kf.trans h) kt) (by decide)
  · intro h
    exact absurd (prefix_singleton_eq (kt.trans h) kf) (by decide)

/- The candidates on a level: either a leaf of the pruned subtree within `j` levels below `w`,
or at least `cnt W j` incomparable vertices exactly `j` levels below `w` whose pruned subtrees hold
leaves of `W` only (for `j` at most the number of levels to the next `ℓ`-level). -/
theorem lv_cands (hℓ : 1 ≤ ℓ) {T : UTree X} (hnd : T.labels.Nodup) (j : ℕ) :
    ∀ {w : List Bool} {W : RTreeU X}, gpA ℓ M T w = some W → j ≤ offs ℓ w.length →
      (∃ x ∈ W.labels, ∃ s, uaddr T x = w ++ s ∧ s.length < j) ∨
      ∃ F : Finset (List Bool), cnt W j ≤ F.card ∧ ∀ y ∈ F, (∃ s, y = w ++ s ∧ s.length = j) ∧
        (∃ Y, gpA ℓ M T y = some Y ∧ ∀ x ∈ Y.labels, x ∈ W.labels) ∧
        ∀ y' ∈ F, y ≠ y' → Incomp y y' := by
  induction j with
  | zero =>
    intro w W h _
    right
    refine ⟨{w}, by simp [cnt_zero], fun y hy => ?_⟩
    rw [Finset.mem_singleton] at hy; subst hy
    exact ⟨⟨[], by simp, rfl⟩, ⟨W, h, fun _ h => h⟩, fun y' hy' hne => by
      rw [Finset.mem_singleton] at hy'; exact absurd hy'.symm hne⟩
  | succ j ih =>
    intro w W h hj
    obtain ⟨t, ht⟩ : ∃ t, usub T w = some t := by
      simp only [gpA] at h
      rcases ht : usub T w with _ | t
      · rw [ht] at h; simp at h
      · exact ⟨t, rfl⟩
    rcases t with x | ⟨a, l, c, r⟩
    · left
      simp only [gpA, ht, Option.bind_some, gp, Option.some.injEq] at h
      subst h
      refine ⟨x, by simp [RTreeU.labels, RTreeU.leaves], [], ?_, by simp⟩
      have hxb : x ∈ ubelow T w := by
        rw [ubelow_of_usub ht]; simp [rtreeLeafset, RTree.leaves]
      have hxl : x ∈ T.labels := by
        have := ubelow_subset_labels T w hxb; simpa [labelSet] using this
      have hp := (mem_ubelow_iff hnd hxl (ne_nil_of_usub ht)).mp hxb
      rw [eq_of_leaf_prefix ht hp (by rw [usub_uaddr hxl]; rfl)]; simp
    · have hcomb : comb a (gpA ℓ M T (w ++ [false])) c (gpA ℓ M T (w ++ [true])) = some W := by
        rw [gpA_node (M := M) hℓ ht] at h
        split_ifs at h
        · exact (Option.filter_eq_some_iff.mp h).1
        · exact h
      have hj' : ∀ b : Bool, j ≤ offs ℓ (w ++ [b]).length := fun b => by
        rw [List.length_append, List.length_singleton, offs_succ hℓ]
        unfold nextR; split_ifs with h1 <;> [omega; omega]
      -- lifting the results for a child
      have liftL : ∀ (b : Bool) (Wb : RTreeU X), gpA ℓ M T (w ++ [b]) = some Wb →
          (∀ x ∈ Wb.labels, x ∈ W.labels) →
          (∃ x ∈ Wb.labels, ∃ s, uaddr T x = w ++ [b] ++ s ∧ s.length < j) →
          ∃ x ∈ W.labels, ∃ s, uaddr T x = w ++ s ∧ s.length < j + 1 := by
        rintro b Wb - hsub ⟨x, hx, s, hs, hl⟩
        exact ⟨x, hsub x hx, b :: s, by rw [hs]; simp, by simp; omega⟩
      have liftF : ∀ (b : Bool) (Wb : RTreeU X) (F : Finset (List Bool)),
          (∀ x ∈ Wb.labels, x ∈ W.labels) →
          (∀ y ∈ F, (∃ s, y = w ++ [b] ++ s ∧ s.length = j) ∧
            (∃ Y, gpA ℓ M T y = some Y ∧ ∀ x ∈ Y.labels, x ∈ Wb.labels) ∧
            ∀ y' ∈ F, y ≠ y' → Incomp y y') →
          ∀ y ∈ F, (∃ s, y = w ++ s ∧ s.length = j + 1) ∧
            (∃ Y, gpA ℓ M T y = some Y ∧ ∀ x ∈ Y.labels, x ∈ W.labels) := by
        intro b Wb F hsub hF y hy
        obtain ⟨⟨s, hs, hl⟩, ⟨Y, hY, hYs⟩, -⟩ := hF y hy
        exact ⟨⟨b :: s, by rw [hs]; simp, by simp [hl]⟩, ⟨Y, hY, fun x hx => hsub x (hYs x hx)⟩⟩
      rcases h0 : gpA ℓ M T (w ++ [false]) with _ | W0 <;>
        rcases h1 : gpA ℓ M T (w ++ [true]) with _ | W1 <;> rw [h0, h1] at hcomb
      · simp [comb] at hcomb
      · -- only the right child
        simp only [comb, Option.some.injEq] at hcomb; subst hcomb
        have hsub : ∀ x ∈ W1.labels, x ∈ (RTreeU.unary c W1).labels := fun x hx => by
          simpa [RTreeU.labels_unary] using hx
        rcases ih h1 (hj' true) with hl | ⟨F, hc, hF⟩
        · left; exact liftL true W1 h1 hsub hl
        · right
          refine ⟨F, by simpa [cnt] using hc, fun y hy => ?_⟩
          obtain ⟨k1, k2⟩ := liftF true W1 F hsub hF y hy
          exact ⟨k1, k2, (hF y hy).2.2⟩
      · -- only the left child
        simp only [comb, Option.some.injEq] at hcomb; subst hcomb
        have hsub : ∀ x ∈ W0.labels, x ∈ (RTreeU.unary a W0).labels := fun x hx => by
          simpa [RTreeU.labels_unary] using hx
        rcases ih h0 (hj' false) with hl | ⟨F, hc, hF⟩
        · left; exact liftL false W0 h0 hsub hl
        · right
          refine ⟨F, by simpa [cnt] using hc, fun y hy => ?_⟩
          obtain ⟨k1, k2⟩ := liftF false W0 F hsub hF y hy
          exact ⟨k1, k2, (hF y hy).2.2⟩
      · -- both children
        simp only [comb, Option.some.injEq] at hcomb; subst hcomb
        have hsub0 : ∀ x ∈ W0.labels, x ∈ (RTreeU.node a W0 c W1).labels := fun x hx => by
          simp [RTreeU.labels_node, hx]
        have hsub1 : ∀ x ∈ W1.labels, x ∈ (RTreeU.node a W0 c W1).labels := fun x hx => by
          simp [RTreeU.labels_node, hx]
        rcases ih h0 (hj' false) with hl | ⟨F0, hc0, hF0⟩
        · left; exact liftL false W0 h0 hsub0 hl
        rcases ih h1 (hj' true) with hl | ⟨F1, hc1, hF1⟩
        · left; exact liftL true W1 h1 hsub1 hl
        right
        have hdisj : Disjoint F0 F1 := by
          rw [Finset.disjoint_left]
          intro y hy0 hy1
          obtain ⟨⟨s, hs, -⟩, -⟩ := hF0 y hy0
          obtain ⟨⟨s', hs', -⟩, -⟩ := hF1 y hy1
          rw [hs] at hs'
          have := (incomp_children (w := w) (s := s) (s' := s')).1
          simp only [List.append_assoc, List.singleton_append] at hs'
          exact this (by rw [hs'])
        refine ⟨F0 ∪ F1, ?_, fun y hy => ?_⟩
        · rw [Finset.card_union_of_disjoint hdisj]; simp only [cnt]; omega
        · rcases Finset.mem_union.mp hy with hy | hy
          · obtain ⟨k1, k2⟩ := liftF false W0 F0 hsub0 hF0 y hy
            refine ⟨k1, k2, fun y' hy' hne => ?_⟩
            rcases Finset.mem_union.mp hy' with hy' | hy'
            · exact (hF0 y hy).2.2 y' hy' hne
            · obtain ⟨⟨s, hs, -⟩, -⟩ := hF0 y hy
              obtain ⟨⟨s', hs', -⟩, -⟩ := hF1 y' hy'
              rw [hs, hs']; simpa using incomp_children (w := w) (s := s) (s' := s')
          · obtain ⟨k1, k2⟩ := liftF true W1 F1 hsub1 hF1 y hy
            refine ⟨k1, k2, fun y' hy' hne => ?_⟩
            rcases Finset.mem_union.mp hy' with hy' | hy'
            · obtain ⟨⟨s, hs, -⟩, -⟩ := hF1 y hy
              obtain ⟨⟨s', hs', -⟩, -⟩ := hF0 y' hy'
              rw [hs, hs']
              have := incomp_children (w := w) (s := s') (s' := s)
              simp only [List.append_assoc, List.singleton_append]
              exact ⟨this.2, this.1⟩
            · exact (hF1 y hy).2.2 y' hy' hne

/- A green vertex on an `ℓ`-level that is not a leaf passes the filter. -/
theorem gpA_green (hℓ : 1 ≤ ℓ) {T : UTree X} {v : List Bool} {V : RTreeU X}
    (h : gpA ℓ M T v = some V) (hv : v.length % ℓ = 0) {a c : ℝ} {l r : RTree X}
    (ht : usub T v = some (.node a l c r)) : 2 ^ ℓ - 1 ≤ cnt V ℓ ∧ M V.labels.toFinset := by
  rw [gpA_node (M := M) hℓ ht, ite_eq_left ((offs_eq_iff hℓ _).mpr hv)] at h
  have := (Option.filter_eq_some_iff.mp h).2
  simpa using this

/- **Candidates below a vertex of a cluster**: within `2ℓ` levels there is a leaf of the
cluster, or there are at least five incomparable vertices on an `ℓ`-level whose pruned subtrees
hold leaves of the cluster only. -/
theorem cands_below (hℓ : 3 ≤ ℓ) {T : UTree X} (hnd : T.labels.Nodup) {w : List Bool}
    {W : RTreeU X} (h : gpA ℓ M T w = some W) :
    (∃ x ∈ W.labels, ∃ s, uaddr T x = w ++ s ∧ s.length < 2 * ℓ) ∨
    ∃ F : Finset (List Bool), 5 ≤ F.card ∧ ∀ y ∈ F, (∃ s, y = w ++ s ∧ s.length ≤ 2 * ℓ) ∧
      y.length % ℓ = 0 ∧ (∃ Y, gpA ℓ M T y = some Y ∧ ∀ x ∈ Y.labels, x ∈ W.labels) ∧
      ∀ y' ∈ F, y ≠ y' → Incomp y y' := by
  have hℓ1 : 1 ≤ ℓ := by omega
  obtain ⟨o1, o2⟩ := offs_mem hℓ1 w.length
  rcases lv_cands ℓ M hℓ1 hnd (offs ℓ w.length) h le_rfl with ⟨x, hx, s, hs, hl⟩ | ⟨F1, hc1, hF1⟩
  · left; exact ⟨x, hx, s, hs, by omega⟩
  obtain ⟨v, hv⟩ : F1.Nonempty := by
    rw [← Finset.card_pos]; exact lt_of_lt_of_le (cnt_pos _ _) hc1
  obtain ⟨⟨s, rfl, hsl⟩, ⟨V, hV, hVs⟩, -⟩ := hF1 _ hv
  have hvl : (w ++ s).length % ℓ = 0 := by
    rw [List.length_append, hsl]; unfold offs
    have := Nat.mod_lt w.length (by omega : 0 < ℓ)
    have e : w.length + (ℓ - w.length % ℓ) = (w.length / ℓ + 1) * ℓ := by
      have := Nat.div_add_mod w.length ℓ
      rw [add_mul, one_mul, mul_comm]; omega
    rw [e]; simp
  obtain ⟨tv, htv⟩ : ∃ t, usub T (w ++ s) = some t := by
    simp only [gpA] at hV
    rcases ht : usub T (w ++ s) with _ | t
    · rw [ht] at hV; simp at hV
    · exact ⟨t, rfl⟩
  rcases tv with x | ⟨a, l, c, r⟩
  · -- a leaf on the level
    left
    simp only [gpA, htv, Option.bind_some, gp, Option.some.injEq] at hV
    subst hV
    have hxb : x ∈ ubelow T (w ++ s) := by
      rw [ubelow_of_usub htv]; simp [rtreeLeafset, RTree.leaves]
    have hxl : x ∈ T.labels := by
      have := ubelow_subset_labels T _ hxb; simpa [labelSet] using this
    have hp := (mem_ubelow_iff hnd hxl (ne_nil_of_usub htv)).mp hxb
    refine ⟨x, hVs x (by simp [RTreeU.labels, RTreeU.leaves]), s, ?_, by omega⟩
    exact eq_of_leaf_prefix htv hp (by rw [usub_uaddr hxl]; rfl)
  · have hg := (gpA_green ℓ M hℓ1 hV hvl htv).1
    have ho : ℓ ≤ offs ℓ (w ++ s).length := by rw [(offs_eq_iff hℓ1 _).mpr hvl]
    rcases lv_cands ℓ M hℓ1 hnd ℓ hV ho with ⟨x, hx, s', hs', hl'⟩ | ⟨F, hc, hF⟩
    · left; exact ⟨x, hVs x hx, s ++ s', by rw [hs']; simp, by simp; omega⟩
    · right
      have h8 : 8 ≤ 2 ^ ℓ := by
        calc 8 = 2 ^ 3 := by norm_num
          _ ≤ 2 ^ ℓ := Nat.pow_le_pow_right (by norm_num) hℓ
      refine ⟨F, by omega, fun y hy => ?_⟩
      obtain ⟨⟨s', rfl, hs'⟩, ⟨Y, hY, hYs⟩, hinc⟩ := hF y hy
      refine ⟨⟨s ++ s', by simp, by simp; omega⟩, ?_, ⟨Y, hY, fun x hx => hVs x (hYs x hx)⟩, hinc⟩
      rw [List.length_append, hs', Nat.add_mod_right]; exact hvl

omit [DecidableEq X] in
theorem cnt_le_pow (t : RTreeU X) (j : ℕ) : cnt t j ≤ 2 ^ j := by
  induction t generalizing j with
  | leaf x => simp [cnt]
  | unary w s ih =>
    rcases j with _ | j
    · simp [cnt]
    · simp only [cnt]; exact (ih j).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
  | node a l b r ihl ihr =>
    rcases j with _ | j
    · simp [cnt]
    · simp only [cnt, pow_succ]; have := ihl j; have := ihr j; omega

omit [DecidableEq X] in
theorem labels_ne_nil' (t : RTreeU X) : t.labels ≠ [] := by
  induction t with
  | leaf x => simp [RTreeU.labels, RTreeU.leaves]
  | unary w s ih => simpa [RTreeU.labels_unary] using ih
  | node a l b r ihl ihr => simp [RTreeU.labels_node, ihl]

/- **A green vertex on an `ℓ`-level is a leaf or has leaves of its pruned subtree below both
children.** -/
theorem green_branching (hℓ : 2 ≤ ℓ) {T : UTree X} (hnd : T.labels.Nodup) {y : List Bool}
    {Y : RTreeU X} (h : gpA ℓ M T y = some Y) (hy : y.length % ℓ = 0) :
    (∃ x ∈ Y.labels, uaddr T x = y) ∨
      ∃ a1 ∈ Y.labels, ∃ a2 ∈ Y.labels,
        y ++ [false] <+: uaddr T a1 ∧ y ++ [true] <+: uaddr T a2 := by
  have hℓ1 : 1 ≤ ℓ := by omega
  obtain ⟨t, ht⟩ : ∃ t, usub T y = some t := by
    simp only [gpA] at h
    rcases ht : usub T y with _ | t
    · rw [ht] at h; simp at h
    · exact ⟨t, rfl⟩
  rcases t with x | ⟨a, l, c, r⟩
  · left
    simp only [gpA, ht, Option.bind_some, gp, Option.some.injEq] at h
    subst h
    have hxb : x ∈ ubelow T y := by
      rw [ubelow_of_usub ht]; simp [rtreeLeafset, RTree.leaves]
    have hxl : x ∈ T.labels := by
      have := ubelow_subset_labels T _ hxb; simpa [labelSet] using this
    have hp := (mem_ubelow_iff hnd hxl (ne_nil_of_usub ht)).mp hxb
    exact ⟨x, by simp [RTreeU.labels, RTreeU.leaves],
      eq_of_leaf_prefix ht hp (by rw [usub_uaddr hxl]; rfl)⟩
  · right
    have hg := (gpA_green ℓ M hℓ1 h hy ht).1
    have hcomb : comb a (gpA ℓ M T (y ++ [false])) c (gpA ℓ M T (y ++ [true])) = some Y := by
      rw [gpA_node (M := M) hℓ1 ht, ite_eq_left ((offs_eq_iff hℓ1 _).mpr hy)] at h
      exact (Option.filter_eq_some_iff.mp h).1
    have h4 : 4 ≤ 2 ^ ℓ := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ ℓ := Nat.pow_le_pow_right (by norm_num) hℓ
    have hun : ∀ (w : ℝ) (s : RTreeU X), Y ≠ .unary w s := by
      rintro w s rfl
      have := cnt_le_pow s (ℓ - 1)
      obtain ⟨k, hk⟩ : ∃ k, ℓ = k + 1 := ⟨ℓ - 1, by omega⟩
      rw [hk] at hg h4 this; simp only [cnt, Nat.add_sub_cancel] at hg this
      rw [pow_succ] at hg h4; omega
    rcases h0 : gpA ℓ M T (y ++ [false]) with _ | Y0 <;>
      rcases h1 : gpA ℓ M T (y ++ [true]) with _ | Y1 <;> rw [h0, h1] at hcomb <;>
      simp only [comb, Option.some.injEq, reduceCtorEq] at hcomb
    · exact absurd hcomb.symm (hun _ _)
    · exact absurd hcomb.symm (hun _ _)
    · subst hcomb
      obtain ⟨a1, ha1⟩ := List.exists_mem_of_ne_nil _ (labels_ne_nil' Y0)
      obtain ⟨a2, ha2⟩ := List.exists_mem_of_ne_nil _ (labels_ne_nil' Y1)
      exact ⟨a1, by simp [RTreeU.labels_node, ha1], a2, by simp [RTreeU.labels_node, ha2],
        (gpA_labels_below ℓ M hnd h0 ha1).2, (gpA_labels_below ℓ M hnd h1 ha2).2⟩

end WantedExt.Biology.KestenStigumMaxLikelihoodWanted
