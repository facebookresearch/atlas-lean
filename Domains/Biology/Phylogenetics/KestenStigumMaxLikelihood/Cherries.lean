/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.KestenStigumMaxLikelihood.ShortQuartets

/-!
# Nearest leaves and cherries

For a rooted tree, `md t` is the distance from its root to its nearest leaf, and `Dn t` is the
largest distance, over the internal vertices of `t` and their two child branches, from the
vertex to the nearest leaf in that branch. For an unrooted tree, `DU T` also counts the branch
across the root edge. A rooted binary tree with `m` leaves and branch lengths at most `g` has a
leaf within `g log₂ m` of its root, so `DU T ≤ g (log₂ n + 1)` for a tree with `n` leaves.
-/

@[expose] public section

namespace WantedExt.Biology.KestenStigumMaxLikelihoodWanted

open MathlibExt.Biology.Phylogenetics.BalancedMinimumEvolution

variable {X : Type*}

/- `Sub t s`: `t` is a rooted subtree of `s`. -/
inductive Sub : RTree X → RTree X → Prop
  | refl (t : RTree X) : Sub t t
  | left {t : RTree X} {a : ℝ} {l : RTree X} {b : ℝ} {r : RTree X} :
      Sub t l → Sub t (.node a l b r)
  | right {t : RTree X} {a : ℝ} {l : RTree X} {b : ℝ} {r : RTree X} :
      Sub t r → Sub t (.node a l b r)

/- The distance from the root of a rooted tree to its nearest leaf. -/
noncomputable def md : RTree X → ℝ
  | .leaf _ => 0
  | .node a l b r => min (a + md l) (b + md r)

/- The largest distance, over internal vertices and their two child branches, from the vertex
to the nearest leaf in that branch. -/
noncomputable def Dn : RTree X → ℝ
  | .leaf _ => 0
  | .node a l b r => max (max (a + md l) (b + md r)) (max (Dn l) (Dn r))

/- Whether a rooted tree is an internal vertex (not a single leaf). -/
def IsNode : RTree X → Prop
  | .leaf _ => False
  | .node _ _ _ _ => True

instance : DecidablePred (IsNode : RTree X → Prop) := fun t => by
  cases t <;> simp only [IsNode] <;> infer_instance

/- `DU T`: the largest branch nearest-leaf distance at an internal vertex of `T`, including the
branch across the root edge from a root that is an internal vertex. -/
noncomputable def DU (T : UTree X) : ℝ :=
  max (max (Dn T.left) (Dn T.right))
    (max (if IsNode T.left then T.len + md T.right else 0)
      (if IsNode T.right then T.len + md T.left else 0))

theorem Sub.trans {t s u : RTree X} (h₁ : Sub t s) (h₂ : Sub s u) : Sub t u := by
  induction h₂ with
  | refl => exact h₁
  | left _ ih => exact Sub.left ih
  | right _ ih => exact Sub.right ih

theorem Sub.pairs_subset {t s : RTree X} (h : Sub t s) : ∀ p ∈ t.pairs, p ∈ s.pairs := by
  induction h with
  | refl => exact fun p hp => hp
  | left _ ih =>
    intro p hp
    simp only [RTree.pairs, List.mem_append]
    exact Or.inl (Or.inl (ih p hp))
  | right _ ih =>
    intro p hp
    simp only [RTree.pairs, List.mem_append]
    exact Or.inl (Or.inr (ih p hp))

theorem Sub.labels_subset {t s : RTree X} (h : Sub t s) :
    ∀ x ∈ t.leaves.map Prod.fst, x ∈ s.leaves.map Prod.fst := by
  induction h with
  | refl => exact fun x hx => hx
  | left _ ih =>
    intro x hx
    rw [leaves_node_map_fst]
    exact List.mem_append_left _ (ih x hx)
  | right _ ih =>
    intro x hx
    rw [leaves_node_map_fst]
    exact List.mem_append_right _ (ih x hx)

theorem Sub.clusters_subset [DecidableEq X] {t s : RTree X} (h : Sub t s) :
    ∀ C ∈ rtreeClusters t, C ∈ rtreeClusters s := by
  induction h with
  | refl => exact fun C hC => hC
  | left _ ih =>
    intro C hC
    simp only [rtreeClusters, List.mem_cons, List.mem_append]
    exact Or.inr (Or.inl (ih C hC))
  | right _ ih =>
    intro C hC
    simp only [rtreeClusters, List.mem_cons, List.mem_append]
    exact Or.inr (Or.inr (ih C hC))

theorem rtreeLeafset_mem_rtreeClusters [DecidableEq X] (t : RTree X) :
    rtreeLeafset t ∈ rtreeClusters t := by
  rw [mem_rtreeClusters_iff]; exact Or.inl rfl

theorem length_leaves_pos (t : RTree X) : 0 < t.leaves.length := by
  induction t with
  | leaf _ => simp [RTree.leaves]
  | node a l b r ihl _ => simp [RTree.leaves]; omega

/- The nearest leaf is a leaf: some leaf lies at distance `md t` from the root. -/
theorem exists_mem_leaves_md (t : RTree X) : ∃ y k, (y, md t, k) ∈ t.leaves := by
  induction t with
  | leaf x => exact ⟨x, 0, by simp [RTree.leaves, md]⟩
  | node a l b r ihl ihr =>
    obtain ⟨y, k, hy⟩ := ihl
    obtain ⟨y', k', hy'⟩ := ihr
    simp only [md]
    rcases le_total (a + md l) (b + md r) with h | h
    · refine ⟨y, k + 1, ?_⟩
      rw [min_eq_left h]
      simp only [RTree.leaves, List.mem_append, List.mem_map]
      exact Or.inl ⟨(y, md l, k), hy, by simp [add_comm]⟩
    · refine ⟨y', k' + 1, ?_⟩
      rw [min_eq_right h]
      simp only [RTree.leaves, List.mem_append, List.mem_map]
      exact Or.inr ⟨(y', md r, k'), hy', by simp [add_comm]⟩

theorem md_nonneg {t : RTree X} (ht : ∀ w ∈ rtreeEdgeLengths t, 0 ≤ w) : 0 ≤ md t := by
  induction t with
  | leaf _ => simp [md]
  | node a l b r ihl ihr =>
    simp only [rtreeEdgeLengths, List.mem_cons, List.mem_append] at ht
    simp only [md]
    exact le_min (add_nonneg (ht a (Or.inl rfl)) (ihl fun w hw => ht w (Or.inr (Or.inr
      (Or.inl hw))))) (add_nonneg (ht b (Or.inr (Or.inl rfl))) (ihr fun w hw => ht w
        (Or.inr (Or.inr (Or.inr hw)))))

/- The branch values at an internal vertex of `s` are at most `Dn s`. -/
theorem le_Dn_of_sub {a : ℝ} {l : RTree X} {b : ℝ} {r s : RTree X} (h : Sub (.node a l b r) s) :
    a + md l ≤ Dn s ∧ b + md r ≤ Dn s := by
  generalize ht : RTree.node a l b r = t at h
  induction h with
  | refl =>
    subst ht
    simp only [Dn]
    exact ⟨le_max_of_le_left (le_max_left _ _), le_max_of_le_left (le_max_right _ _)⟩
  | left _ ih =>
    obtain ⟨h1, h2⟩ := ih
    simp only [Dn]
    exact ⟨h1.trans (le_max_of_le_right (le_max_left _ _)),
      h2.trans (le_max_of_le_right (le_max_left _ _))⟩
  | right _ ih =>
    obtain ⟨h1, h2⟩ := ih
    simp only [Dn]
    exact ⟨h1.trans (le_max_of_le_right (le_max_right _ _)),
      h2.trans (le_max_of_le_right (le_max_right _ _))⟩

/- **A nearby leaf.** A rooted binary tree with `m` leaves and branch lengths at most `g` has
a leaf within `g log₂ m` of its root. -/
theorem md_le_log {g : ℝ} (hg : 0 ≤ g) {t : RTree X} (ht : ∀ w ∈ rtreeEdgeLengths t, w ≤ g) :
    md t ≤ g * Nat.log 2 t.leaves.length := by
  induction t with
  | leaf _ => simp [md, RTree.leaves]
  | node a l b r ihl ihr =>
    simp only [rtreeEdgeLengths, List.mem_cons, List.mem_append] at ht
    have ha := ht a (Or.inl rfl)
    have hb := ht b (Or.inr (Or.inl rfl))
    have hl := ihl fun w hw => ht w (Or.inr (Or.inr (Or.inl hw)))
    have hr := ihr fun w hw => ht w (Or.inr (Or.inr (Or.inr hw)))
    have hlen : (RTree.node a l b r).leaves.length = l.leaves.length + r.leaves.length := by
      simp [RTree.leaves]
    rw [hlen]
    simp only [md]
    -- the smaller child has at most half the leaves
    have key : ∀ m m' : ℕ, 0 < m → m ≤ m' → Nat.log 2 m + 1 ≤ Nat.log 2 (m + m') := by
      intro m m' hm hmm'
      have : Nat.log 2 (2 * m) = Nat.log 2 m + 1 := by
        rw [mul_comm, Nat.log_mul_base (by norm_num) (by omega)]
      rw [← this]
      exact Nat.log_mono_right (by omega)
    have hpl := length_leaves_pos l
    have hpr := length_leaves_pos r
    rcases le_total l.leaves.length r.leaves.length with h | h
    · have hk := key _ _ hpl h
      calc min (a + md l) (b + md r) ≤ a + md l := min_le_left _ _
        _ ≤ g + g * Nat.log 2 l.leaves.length := add_le_add ha hl
        _ = g * ((Nat.log 2 l.leaves.length : ℝ) + 1) := by ring
        _ ≤ g * Nat.log 2 (l.leaves.length + r.leaves.length) := by
            gcongr; exact_mod_cast hk
    · have hk := key _ _ hpr h
      have hk' : Nat.log 2 r.leaves.length + 1 ≤ Nat.log 2 (l.leaves.length + r.leaves.length) :=
        by rwa [add_comm l.leaves.length]
      calc min (a + md l) (b + md r) ≤ b + md r := min_le_right _ _
        _ ≤ g + g * Nat.log 2 r.leaves.length := add_le_add hb hr
        _ = g * ((Nat.log 2 r.leaves.length : ℝ) + 1) := by ring
        _ ≤ g * Nat.log 2 (l.leaves.length + r.leaves.length) := by
            gcongr; exact_mod_cast hk'

theorem Dn_le_log {g : ℝ} (hg : 0 ≤ g) {t : RTree X} (ht : ∀ w ∈ rtreeEdgeLengths t, w ≤ g) :
    Dn t ≤ g * (Nat.log 2 t.leaves.length + 1) := by
  induction t with
  | leaf _ => simp only [Dn]; positivity
  | node a l b r ihl ihr =>
    simp only [rtreeEdgeLengths, List.mem_cons, List.mem_append] at ht
    have ha := ht a (Or.inl rfl)
    have hb := ht b (Or.inr (Or.inl rfl))
    have htl : ∀ w ∈ rtreeEdgeLengths l, w ≤ g := fun w hw => ht w (Or.inr (Or.inr (Or.inl hw)))
    have htr : ∀ w ∈ rtreeEdgeLengths r, w ≤ g := fun w hw => ht w (Or.inr (Or.inr (Or.inr hw)))
    have hlen : (RTree.node a l b r).leaves.length = l.leaves.length + r.leaves.length := by
      simp [RTree.leaves]
    rw [hlen]
    have mono : ∀ m : ℕ, m ≤ l.leaves.length + r.leaves.length →
        g * (Nat.log 2 m + 1) ≤ g * (Nat.log 2 (l.leaves.length + r.leaves.length) + 1) := by
      intro m hm
      gcongr
    simp only [Dn]
    refine max_le (max_le ?_ ?_) (max_le ?_ ?_)
    · calc a + md l ≤ g + g * Nat.log 2 l.leaves.length := add_le_add ha (md_le_log hg htl)
        _ = g * (Nat.log 2 l.leaves.length + 1) := by ring
        _ ≤ _ := mono _ (by omega)
    · calc b + md r ≤ g + g * Nat.log 2 r.leaves.length := add_le_add hb (md_le_log hg htr)
        _ = g * (Nat.log 2 r.leaves.length + 1) := by ring
        _ ≤ _ := mono _ (by omega)
    · exact (ihl htl).trans (mono _ (by omega))
    · exact (ihr htr).trans (mono _ (by omega))

/- **Depth bound.** An unrooted tree with `n` leaves and branch lengths in `[0, g]` has
`DU T ≤ g (log₂ n + 1)`. -/
theorem DU_le_log {g : ℝ} (hg : 0 ≤ g) {T : UTree X} (hT : ∀ w ∈ utreeEdgeLengths T, w ≤ g) :
    DU T ≤ g * (Nat.log 2 T.labels.length + 1) := by
  simp only [utreeEdgeLengths, List.mem_cons, List.mem_append] at hT
  have h0 := hT _ (Or.inl rfl)
  have htl : ∀ w ∈ rtreeEdgeLengths T.left, w ≤ g := fun w hw => hT w (Or.inr (Or.inl hw))
  have htr : ∀ w ∈ rtreeEdgeLengths T.right, w ≤ g := fun w hw => hT w (Or.inr (Or.inr hw))
  have hn : T.labels.length = T.left.leaves.length + T.right.leaves.length := by
    simp [UTree.labels]
  have mono : ∀ m : ℕ, m ≤ T.labels.length →
      g * (Nat.log 2 m + 1) ≤ g * (Nat.log 2 T.labels.length + 1) := by
    intro m hm
    gcongr
  unfold DU
  refine max_le (max_le ?_ ?_) (max_le ?_ ?_)
  · exact (Dn_le_log hg htl).trans (mono _ (by omega))
  · exact (Dn_le_log hg htr).trans (mono _ (by omega))
  · split_ifs
    · calc T.len + md T.right ≤ g + g * Nat.log 2 T.right.leaves.length :=
            add_le_add h0 (md_le_log hg htr)
        _ = g * (Nat.log 2 T.right.leaves.length + 1) := by ring
        _ ≤ _ := mono _ (by omega)
    · positivity
  · split_ifs
    · calc T.len + md T.left ≤ g + g * Nat.log 2 T.left.leaves.length :=
            add_le_add h0 (md_le_log hg htl)
        _ = g * (Nat.log 2 T.left.leaves.length + 1) := by ring
        _ ≤ _ := mono _ (by omega)
    · positivity

/-! ### Deleting the farther leaf of a cherry -/

/- `c` is a cherry with leaves `x` and `z`, the pendant edge of `z` at least as long as that
of `x`. -/
def IsFarCherry (z x : X) (c : RTree X) : Prop :=
  ∃ a b : ℝ, 0 ≤ a ∧ a ≤ b ∧ (c = .node a (.leaf x) b (.leaf z) ∨ c = .node b (.leaf z) a (.leaf x))

theorem Dn_nonneg {t : RTree X} (ht : ∀ w ∈ rtreeEdgeLengths t, 0 ≤ w) : 0 ≤ Dn t := by
  cases t with
  | leaf _ => simp [Dn]
  | node a l b r =>
    simp only [rtreeEdgeLengths, List.mem_cons, List.mem_append] at ht
    simp only [Dn]
    exact le_max_of_le_left (le_max_of_le_left (add_nonneg (ht a (Or.inl rfl))
      (md_nonneg fun w hw => ht w (Or.inr (Or.inr (Or.inl hw))))))

/- **Deleting the farther leaf of a cherry.** In a rooted tree with distinct labels and
nonnegative branch lengths containing a cherry `c` with leaves `x` and the farther `z`, deleting
`z` keeps the nearest-leaf distance of the root (once the returned length is added above it),
does not increase `Dn`, keeps branch lengths nonnegative, and returns a positive extra length
only when the whole tree was the cherry. -/
theorem delR_farCherry [DecidableEq X] {z x : X} (hxz : x ≠ z) {c t : RTree X}
    (hc : IsFarCherry z x c) (hsub : Sub c t) (hnd : (rlabels t).Nodup)
    (hlen : ∀ w ∈ rtreeEdgeLengths t, 0 ≤ w) :
    ∃ δ t', delR z t = some (δ, t') ∧ md t' + δ = md t ∧ Dn t' ≤ Dn t ∧ 0 ≤ δ ∧
      (∀ w ∈ rtreeEdgeLengths t', 0 ≤ w) ∧ (t ≠ c → δ = 0 ∧ IsNode t') := by
  obtain ⟨a, b, ha, hab, hc⟩ := hc
  have hzc : z ∈ rlabels c := by rcases hc with rfl | rfl <;> simp [rlabels, RTree.leaves]
  induction hsub with
  | refl =>
    have hxz' : x ≠ z := hxz
    refine ⟨a + 0, .leaf x, ?_, ?_, ?_, by linarith, by simp [rtreeEdgeLengths],
      fun h => absurd rfl h⟩
    · rcases hc with rfl | rfl <;> simp [delR, hxz']
    · rcases hc with rfl | rfl <;> simp [md, min_eq_left hab, min_eq_right hab]
    · simp only [Dn]
      rcases hc with rfl | rfl
      · simp only [Dn, md]; exact le_max_of_le_left (le_max_of_le_left (by linarith))
      · simp only [Dn, md]; exact le_max_of_le_left (le_max_of_le_left (by linarith))
  | left hs ih =>
    rename_i t' a' l b' r
    have hnd' := hnd
    rw [rlabels, leaves_node_map_fst, List.nodup_append] at hnd'
    obtain ⟨hndl, hndr, hdisj⟩ := hnd'
    simp only [rtreeEdgeLengths, List.mem_cons, List.mem_append] at hlen
    have hzl : z ∈ rlabels l := hs.labels_subset z hzc
    have hzr : z ∉ rlabels r := fun h => hdisj _ hzl _ h rfl
    obtain ⟨δ, l', hl', hmd, hDn, hδ, hlen', -⟩ := ih hndl
      (fun w hw => hlen w (Or.inr (Or.inr (Or.inl hw))))
    refine ⟨0, .node (a' + δ) l' (b' + 0) r, by simp [delR, hl', delR_of_notMem hzr], ?_, ?_,
      le_rfl, ?_, fun _ => ⟨rfl, trivial⟩⟩
    · simp only [md]; rw [add_zero, add_zero, add_assoc, add_comm δ, hmd]
    · simp only [Dn]
      rw [add_zero, add_assoc, add_comm δ, hmd]
      exact max_le_max le_rfl (max_le_max hDn le_rfl)
    · intro w hw
      simp only [rtreeEdgeLengths, List.mem_cons, List.mem_append] at hw
      rcases hw with rfl | rfl | hw | hw
      · exact add_nonneg (hlen _ (Or.inl rfl)) hδ
      · simpa using hlen _ (Or.inr (Or.inl rfl))
      · exact hlen' w hw
      · exact hlen w (Or.inr (Or.inr (Or.inr hw)))
  | right hs ih =>
    rename_i t' a' l b' r
    have hnd' := hnd
    rw [rlabels, leaves_node_map_fst, List.nodup_append] at hnd'
    obtain ⟨hndl, hndr, hdisj⟩ := hnd'
    simp only [rtreeEdgeLengths, List.mem_cons, List.mem_append] at hlen
    have hzr : z ∈ rlabels r := hs.labels_subset z hzc
    have hzl : z ∉ rlabels l := fun h => hdisj _ h _ hzr rfl
    obtain ⟨δ, r', hr', hmd, hDn, hδ, hlen', -⟩ := ih hndr
      (fun w hw => hlen w (Or.inr (Or.inr (Or.inr hw))))
    refine ⟨0, .node (a' + 0) l (b' + δ) r', by simp [delR, hr', delR_of_notMem hzl], ?_, ?_,
      le_rfl, ?_, fun _ => ⟨rfl, trivial⟩⟩
    · simp only [md]; rw [add_zero, add_zero, add_assoc, add_comm δ, hmd]
    · simp only [Dn]
      rw [add_zero, add_assoc, add_comm δ, hmd]
      exact max_le_max le_rfl (max_le_max le_rfl hDn)
    · intro w hw
      simp only [rtreeEdgeLengths, List.mem_cons, List.mem_append] at hw
      rcases hw with rfl | rfl | hw | hw
      · simpa using hlen _ (Or.inl rfl)
      · exact add_nonneg (hlen _ (Or.inr (Or.inl rfl))) hδ
      · exact hlen w (Or.inr (Or.inr (Or.inl hw)))
      · exact hlen' w hw

theorem isNode_of_sub_ne {c t : RTree X} (h : Sub c t) (hne : t ≠ c) : IsNode t := by
  cases h with
  | refl => exact absurd rfl hne
  | left _ => trivial
  | right _ => trivial

theorem delR_farCherry_self [DecidableEq X] {z x : X} (hxz : x ≠ z) {c : RTree X}
    (hc : IsFarCherry z x c) : ∃ a, delR z c = some (a, .leaf x) := by
  obtain ⟨a, b, -, -, hc⟩ := hc
  refine ⟨a + 0, ?_⟩
  rcases hc with rfl | rfl <;> simp [delR, hxz]

theorem DU_nonneg {T : UTree X} (hlen : ∀ w ∈ utreeEdgeLengths T, 0 ≤ w) : 0 ≤ DU T := by
  simp only [utreeEdgeLengths, List.mem_cons, List.mem_append] at hlen
  unfold DU
  exact le_max_of_le_left (le_max_of_le_left (Dn_nonneg fun w hw => hlen w (Or.inr (Or.inl hw))))

/- **Deleting the farther leaf of a cherry does not raise `DU`.** -/
theorem delU_farCherry [DecidableEq X] {z x : X} (hxz : x ≠ z) {c : RTree X} {T : UTree X}
    (hc : IsFarCherry z x c) (hsub : Sub c T.left ∨ Sub c T.right) (hnd : T.labels.Nodup)
    (hlen : ∀ w ∈ utreeEdgeLengths T, 0 ≤ w) :
    ∃ T₀, delU z T = some T₀ ∧ DU T₀ ≤ DU T ∧ (∀ w ∈ utreeEdgeLengths T₀, 0 ≤ w) := by
  have hnd' := hnd
  rw [labels_eq, List.nodup_append] at hnd'
  obtain ⟨hndl, hndr, hdisj⟩ := hnd'
  have hzc : z ∈ rlabels c := by
    obtain ⟨a, b, -, -, hc⟩ := hc; rcases hc with rfl | rfl <;> simp [rlabels, RTree.leaves]
  have hlen' := hlen
  simp only [utreeEdgeLengths, List.mem_cons, List.mem_append] at hlen'
  have h0 := hlen' _ (Or.inl rfl)
  have hlL : ∀ w ∈ rtreeEdgeLengths T.left, 0 ≤ w := fun w hw => hlen' w (Or.inr (Or.inl hw))
  have hlR : ∀ w ∈ rtreeEdgeLengths T.right, 0 ≤ w := fun w hw => hlen' w (Or.inr (Or.inr hw))
  have hDU := DU_nonneg hlen
  rcases hsub with hs | hs
  · have hzl : z ∈ rlabels T.left := hs.labels_subset z hzc
    have hzr : z ∉ rlabels T.right := fun h => hdisj _ hzl _ h rfl
    obtain ⟨δ, l', hl', hmd, hDn, hδ, hlen₀, hne⟩ := delR_farCherry hxz hc hs hndl hlL
    refine ⟨⟨l', T.len + δ + 0, T.right⟩, by simp [delU, hl', delR_of_notMem hzr], ?_, ?_⟩
    · unfold DU
      simp only
      refine max_le (max_le ?_ ?_) (max_le ?_ ?_)
      · exact hDn.trans (le_max_of_le_left (le_max_left _ _))
      · exact le_max_of_le_left (le_max_right _ _)
      · by_cases hl'n : IsNode l'
        · rw [ite_eq_left hl'n]
          by_cases hlc : T.left = c
          · obtain ⟨a, ha⟩ := delR_farCherry_self hxz hc
            rw [hlc, ha] at hl'
            obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hl')
            exact absurd hl'n (by simp [IsNode])
          · obtain ⟨hδ0, -⟩ := hne hlc
            have hln : IsNode T.left := isNode_of_sub_ne hs hlc
            refine le_max_of_le_right (le_max_of_le_left ?_)
            rw [ite_eq_left hln, hδ0]; linarith
        · rw [ite_eq_right hl'n]; exact hDU
      · by_cases hrn : IsNode T.right
        · rw [ite_eq_left hrn, ite_eq_left hrn]
          refine le_max_of_le_right (le_max_of_le_right ?_)
          linarith
        · rw [ite_eq_right hrn, ite_eq_right hrn]
          exact le_max_of_le_right (le_max_right _ _)
    · intro w hw
      simp only [utreeEdgeLengths, List.mem_cons, List.mem_append] at hw
      rcases hw with rfl | hw | hw
      · simpa using add_nonneg h0 hδ
      · exact hlen₀ w hw
      · exact hlR w hw
  · have hzr : z ∈ rlabels T.right := hs.labels_subset z hzc
    have hzl : z ∉ rlabels T.left := fun h => hdisj _ h _ hzr rfl
    obtain ⟨δ, r', hr', hmd, hDn, hδ, hlen₀, hne⟩ := delR_farCherry hxz hc hs hndr hlR
    refine ⟨⟨T.left, T.len + 0 + δ, r'⟩, by simp [delU, hr', delR_of_notMem hzl], ?_, ?_⟩
    · unfold DU
      simp only
      refine max_le (max_le ?_ ?_) (max_le ?_ ?_)
      · exact le_max_of_le_left (le_max_left _ _)
      · exact hDn.trans (le_max_of_le_left (le_max_right _ _))
      · by_cases hln : IsNode T.left
        · rw [ite_eq_left hln, ite_eq_left hln]
          refine le_max_of_le_right (le_max_of_le_left ?_)
          linarith
        · rw [ite_eq_right hln, ite_eq_right hln]
          exact le_max_of_le_right (le_max_left _ _)
      · by_cases hr'n : IsNode r'
        · rw [ite_eq_left hr'n]
          by_cases hrc : T.right = c
          · obtain ⟨a, ha⟩ := delR_farCherry_self hxz hc
            rw [hrc, ha] at hr'
            obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hr')
            exact absurd hr'n (by simp [IsNode])
          · obtain ⟨hδ0, -⟩ := hne hrc
            have hrn : IsNode T.right := isNode_of_sub_ne hs hrc
            refine le_max_of_le_right (le_max_of_le_right ?_)
            rw [ite_eq_left hrn, hδ0]; linarith
        · rw [ite_eq_right hr'n]; exact hDU
    · intro w hw
      simp only [utreeEdgeLengths, List.mem_cons, List.mem_append] at hw
      rcases hw with rfl | hw | hw
      · simpa using add_nonneg h0 hδ
      · exact hlL w hw
      · exact hlen₀ w hw

end WantedExt.Biology.KestenStigumMaxLikelihoodWanted
