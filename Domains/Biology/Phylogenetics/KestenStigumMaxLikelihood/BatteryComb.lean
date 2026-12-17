/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.KestenStigumMaxLikelihood.Hoeffding

/-!
# Combinatorics of the test pairs of a battery

In the address model: an edge splitting a leaf set of a test subtree is an edge of that
subtree; an edge splitting the leaf set of a near pair lies on its linkage. For a far pair
(roots at graph distance at least `γ_t`) the *designated hat* consists of the first `⌈γ_t/2⌉`
edges above its deeper root; it lies on the connecting path and inside the pair's edge set. In a
set of far pairs, the designated hat of a deepest one avoids the connecting paths of the others:
otherwise one of their roots would lie at most `γ_t` edges below a hat edge, putting that edge in
its topping and contradicting the disjointness of the edge sets (this makes explicit the
separating-set argument in the proof of Roch–Sly's Proposition 1).
-/

@[expose] public section

namespace WantedExt.Biology.KestenStigumMaxLikelihoodWanted

open MathlibExt.Biology.Phylogenetics.BalancedMinimumEvolution

variable {X : Type*} [DecidableEq X]

theorem testTree_some {T : UTree X} {y : List Bool} {S : Finset X} {R : RTreeU X}
    (h : testTree T y S = some R) : ∃ t, usub T y = some t ∧ prune S t = some R := by
  unfold testTree at h
  rcases ht : usub T y with _ | t
  · rw [ht] at h; cases h
  · rw [ht] at h; exact ⟨t, rfl, h⟩

/- An edge splitting the leaf set of a test subtree is an edge of that subtree. -/
theorem mem_edgesBelow_of_splits {T : UTree X} (hnd : T.labels.Nodup) {y : List Bool}
    (hy : y ≠ []) {S : Finset X} (hS : ∀ x ∈ S, x ∈ T.labels ∧ y <+: uaddr T x)
    {e : List Bool} (he : e ≠ []) (hsp : Splits (ubelow T e) S) : e ∈ edgesBelow T y S := by
  obtain ⟨⟨x, hxS, hxe⟩, ⟨x', hx'S, hx'e⟩⟩ := hsp
  have hex := (mem_ubelow_iff hnd (hS x hxS).1 he).mp hxe
  rcases prefix_or_prefix hex (hS x hxS).2 with hey | hye
  · exact absurd ((mem_ubelow_iff hnd (hS x' hx'S).1 he).mpr (hey.trans (hS x' hx'S).2)) hx'e
  · refine mem_edgesBelow_iff.mpr ⟨hye, fun h => hx'e ?_, x, hxS, hex⟩
    rw [h] at hye ⊢
    exact (mem_ubelow_iff hnd (hS x' hx'S).1 hy).mpr (hS x' hx'S).2

/- An edge off the linkage of a co-hanging pair either has all of the pair's leaves below it
or none. -/
theorem below_all_of_below {T : UTree X} {y z : List Bool}
    (hy0 : y ≠ []) (hz0 : z ≠ []) {SY SZ : Finset X}
    (bY : ∀ x ∈ SY, x ∈ T.labels ∧ y <+: uaddr T x) (bZ : ∀ x ∈ SZ, x ∈ T.labels ∧ z <+: uaddr T x)
    {e : List Bool} (he0 : e ≠ []) (he1 : e ≠ [false]) (hEY : e ∉ edgesBelow T y SY)
    (hEZ : e ∉ edgesBelow T z SZ) (hP : e ∉ pathE y z) {x : X} (hx : x ∈ SY ∪ SZ)
    (hxe : e <+: uaddr T x) : e <+: y ∧ e <+: z := by
  rcases Finset.mem_union.mp hx with h | h
  · have hey : e <+: y := by
      rcases prefix_or_prefix hxe (bY x h).2 with hey | hye
      · exact hey
      · by_cases hyeq : y = e
        · rw [hyeq]
        · exact absurd (mem_edgesBelow_iff.mpr ⟨hye, Ne.symm hyeq, x, h, hxe⟩) hEY
    have hay := (mem_ancE_iff hy0).mpr ⟨hey, he0, he1⟩
    have haz : e ∈ ancE z := by
      by_contra hnaz; exact hP (Finset.mem_symmDiff.mpr (Or.inl ⟨hay, hnaz⟩))
    exact ⟨hey, ((mem_ancE_iff hz0).mp haz).1⟩
  · have hez : e <+: z := by
      rcases prefix_or_prefix hxe (bZ x h).2 with hez | hze
      · exact hez
      · by_cases hzeq : z = e
        · rw [hzeq]
        · exact absurd (mem_edgesBelow_iff.mpr ⟨hze, Ne.symm hzeq, x, h, hxe⟩) hEZ
    have haz := (mem_ancE_iff hz0).mpr ⟨hez, he0, he1⟩
    have hay : e ∈ ancE y := by
      by_contra hnay; exact hP (Finset.mem_symmDiff.mpr (Or.inr ⟨haz, hnay⟩))
    exact ⟨((mem_ancE_iff hy0).mp hay).1, hez⟩

/- An edge splitting the leaves of a co-hanging pair lies on its linkage. -/
theorem mem_linkage_of_splits {T : UTree X} (hnd : T.labels.Nodup) {y z : List Bool}
    (hy0 : y ≠ []) (hz0 : z ≠ []) {SY SZ : Finset X}
    (bY : ∀ x ∈ SY, x ∈ T.labels ∧ y <+: uaddr T x) (bZ : ∀ x ∈ SZ, x ∈ T.labels ∧ z <+: uaddr T x)
    {e : List Bool} (he0 : e ≠ []) (he1 : e ≠ [false]) (hsp : Splits (ubelow T e) (SY ∪ SZ)) :
    e ∈ edgesBelow T y SY ∪ edgesBelow T z SZ ∪ pathE y z := by
  by_contra hne
  simp only [Finset.mem_union, not_or] at hne
  obtain ⟨⟨hEY, hEZ⟩, hP⟩ := hne
  obtain ⟨⟨x, hx, hxe⟩, ⟨x', hx', hx'e⟩⟩ := hsp
  have hlab : ∀ w ∈ SY ∪ SZ, w ∈ T.labels := fun w hw => by
    rcases Finset.mem_union.mp hw with h | h
    · exact (bY w h).1
    · exact (bZ w h).1
  have hxe' := (mem_ubelow_iff hnd (hlab x hx) he0).mp hxe
  obtain ⟨hey, hez⟩ := below_all_of_below hy0 hz0 bY bZ he0 he1 hEY hEZ hP hx hxe'
  apply hx'e
  refine (mem_ubelow_iff hnd (hlab x' hx') he0).mpr ?_
  rcases Finset.mem_union.mp hx' with h | h
  · exact hey.trans (bY x' h).2
  · exact hez.trans (bZ x' h).2

/-! ### Designated hats -/

-- The depth of a vertex: the number of edges on its path to the root.
def depth (a : List Bool) : ℕ := (ancE a).card

-- The deeper root of a pair (the first on a tie).
def deeper (y z : List Bool) : List Bool := if depth z ≤ depth y then y else z

/- The designated hat of a pair: the first `⌈γ_t/2⌉` edges above its deeper root. -/
def dhat (γt : ℕ) (y z : List Bool) : Finset (List Bool) := hat ((γt + 1) / 2) (deeper y z)

omit [DecidableEq X] in
-- The first index of an ancestral edge on the path of `r`.
def startIdx (r : List Bool) : ℕ := if r.head? = some false then 2 else 1

theorem startIdx_pos (r : List Bool) : 1 ≤ startIdx r := by unfold startIdx; split_ifs <;> omega

theorem mem_ancE_iff_take {r : List Bool} (hr : r ≠ []) {e : List Bool} :
    e ∈ ancE r ↔ ∃ j, startIdx r ≤ j ∧ j ≤ r.length ∧ e = r.take j := by
  rw [mem_ancE_iff hr]
  constructor
  · rintro ⟨hpre, he0, he1⟩
    refine ⟨e.length, ?_, hpre.length_le, List.prefix_iff_eq_take.mp hpre⟩
    rcases e with _ | ⟨d, e'⟩
    · exact absurd rfl he0
    · rcases r with _ | ⟨c, q⟩
      · exact absurd rfl hr
      obtain ⟨rfl, -⟩ := List.cons_prefix_cons.mp hpre
      cases d
      · rcases e' with _ | ⟨d', e''⟩
        · exact absurd rfl he1
        · simp [startIdx]
      · simp [startIdx]
  · rintro ⟨j, hj1, hj2, rfl⟩
    have hj0 : 1 ≤ j := le_trans (startIdx_pos r) hj1
    refine ⟨List.take_prefix _ _, ?_, ?_⟩
    · intro h
      have := congrArg List.length h
      rw [List.length_take, List.length_nil] at this
      have : 1 ≤ r.length := List.length_pos_of_ne_nil hr
      omega
    · intro h
      have hl := congrArg List.length h
      rw [List.length_take] at hl
      simp only [List.length_cons, List.length_nil, zero_add] at hl
      have hj : j = 1 := by omega
      subst hj
      rcases r with _ | ⟨c, q⟩
      · exact absurd rfl hr
      · simp only [List.take_succ_cons, List.take_zero, List.cons.injEq, and_true] at h
        subst h
        simp [startIdx] at hj1

theorem ancE_eq_image {r : List Bool} (hr : r ≠ []) :
    ancE r = (Finset.Icc (startIdx r) r.length).image (r.take ·) := by
  ext e
  rw [mem_ancE_iff_take hr, Finset.mem_image]
  constructor
  · rintro ⟨j, h1, h2, rfl⟩; exact ⟨j, Finset.mem_Icc.mpr ⟨h1, h2⟩, rfl⟩
  · rintro ⟨j, hj, rfl⟩; exact ⟨j, (Finset.mem_Icc.mp hj).1, (Finset.mem_Icc.mp hj).2, rfl⟩

theorem take_injOn (r : List Bool) (a : ℕ) : Set.InjOn (r.take ·) (Finset.Icc a r.length) := by
  intro i hi j hj h
  have := congrArg List.length h
  simp only [List.length_take] at this
  have hi' := (Finset.mem_Icc.mp hi).2
  have hj' := (Finset.mem_Icc.mp hj).2
  omega

theorem depth_eq {r : List Bool} (hr : r ≠ []) : depth r = r.length + 1 - startIdx r := by
  unfold depth
  rw [ancE_eq_image hr, Finset.card_image_of_injOn (take_injOn r _), Nat.card_Icc]

theorem hat_eq_image {r : List Bool} (hr : r ≠ []) (k : ℕ) :
    hat k r = (Finset.Icc (max (startIdx r) (r.length + 1 - k)) r.length).image (r.take ·) := by
  ext e
  simp only [hat, Finset.mem_filter, ancE_eq_image hr, Finset.mem_image, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨j, ⟨h1, h2⟩, rfl⟩, hlen⟩
    simp only [List.length_take] at hlen
    exact ⟨j, ⟨by omega, h2⟩, rfl⟩
  · rintro ⟨j, ⟨h1, h2⟩, rfl⟩
    refine ⟨⟨j, ⟨le_of_max_le_left h1, h2⟩, rfl⟩, ?_⟩
    simp only [List.length_take]
    have := le_of_max_le_right h1
    omega

theorem card_hat {r : List Bool} (hr : r ≠ []) {k : ℕ} (hk : k ≤ depth r) :
    (hat k r).card = k := by
  rw [hat_eq_image hr, Finset.card_image_of_injOn (take_injOn r _), Nat.card_Icc]
  rw [depth_eq hr] at hk
  have := startIdx_pos r
  omega

theorem hat_mono (r : List Bool) {k k' : ℕ} (h : k ≤ k') : hat k r ⊆ hat k' r := by
  intro e he
  simp only [hat, Finset.mem_filter] at he ⊢
  exact ⟨he.1, by omega⟩

theorem prefix_same_head {a b c : List Bool} (ha : a <+: c) (hb : b <+: c) (ha0 : a ≠ [])
    (hb0 : b ≠ []) : a.head? = b.head? := by
  rcases a with _ | ⟨x, a'⟩
  · exact absurd rfl ha0
  rcases b with _ | ⟨y, b'⟩
  · exact absurd rfl hb0
  rcases c with _ | ⟨z, c'⟩
  · exact absurd ha (by simp)
  obtain ⟨rfl, -⟩ := List.cons_prefix_cons.mp ha
  obtain ⟨rfl, -⟩ := List.cons_prefix_cons.mp hb
  rfl

-- The number of ancestral edges of `r` not shared with `o`, given a shared one at index `j₀`.
theorem card_ancE_sdiff_le {r o : List Bool} (hr : r ≠ []) {j₀ : ℕ}
    (hj : r.take j₀ ∈ ancE r) (ho : r.take j₀ ∈ ancE o) :
    (ancE r \ ancE o).card ≤ r.length - j₀ := by
  obtain ⟨j₁, h1, h2, hj₁⟩ := (mem_ancE_iff_take hr).mp hj
  have hj₀ : j₀ = j₁ ∨ j₁ ≤ j₀ ∧ r.length ≤ j₀ := by
    have := congrArg List.length hj₁
    simp only [List.length_take] at this
    omega
  have hsub : ancE r \ ancE o ⊆ (Finset.Icc (min j₀ r.length + 1) r.length).image (r.take ·) := by
    intro e he
    obtain ⟨heR, heO⟩ := Finset.mem_sdiff.mp he
    obtain ⟨j, hj1, hj2, rfl⟩ := (mem_ancE_iff_take hr).mp heR
    refine Finset.mem_image.mpr ⟨j, Finset.mem_Icc.mpr ⟨?_, hj2⟩, rfl⟩
    by_contra hlt
    push Not at hlt
    apply heO
    have hoN : o ≠ [] := by rintro rfl; simp [ancE] at ho
    obtain ⟨hpre, -, -⟩ := (mem_ancE_iff hoN).mp ho
    obtain ⟨-, he0, he1⟩ := (mem_ancE_iff hr).mp heR
    refine (mem_ancE_iff hoN).mpr ⟨?_, he0, he1⟩
    refine List.IsPrefix.trans ?_ hpre
    rw [List.prefix_take_iff]
    refine ⟨List.take_prefix _ _, ?_⟩
    simp only [List.length_take]
    omega
  refine (Finset.card_le_card hsub).trans ?_
  rw [Finset.card_image_of_injOn (take_injOn r _), Nat.card_Icc]
  omega

theorem card_pathE (a b : List Bool) :
    gdist a b = (ancE a \ ancE b).card + (ancE b \ ancE a).card := by
  unfold gdist pathE
  rw [symmDiff_def, Finset.card_union_of_disjoint disjoint_sdiff_sdiff]

theorem deeper_cases (y z : List Bool) :
    (deeper y z = y ∧ depth z ≤ depth y) ∨ (deeper y z = z ∧ depth y ≤ depth z) := by
  unfold deeper
  split_ifs with h
  · exact Or.inl ⟨rfl, h⟩
  · exact Or.inr ⟨rfl, by omega⟩

-- The core of the designated-hat lemmas, for a deeper root `r` and the other root `o`.
theorem hat_core {r o : List Bool} (hr : r ≠ []) (ho : o ≠ []) (hdep : depth o ≤ depth r)
    {k : ℕ} {h : List Bool} (hh : h ∈ hat k r) (hho : h ∈ ancE o) :
    (ancE r \ ancE o).card + (ancE o \ ancE r).card + 2 ≤ 2 * k := by
  simp only [hat, Finset.mem_filter] at hh
  obtain ⟨hhr, hlen⟩ := hh
  obtain ⟨hpr, h0, -⟩ := (mem_ancE_iff hr).mp hhr
  obtain ⟨hpo, -, -⟩ := (mem_ancE_iff ho).mp hho
  have hr' : r.take h.length = h := (List.prefix_iff_eq_take.mp hpr).symm
  have ho' : o.take h.length = h := (List.prefix_iff_eq_take.mp hpo).symm
  have c1 := card_ancE_sdiff_le hr (j₀ := h.length) (by rw [hr']; exact hhr)
      (by rw [hr']; exact hho)
  have c2 := card_ancE_sdiff_le ho (j₀ := h.length) (by rw [ho']; exact hho)
      (by rw [ho']; exact hhr)
  have hsame : startIdx o = startIdx r := by
    unfold startIdx; rw [prefix_same_head (List.prefix_refl o) hpo ho h0 |>.trans
      (prefix_same_head hpr (List.prefix_refl r) h0 hr)]
  rw [depth_eq ho, depth_eq hr, hsame] at hdep
  have hs : startIdx r ≤ h.length := by
    obtain ⟨j, hj1, hj2, hj⟩ := (mem_ancE_iff_take hr).mp hhr
    have : h.length = j := by rw [hj, List.length_take]; omega
    omega
  have hlr : h.length ≤ r.length := hpr.length_le
  have hlo : h.length ≤ o.length := hpo.length_le
  have := startIdx_pos r
  omega

/- **The designated hat lies on the connecting path** of a pair at graph distance at least
`γ_t`. -/
theorem dhat_subset_pathE {y z : List Bool} (hy : y ≠ []) (hz : z ≠ []) {γt : ℕ}
    (hγ : γt ≤ gdist y z) : dhat γt y z ⊆ pathE y z := by
  intro h hh
  unfold dhat at hh
  have hhr : h ∈ ancE (deeper y z) := (Finset.mem_filter.mp hh).1
  by_contra hnp
  rcases deeper_cases y z with ⟨hd, hdep⟩ | ⟨hd, hdep⟩
  · rw [hd] at hh hhr
    have hhz : h ∈ ancE z := by
      by_contra hnz; exact hnp (Finset.mem_symmDiff.mpr (Or.inl ⟨hhr, hnz⟩))
    have := hat_core hy hz hdep hh hhz
    rw [card_pathE] at hγ
    omega
  · rw [hd] at hh hhr
    have hhy : h ∈ ancE y := by
      by_contra hny; exact hnp (Finset.mem_symmDiff.mpr (Or.inr ⟨hhr, hny⟩))
    have := hat_core hz hy hdep hh hhy
    rw [card_pathE] at hγ
    omega

/- **The designated hat has `⌈γ_t/2⌉` edges** for a pair at graph distance at least `γ_t`. -/
theorem card_dhat {y z : List Bool} (hy : y ≠ []) (hz : z ≠ []) {γt : ℕ}
    (hγ : γt ≤ gdist y z) : (dhat γt y z).card = (γt + 1) / 2 := by
  unfold dhat
  have key : ∀ r o : List Bool, r ≠ [] → o ≠ [] → depth o ≤ depth r → γt ≤ gdist r o →
      (γt + 1) / 2 ≤ depth r := by
    intro r o hr ho hdep hg
    rw [card_pathE] at hg
    have h1 := Finset.card_sdiff_add_card_inter (ancE r) (ancE o)
    have h2 := Finset.card_sdiff_add_card_inter (ancE o) (ancE r)
    rw [Finset.inter_comm] at h2
    unfold depth at hdep ⊢
    omega
  rcases deeper_cases y z with ⟨hd, hdep⟩ | ⟨hd, hdep⟩
  · rw [hd]; exact card_hat hy (key y z hy hz hdep hγ)
  · rw [hd]
    refine card_hat hz (key z y hz hy hdep ?_)
    unfold gdist pathE; rw [symmDiff_comm]; exact hγ

theorem deeper_mem (y z : List Bool) : deeper y z = y ∨ deeper y z = z := by
  unfold deeper; split_ifs <;> simp

theorem depth_le_deeper_left (y z : List Bool) : depth y ≤ depth (deeper y z) := by
  unfold deeper; split_ifs with h <;> omega

theorem depth_le_deeper_right (y z : List Bool) : depth z ≤ depth (deeper y z) := by
  unfold deeper; split_ifs with h <;> omega

theorem hat_subset_pairF_of_far (T : UTree X) {γt : ℕ} {y z : List Bool} {SY SZ : Finset X}
    (hfar : ¬gdist y z < γt) {w : List Bool} (hw : w = y ∨ w = z) :
    hat γt w ⊆ pairF T γt y z SY SZ := by
  unfold pairF
  simp only [hfar, ite_false]
  rcases hw with rfl | rfl
  · exact (Finset.subset_union_right).trans Finset.subset_union_left
  · exact (Finset.subset_union_right).trans Finset.subset_union_right

theorem dhat_subset_pairF (T : UTree X) {γt : ℕ} {y z : List Bool} {SY SZ : Finset X}
    (hfar : ¬gdist y z < γt) : dhat γt y z ⊆ pairF T γt y z SY SZ :=
  (hat_mono _ (by omega)).trans (hat_subset_pairF_of_far T hfar (deeper_mem y z))

/- **Privacy of a deepest designated hat.** For far pairs `i ≠ i'` with disjoint edge sets,
if the deeper root of `i'` is no deeper than that of `i`, the designated hat of `i` avoids the
connecting path of `i'`. -/
theorem dhat_disjoint_pathE {T : UTree X} {γt : ℕ} {y z y' z' : List Bool}
    {SY SZ SY' SZ' : Finset X} (hy : y ≠ []) (hz : z ≠ []) (hy' : y' ≠ []) (hz' : z' ≠ [])
    (hfar : ¬gdist y z < γt) (hfar' : ¬gdist y' z' < γt)
    (hdisj : Disjoint (pairF T γt y z SY SZ) (pairF T γt y' z' SY' SZ'))
    (hdep : depth (deeper y' z') ≤ depth (deeper y z)) :
    Disjoint (dhat γt y z) (pathE y' z') := by
  have hr : deeper y z ≠ [] := by rcases deeper_mem y z with h' | h' <;> rw [h'] <;> assumption
  rw [Finset.disjoint_left]
  intro h hh hp
  have hhd := hh
  unfold dhat at hh
  simp only [hat, Finset.mem_filter] at hh
  set r := deeper y z
  obtain ⟨hhr, hlen⟩ := hh
  -- the root of `i'` below `h`
  obtain ⟨u, hu, hhu⟩ : ∃ u, (u = y' ∨ u = z') ∧ h ∈ ancE u := by
    rcases Finset.mem_symmDiff.mp hp with ⟨h1, -⟩ | ⟨h1, -⟩
    · exact ⟨y', Or.inl rfl, h1⟩
    · exact ⟨z', Or.inr rfl, h1⟩
  have hu0 : u ≠ [] := by rcases hu with rfl | rfl <;> assumption
  have hdu : depth u ≤ depth r := by
    refine le_trans ?_ hdep
    rcases hu with rfl | rfl
    · exact depth_le_deeper_left _ _
    · exact depth_le_deeper_right _ _
  obtain ⟨hpu, h0, -⟩ := (mem_ancE_iff hu0).mp hhu
  obtain ⟨hpr, -, -⟩ := (mem_ancE_iff hr).mp hhr
  have hsame : startIdx u = startIdx r := by
    unfold startIdx; rw [prefix_same_head (List.prefix_refl u) hpu hu0 h0 |>.trans
      (prefix_same_head hpr (List.prefix_refl r) h0 hr)]
  rw [depth_eq hu0, depth_eq hr, hsame] at hdu
  have hs : startIdx r ≤ h.length := by
    obtain ⟨j, hj1, hj2, hj⟩ := (mem_ancE_iff_take hr).mp hhr
    have : h.length = j := by rw [hj, List.length_take]; omega
    omega
  have hlu : h.length ≤ u.length := hpu.length_le
  have hlr : h.length ≤ r.length := hpr.length_le
  have hmem : h ∈ hat γt u := by
    simp only [hat, Finset.mem_filter]
    exact ⟨hhu, by omega⟩
  exact Finset.disjoint_left.mp hdisj (dhat_subset_pairF T hfar hhd)
    (hat_subset_pairF_of_far T hfar' hu hmem)

/-! ### Flipping the states below an edge -/

/- Below an edge on the connecting path of a co-hanging pair lie all the leaves of one test
subtree and none of the other. -/
theorem sides_of_mem_pathE {T : UTree X} {y z : List Bool} (hy0 : y ≠ []) (hz0 : z ≠ [])
    {SY SZ : Finset X} (hnd : T.labels.Nodup)
    (bY : ∀ x ∈ SY, x ∈ T.labels ∧ y <+: uaddr T x) (bZ : ∀ x ∈ SZ, x ∈ T.labels ∧ z <+: uaddr T x)
    (hco : Disjoint (pathE y z) (edgesBelow T y SY ∪ edgesBelow T z SZ)) {h : List Bool}
    (hp : h ∈ pathE y z) :
    (SY ⊆ ubelow T h ∧ Disjoint SZ (ubelow T h)) ∨
      (SZ ⊆ ubelow T h ∧ Disjoint SY (ubelow T h)) := by
  have side : ∀ (u o : List Bool) (Su So : Finset X), u ≠ [] → o ≠ [] →
      (∀ x ∈ Su, x ∈ T.labels ∧ u <+: uaddr T x) → (∀ x ∈ So, x ∈ T.labels ∧ o <+: uaddr T x) →
      h ∉ edgesBelow T o So → h ∈ ancE u → h ∉ ancE o →
      Su ⊆ ubelow T h ∧ Disjoint So (ubelow T h) := by
    intro u o Su So hu0 ho0 bU bO hnE hau hnao
    obtain ⟨hhu, h0, h1⟩ := (mem_ancE_iff hu0).mp hau
    refine ⟨fun x hx => (mem_ubelow_iff hnd (bU x hx).1 h0).mpr (hhu.trans (bU x hx).2), ?_⟩
    rw [Finset.disjoint_left]
    intro x hx hxh
    have hhx := (mem_ubelow_iff hnd (bO x hx).1 h0).mp hxh
    rcases prefix_or_prefix hhx (bO x hx).2 with hho | hoh
    · exact hnao ((mem_ancE_iff ho0).mpr ⟨hho, h0, h1⟩)
    · by_cases hoeq : o = h
      · subst hoeq; exact hnao ((mem_ancE_iff ho0).mpr ⟨List.prefix_refl _, h0, h1⟩)
      · exact hnE (mem_edgesBelow_iff.mpr ⟨hoh, Ne.symm hoeq, x, hx, hhx⟩)
  have hnEY : h ∉ edgesBelow T y SY := fun h' =>
    Finset.disjoint_left.mp hco hp (Finset.mem_union_left _ h')
  have hnEZ : h ∉ edgesBelow T z SZ := fun h' =>
    Finset.disjoint_left.mp hco hp (Finset.mem_union_right _ h')
  rcases Finset.mem_symmDiff.mp hp with ⟨hay, hnaz⟩ | ⟨haz, hnay⟩
  · exact Or.inl (side y z SY SZ hy0 hz0 bY bZ hnEZ hay hnaz)
  · exact Or.inr (side z y SZ SY hz0 hy0 bZ bY hnEY haz hnay)

/- Below an edge off the linkage of a co-hanging pair lie all of the pair's leaves or none. -/
theorem sides_of_notMem_linkage {T : UTree X} {y z : List Bool} (hy0 : y ≠ []) (hz0 : z ≠ [])
    {SY SZ : Finset X} (hnd : T.labels.Nodup)
    (bY : ∀ x ∈ SY, x ∈ T.labels ∧ y <+: uaddr T x) (bZ : ∀ x ∈ SZ, x ∈ T.labels ∧ z <+: uaddr T x)
    {h : List Bool} (h0 : h ≠ []) (h1 : h ≠ [false])
    (hn : h ∉ edgesBelow T y SY ∪ edgesBelow T z SZ ∪ pathE y z) :
    (SY ∪ SZ ⊆ ubelow T h) ∨ Disjoint (SY ∪ SZ) (ubelow T h) := by
  by_contra hcon
  push Not at hcon
  obtain ⟨hns, hnd'⟩ := hcon
  obtain ⟨x', hx', hx'h⟩ := Finset.not_subset.mp hns
  obtain ⟨x, hx, hxh⟩ := Finset.not_disjoint_iff.mp hnd'
  exact hn (mem_linkage_of_splits hnd hy0 hz0 bY bZ h0 h1 ⟨⟨x, hx, hxh⟩, ⟨x', hx', hx'h⟩⟩)

-- Only the proof uses `Fintype X`.
set_option linter.unusedFintypeInType false in
/- The ancestral-state estimate is odd under flipping the states of its leaves. -/
theorem sHat_flipS [Fintype X] {R : RTreeU X} (hR : ∀ w ∈ R.lengths, 0 ≤ w) (σ : X → Bool) :
    sHat R (flipS R.labels.toFinset σ) = -sHat R σ := by
  simp only [sHat]
  rw [projS_flipS]
  have hP : ∀ τ, (margU R true (flipS R.labels.toFinset τ)).toReal = (margU R false τ).toReal :=
    fun τ => by rw [← margU_not_apply R hR true]; rfl
  have hM : ∀ τ, (margU R false (flipS R.labels.toFinset τ)).toReal = (margU R true τ).toReal :=
    fun τ => by rw [← margU_not_apply R hR false]; rfl
  rw [hP, hM, ← sgn_neg, neg_sub]

-- Only the proof uses `Fintype X`.
set_option linter.unusedFintypeInType false in
/- Flipping every state below an edge flips the estimate of a test subtree all of whose leaves
lie below it, and leaves the estimate unchanged if none do. -/
theorem sHat_flipS_below [Fintype X] {R : RTreeU X} (hR : ∀ w ∈ R.lengths, 0 ≤ w)
    {B : Finset X} (σ : X → Bool) :
    (R.labels.toFinset ⊆ B → sHat R (flipS B σ) = -sHat R σ) ∧
      (Disjoint R.labels.toFinset B → sHat R (flipS B σ) = sHat R σ) := by
  constructor
  · intro hsub
    rw [← sHat_flipS hR σ]
    refine sHat_congr R fun x hx => ?_
    have hxB : x ∈ B := hsub (List.mem_toFinset.mpr hx)
    simp [flipS, hxB, List.mem_toFinset.mpr hx]
  · intro hdisj
    refine sHat_congr R fun x hx => ?_
    have hxB : x ∉ B := Finset.disjoint_left.mp hdisj (List.mem_toFinset.mpr hx)
    simp [flipS, hxB]

end WantedExt.Biology.KestenStigumMaxLikelihoodWanted
