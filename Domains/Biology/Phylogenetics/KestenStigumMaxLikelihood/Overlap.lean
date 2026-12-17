/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.KestenStigumMaxLikelihood.RedPanels

/-!
# Realized splits and overlap

An edge of `T#` separating two leaves of a matching leaf set `S` induces on `S` the split of a
vertex of `T⁰`: the leaves of `S` below that vertex are those on one side of the edge. This is
the formal counterpart of the source's remark that `T⁰` and `T#` restricted to a matching leaf set
are isomorphic; it is proved here from the four-point condition.
-/

@[expose] public section

namespace WantedExt.Biology.KestenStigumMaxLikelihoodWanted

open MathlibExt.Biology.Phylogenetics.BalancedMinimumEvolution

variable {X : Type*} [DecidableEq X]

/- The longest common prefix of a list of addresses. -/
def lcpL : List (List Bool) → List Bool
  | [] => []
  | x :: xs => xs.foldl lcp x

theorem prefix_foldl_lcp (xs : List (List Bool)) :
    ∀ (x r : List Bool), r <+: xs.foldl lcp x ↔ r <+: x ∧ ∀ y ∈ xs, r <+: y := by
  induction xs with
  | nil => intro x r; simp
  | cons y ys ih =>
    intro x r
    simp only [List.foldl_cons, List.mem_cons, forall_eq_or_imp]
    rw [ih, prefix_lcp_iff]; tauto

theorem prefix_lcpL {L : List (List Bool)} (hL : L ≠ []) {r : List Bool} :
    r <+: lcpL L ↔ ∀ y ∈ L, r <+: y := by
  rcases L with _ | ⟨x, xs⟩
  · exact absurd rfl hL
  · simp only [lcpL, prefix_foldl_lcp, List.mem_cons, forall_eq_or_imp]

/- Some address of the list does not extend the common prefix by a given bit. -/
theorem exists_not_prefix_lcpL {L : List (List Bool)} (hL : L ≠ []) (c : Bool) :
    ∃ y ∈ L, ¬lcpL L ++ [c] <+: y := by
  by_contra h
  push Not at h
  have := ((prefix_lcpL hL).mpr h).length_le
  simp at this

/- An edge separating the two children of a vertex `m` of the address tree (the edge into the
child `m ++ [c]`, or the root edge when `m` is the empty address), with the side of each
vertex. -/
theorem exists_sep_edge (m : List Bool) (c : Bool) :
    ∃ e β, ∀ y : List Bool, (m ++ [c] <+: y → (e ∈ ancE y ↔ β = true)) ∧
      ((m ++ [!c] <+: y ∨ ¬m <+: y) → (e ∈ ancE y ↔ β = false)) := by
  rcases m with _ | ⟨d, m⟩
  · refine ⟨[true], c, fun y => ⟨fun h => ?_, fun h => ?_⟩⟩
    · obtain ⟨s, rfl⟩ := h
      cases c <;> simp [ancE]
    · rcases h with ⟨s, rfl⟩ | h
      · cases c <;> simp [ancE]
      · exact absurd List.nil_prefix h
  · refine ⟨d :: m ++ [c], true, fun y => ⟨fun h => ?_, fun h => ?_⟩⟩
    · have hy : y ≠ [] := by rintro rfl; simp at h
      simp only [iff_true]
      exact (mem_ancE_iff hy).mpr ⟨h, by simp, by simp⟩
    · simp only [Bool.true_eq_false, iff_false]
      intro he
      have hy : y ≠ [] := by rintro rfl; simp [ancE] at he
      have hp := ((mem_ancE_iff hy).mp he).1
      rcases h with h | h
      · have := prefix_singleton_eq hp h; cases c <;> simp at this
      · exact h ((List.prefix_append _ _).trans hp)

/- Leaves on two sides with no crossing quartet: no edge puts `p₁, q₁` on one side and
`p₂, q₂` on the other. -/
def NoCross (P Q : Finset (List Bool)) : Prop :=
  ∀ e, ∀ p₁ ∈ P, ∀ p₂ ∈ P, ∀ q₁ ∈ Q, ∀ q₂ ∈ Q,
    ¬((e ∈ ancE p₁ ↔ e ∈ ancE q₁) ∧ (e ∈ ancE p₂ ↔ e ∈ ancE q₂) ∧ ¬(e ∈ ancE p₁ ↔ e ∈ ancE p₂))

theorem NoCross.symm {P Q : Finset (List Bool)} (h : NoCross P Q) : NoCross Q P := by
  intro e q₁ hq₁ q₂ hq₂ p₁ hp₁ p₂ hp₂ ⟨h1, h2, h3⟩
  exact h e p₁ hp₁ p₂ hp₂ q₁ hq₁ q₂ hq₂ ⟨h1.symm, h2.symm, fun h4 => h3 (h1.trans
    (h4.trans h2.symm))⟩

theorem exists_child_prefix {m y : List Bool} (h : m <+: y) (hne : m ≠ y) :
    ∃ c, m ++ [c] <+: y := by
  obtain ⟨s, rfl⟩ := h
  rcases s with _ | ⟨c, s⟩
  · exact absurd (by simp) hne
  · exact ⟨c, ⟨s, by simp⟩⟩

/- Leaf addresses: none is a prefix of another. -/
def PrefixFree (P : Finset (List Bool)) : Prop := ∀ y ∈ P, ∀ z ∈ P, y <+: z → y = z

/- **Half of the clade lemma**: if a vertex of the second set lies below the common prefix of
the first, the second set is the set of vertices below its own common prefix. -/
theorem half_clade {P Q : Finset (List Bool)} (hP : P.Nonempty) (hQ : Q.Nonempty)
    (hdisj : Disjoint P Q) (hpf : PrefixFree (P ∪ Q)) (hnc : NoCross P Q)
    {q₀ : List Bool} (hq₀ : q₀ ∈ Q) (hmq : lcpL P.toList <+: q₀) :
    ∃ v, (∀ q ∈ Q, v <+: q) ∧ ∀ p ∈ P, ¬v <+: p := by
  set m := lcpL P.toList with hm
  have hPl : P.toList ≠ [] := by simpa using hP.ne_empty
  have hQl : Q.toList ≠ [] := by simpa using hQ.ne_empty
  have hmP : ∀ p ∈ P, m <+: p := fun p hp => (prefix_lcpL hPl).mp (List.prefix_refl _) p
      (Finset.mem_toList.mpr hp)
  have pf : ∀ {y z : List Bool}, y ∈ P ∪ Q → z ∈ P ∪ Q → y <+: z → y = z :=
    fun hy hz h => hpf _ hy _ hz h
  have nPQ : ∀ {p q : List Bool}, p ∈ P → q ∈ Q → p ≠ q := fun hp hq h =>
    Finset.disjoint_left.mp hdisj hp (h ▸ hq)
  -- the vertices of `P` strictly extend `m`
  have hstrict : ∀ p ∈ P, ∃ c, m ++ [c] <+: p := by
    intro p hp
    refine exists_child_prefix (hmP p hp) fun h => ?_
    rw [← h] at hp
    exact nPQ hp hq₀ (pf (Finset.mem_union_left _ hp) (Finset.mem_union_right _ hq₀) hmq)
  have hside : ∀ c : Bool, ∃ p ∈ P, m ++ [c] <+: p := by
    intro c
    obtain ⟨y, hy, hny⟩ := exists_not_prefix_lcpL hPl (!c)
    rw [Finset.mem_toList] at hy
    obtain ⟨d, hd⟩ := hstrict y hy
    refine ⟨y, hy, ?_⟩
    cases c <;> cases d <;> simp_all
  -- `q₀` strictly extends `m`
  obtain ⟨c₀, hc₀⟩ : ∃ c, m ++ [c] <+: q₀ := by
    refine exists_child_prefix hmq fun h => ?_
    obtain ⟨p, hp⟩ := hP
    exact nPQ hp hq₀ (pf (Finset.mem_union_right _ hq₀) (Finset.mem_union_left _ hp)
      (h ▸ hmP p hp)).symm
  obtain ⟨pc, hpc, hpc'⟩ := hside c₀
  obtain ⟨pn, hpn, hpn'⟩ := hside (!c₀)
  obtain ⟨e, β, he⟩ := exists_sep_edge m c₀
  -- every vertex of `Q` extends `m ++ [c₀]`
  have hQc : ∀ q ∈ Q, m ++ [c₀] <+: q := by
    intro q hq
    by_contra hn
    have hother : m ++ [!c₀] <+: q ∨ ¬m <+: q := by
      by_cases hmq' : m <+: q
      · left
        obtain ⟨d, hd⟩ := exists_child_prefix hmq' fun h => by
          obtain ⟨p, hp⟩ := hP
          exact nPQ hp hq (pf (Finset.mem_union_right _ hq) (Finset.mem_union_left _ hp)
            (h ▸ hmP p hp)).symm
        cases d <;> cases c₀ <;> simp_all
      · exact Or.inr hmq'
    refine hnc e pc hpc pn hpn q₀ hq₀ q hq ⟨?_, ?_, ?_⟩
    · rw [(he pc).1 hpc', (he q₀).1 hc₀]
    · rw [(he pn).2 (Or.inl hpn'), (he q).2 hother]
    · rw [(he pc).1 hpc', (he pn).2 (Or.inl hpn')]; cases β <;> simp
  -- the common prefix of `Q` works
  set m' := lcpL Q.toList with hm'
  have hmQ : ∀ q ∈ Q, m' <+: q := fun q hq => (prefix_lcpL hQl).mp (List.prefix_refl _) q
      (Finset.mem_toList.mpr hq)
  have hcm' : m ++ [c₀] <+: m' := (prefix_lcpL hQl).mpr fun q hq => hQc q (Finset.mem_toList.mp hq)
  refine ⟨m', hmQ, fun p₀ hp₀ hm'p => ?_⟩
  have hstrict' : ∀ q ∈ Q, ∃ c, m' ++ [c] <+: q := by
    intro q hq
    refine exists_child_prefix (hmQ q hq) fun h => ?_
    rw [← h] at hq
    exact nPQ hp₀ hq (pf (Finset.mem_union_right _ hq) (Finset.mem_union_left _ hp₀) hm'p).symm
  have hside' : ∀ c : Bool, ∃ q ∈ Q, m' ++ [c] <+: q := by
    intro c
    obtain ⟨y, hy, hny⟩ := exists_not_prefix_lcpL hQl (!c)
    rw [Finset.mem_toList] at hy
    obtain ⟨d, hd⟩ := hstrict' y hy
    refine ⟨y, hy, ?_⟩
    cases c <;> cases d <;> simp_all
  obtain ⟨d, hd⟩ : ∃ d, m' ++ [d] <+: p₀ := by
    refine exists_child_prefix hm'p fun h => ?_
    obtain ⟨q, hq⟩ := hQ
    exact nPQ hp₀ hq (pf (Finset.mem_union_left _ hp₀) (Finset.mem_union_right _ hq)
      (h ▸ hmQ q hq))
  obtain ⟨qd, hqd, hqd'⟩ := hside' d
  obtain ⟨qn, hqn, hqn'⟩ := hside' (!d)
  have hpn_out : ¬m' <+: pn := by
    intro h
    have := prefix_singleton_eq (hcm'.trans h) hpn'
    cases c₀ <;> simp at this
  obtain ⟨e', β', he'⟩ := exists_sep_edge m' d
  refine hnc e' p₀ hp₀ pn hpn qd hqd qn hqn ⟨?_, ?_, ?_⟩
  · rw [(he' p₀).1 hd, (he' qd).1 hqd']
  · rw [(he' pn).2 (Or.inr hpn_out), (he' qn).2 (Or.inl hqn')]
  · rw [(he' p₀).1 hd, (he' pn).2 (Or.inr hpn_out)]; cases β' <;> simp

/- **The clade lemma**: two nonempty disjoint sets of leaf addresses with no crossing quartet;
one of them is the set of those of its union below some vertex. -/
theorem clade {P Q : Finset (List Bool)} (hP : P.Nonempty) (hQ : Q.Nonempty)
    (hdisj : Disjoint P Q) (hpf : PrefixFree (P ∪ Q)) (hnc : NoCross P Q) :
    ∃ v, ((∀ p ∈ P, v <+: p) ∧ ∀ q ∈ Q, ¬v <+: q) ∨ ((∀ q ∈ Q, v <+: q) ∧ ∀ p ∈ P, ¬v <+: p) := by
  by_cases h : ∃ q ∈ Q, lcpL P.toList <+: q
  · obtain ⟨q₀, hq₀, hmq⟩ := h
    obtain ⟨v, hv⟩ := half_clade hP hQ hdisj hpf hnc hq₀ hmq
    exact ⟨v, Or.inr hv⟩
  · push Not at h
    have hPl : P.toList ≠ [] := by simpa using hP.ne_empty
    exact ⟨lcpL P.toList, Or.inl ⟨fun p hp => (prefix_lcpL hPl).mp (List.prefix_refl _) p
      (Finset.mem_toList.mpr hp), h⟩⟩

variable {T₀ T₁ : UTree X} (hpos₀ : ∀ w ∈ utreeEdgeLengths T₀, 0 < w)
  (hpos₁ : ∀ w ∈ utreeEdgeLengths T₁, 0 < w)
  (hL₀ : ∀ x : X, x ∈ T₀.labels) (hL₁ : ∀ x : X, x ∈ T₁.labels)

include hpos₀ hpos₁ hL₀ hL₁ in
/- **Realized splits**: an edge of `T#` separating two leaves of a matching set `S` induces on
`S` the split of a vertex `v` of `T⁰`: two leaves of `S` are on the same side of the edge exactly
when both or neither lie below `v`. -/
theorem realize {S : Finset X}
    (hM : ∀ y ∈ S, ∀ z ∈ S, edist T₀ (uaddr T₀ y) (uaddr T₀ z) = edist T₁ (uaddr T₁ y) (uaddr T₁ z))
    {f : List Bool} {x y : X} (hx : x ∈ S) (hy : y ∈ S) (hfx : f ∈ ancE (uaddr T₁ x))
    (hfy : f ∉ ancE (uaddr T₁ y)) :
    ∃ v, (∃ a ∈ S, v <+: uaddr T₀ a) ∧ (∃ a ∈ S, ¬v <+: uaddr T₀ a) ∧
      ∀ a ∈ S, ∀ a' ∈ S, ((v <+: uaddr T₀ a ↔ v <+: uaddr T₀ a') ↔
        (f ∈ ancE (uaddr T₁ a) ↔ f ∈ ancE (uaddr T₁ a'))) := by
  classical
  have hT₀ : ∀ w ∈ utreeEdgeLengths T₀, 0 ≤ w := fun w hw => (hpos₀ w hw).le
  have hT₁ : ∀ w ∈ utreeEdgeLengths T₁, 0 ≤ w := fun w hw => (hpos₁ w hw).le
  set A := S.filter fun a => f ∈ ancE (uaddr T₁ a)
  set B := S.filter fun a => f ∉ ancE (uaddr T₁ a)
  -- the edge `f` has positive length
  have hfe : f ∈ edgesT T₁ := pathE_subset_uaddrs (usub_uaddr (hL₁ x)) (usub_uaddr (hL₁ y))
    (Finset.mem_symmDiff.mpr (Or.inl ⟨hfx, hfy⟩))
  have hwf : 0 < uw T₁ f := hpos₁ _ (uw_mem (List.mem_toFinset.mp hfe))
  -- no crossing quartet in `T⁰`
  have hnc : NoCross (A.image (uaddr T₀)) (B.image (uaddr T₀)) := by
    intro e p₁ hp₁ p₂ hp₂ q₁ hq₁ q₂ hq₂ hcross
    obtain ⟨a1, ha1, rfl⟩ := Finset.mem_image.mp hp₁
    obtain ⟨a2, ha2, rfl⟩ := Finset.mem_image.mp hp₂
    obtain ⟨b1, hb1, rfl⟩ := Finset.mem_image.mp hq₁
    obtain ⟨b2, hb2, rfl⟩ := Finset.mem_image.mp hq₂
    simp only [A, B, Finset.mem_filter] at ha1 ha2 hb1 hb2
    have u1 := fun z => usub_uaddr (hL₁ z) (T := T₁)
    have u0 := fun z => usub_uaddr (hL₀ z) (T := T₀)
    -- `f` gives positive weight to `a1 a2 | b1 b2` in `T#`
    have hpos : 0 < qW T₁ (uaddr T₁ a1) (uaddr T₁ a2) (uaddr T₁ b1) (uaddr T₁ b2) := by
      have hq : qsplit (uaddr T₁ a1) (uaddr T₁ a2) (uaddr T₁ b1) (uaddr T₁ b2) f = 1 := by
        unfold qsplit; rw [ite_eq_left]; simp [ha1.2, ha2.2, hb1.2, hb2.2]
      have := Finset.single_le_sum (f := fun e => uw T₁ e *
        qsplit (uaddr T₁ a1) (uaddr T₁ a2) (uaddr T₁ b1) (uaddr T₁ b2) e)
        (fun e _ => mul_nonneg (uw_nonneg hT₁ e) (qsplit_nonneg _ _ _ _ _)) hfe
      simp only [hq, mul_one] at this
      unfold qW; linarith
    have z1 := qW_eq_zero_of_pos hpos
    have hpos' : 0 < qW T₁ (uaddr T₁ a1) (uaddr T₁ a2) (uaddr T₁ b2) (uaddr T₁ b1) := by
      rw [← qW_swap34]; exact hpos
    have z2 := qW_eq_zero_of_pos hpos'
    have m := fun z hz z' hz' => (hM z hz z' hz').symm
    obtain ⟨w1, -⟩ := qW_transfer hT₁ hT₀ (u1 a1) (u1 a2) (u1 b1) (u1 b2) (u0 a1) (u0 a2) (u0 b1)
      (u0 b2) (m a1 ha1.1 a2 ha2.1) (m a1 ha1.1 b1 hb1.1) (m a1 ha1.1 b2 hb2.1)
      (m a2 ha2.1 b1 hb1.1) (m a2 ha2.1 b2 hb2.1) (m b1 hb1.1 b2 hb2.1) z1 z2
    have := qsplit_eq_zero_of_qW hpos₀ (u0 a1) (u0 a2) w1 e
    unfold qsplit at this
    rw [ite_eq_right_iff] at this
    exact absurd (this (by tauto)) one_ne_zero
  have hxA : x ∈ A := Finset.mem_filter.mpr ⟨hx, hfx⟩
  have hyB : y ∈ B := Finset.mem_filter.mpr ⟨hy, hfy⟩
  have inj : ∀ {a b : X}, uaddr T₀ a <+: uaddr T₀ b → a = b := fun h =>
    uaddr_inj (hL₀ _) (hL₀ _) (eq_of_leaf_prefix (usub_uaddr (hL₀ _)) h
      (by rw [usub_uaddr (hL₀ _)]; rfl)).symm
  have hdisj : Disjoint (A.image (uaddr T₀)) (B.image (uaddr T₀)) := by
    rw [Finset.disjoint_left]
    intro p hpA hpB
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hpA
    obtain ⟨b, hb, hab⟩ := Finset.mem_image.mp hpB
    have := inj (hab ▸ List.prefix_refl _ : uaddr T₀ b <+: uaddr T₀ a)
    subst this
    simp only [A, B, Finset.mem_filter] at ha hb; exact hb.2 ha.2
  have hpf : PrefixFree (A.image (uaddr T₀) ∪ B.image (uaddr T₀)) := by
    intro p hp q hq hpq
    have h1 : ∃ a, uaddr T₀ a = p := by
      rcases Finset.mem_union.mp hp with h | h <;> obtain ⟨a, -, ha⟩ := Finset.mem_image.mp h <;>
        exact ⟨a, ha⟩
    have h2 : ∃ b, uaddr T₀ b = q := by
      rcases Finset.mem_union.mp hq with h | h <;> obtain ⟨a, -, ha⟩ := Finset.mem_image.mp h <;>
        exact ⟨a, ha⟩
    obtain ⟨a, rfl⟩ := h1
    obtain ⟨b, rfl⟩ := h2
    rw [inj hpq]
  obtain ⟨v, hv⟩ := clade ⟨_, Finset.mem_image_of_mem _ hxA⟩ ⟨_, Finset.mem_image_of_mem _ hyB⟩
    hdisj hpf hnc
  have memA : ∀ a ∈ S, a ∈ A ↔ f ∈ ancE (uaddr T₁ a) := fun a ha => by simp [A, ha]
  have memB : ∀ a ∈ S, a ∈ B ↔ f ∉ ancE (uaddr T₁ a) := fun a ha => by simp [B, ha]
  rcases hv with ⟨hP, hQ⟩ | ⟨hQ, hP⟩
  · have key : ∀ a ∈ S, v <+: uaddr T₀ a ↔ f ∈ ancE (uaddr T₁ a) := by
      intro a ha
      by_cases hf : f ∈ ancE (uaddr T₁ a)
      · exact ⟨fun _ => hf, fun _ => hP _ (Finset.mem_image_of_mem _ ((memA a ha).mpr hf))⟩
      · exact ⟨fun h => absurd h (hQ _ (Finset.mem_image_of_mem _ ((memB a ha).mpr hf))),
          fun h => absurd h hf⟩
    refine ⟨v, ⟨x, hx, (key x hx).mpr hfx⟩, ⟨y, hy, fun h => hfy ((key y hy).mp h)⟩,
      fun a ha a' ha' => ?_⟩
    rw [key a ha, key a' ha']
  · have key : ∀ a ∈ S, v <+: uaddr T₀ a ↔ f ∉ ancE (uaddr T₁ a) := by
      intro a ha
      by_cases hf : f ∈ ancE (uaddr T₁ a)
      · exact ⟨fun h => absurd h (hP _ (Finset.mem_image_of_mem _ ((memA a ha).mpr hf))),
          fun h => absurd hf h⟩
      · exact ⟨fun _ => hf, fun _ => hQ _ (Finset.mem_image_of_mem _ ((memB a ha).mpr hf))⟩
    refine ⟨v, ⟨y, hy, (key y hy).mpr hfy⟩, ⟨x, hx, fun h => (key x hx).mp h hfx⟩,
      fun a ha a' ha' => ?_⟩
    rw [key a ha, key a' ha']
    tauto

/-! ### Edges at a median -/

/- At the median of three vertices, an edge not above the median is above at most one of
them. -/
theorem med_one {b1 b2 b3 : List Bool} (h1 : b1 ≠ []) (h2 : b2 ≠ []) (h3 : b3 ≠ []) {e : List Bool}
    (he : e ∉ ancE (med b1 b2 b3)) :
    ¬(e ∈ ancE b1 ∧ e ∈ ancE b2) ∧ ¬(e ∈ ancE b1 ∧ e ∈ ancE b3) ∧ ¬(e ∈ ancE b2 ∧ e ∈ ancE b3) := by
  rw [mem_ancE_med h1 h2 h3] at he
  tauto

theorem pig3 {α : Type*} {a1 a2 a3 : α} (h12 : a1 ≠ a2) (h13 : a1 ≠ a3) (h23 : a2 ≠ a3)
    (P Q : α → Prop) (k1 : P a1 ∨ Q a1) (k2 : P a2 ∨ Q a2) (k3 : P a3 ∨ Q a3) :
    ∃ i j, i ≠ j ∧ i ∈ [a1, a2, a3] ∧ j ∈ [a1, a2, a3] ∧ ((P i ∧ P j) ∨ (Q i ∧ Q j)) := by
  rcases k1 with k1 | k1 <;> rcases k2 with k2 | k2
  · exact ⟨a1, a2, h12, by simp, by simp, Or.inl ⟨k1, k2⟩⟩
  · rcases k3 with k3 | k3
    · exact ⟨a1, a3, h13, by simp, by simp, Or.inl ⟨k1, k3⟩⟩
    · exact ⟨a2, a3, h23, by simp, by simp, Or.inr ⟨k2, k3⟩⟩
  · rcases k3 with k3 | k3
    · exact ⟨a2, a3, h23, by simp, by simp, Or.inl ⟨k2, k3⟩⟩
    · exact ⟨a1, a3, h13, by simp, by simp, Or.inr ⟨k1, k3⟩⟩
  · exact ⟨a1, a2, h12, by simp, by simp, Or.inr ⟨k1, k2⟩⟩

theorem two_med {b1 b2 b3 : List Bool} (n1 : b1 ≠ []) (n2 : b2 ≠ []) (n3 : b3 ≠ [])
    {e i j : List Bool} (hij : i ≠ j) (hi : i ∈ [b1, b2, b3]) (hj : j ∈ [b1, b2, b3])
    (hei : e ∈ ancE i) (hej : e ∈ ancE j) : e ∈ ancE (med b1 b2 b3) := by
  rw [mem_ancE_med n1 n2 n3]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi hj
  rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl
  all_goals first
    | exact absurd rfl hij
    | exact Or.inl ⟨hei, hej⟩
    | exact Or.inl ⟨hej, hei⟩
    | exact Or.inr (Or.inl ⟨hei, hej⟩)
    | exact Or.inr (Or.inl ⟨hej, hei⟩)
    | exact Or.inr (Or.inr ⟨hei, hej⟩)
    | exact Or.inr (Or.inr ⟨hej, hei⟩)

omit [DecidableEq X] in
/- **The edges at a median of three leaves**: an edge joining the median of three distinct leaf
addresses to a neighbour separates one of the three from the other two. -/
theorem med_edge_sep {T : UTree X} {b1 b2 b3 m' : List Bool} {x1 x2 x3 : X}
    (hb1 : usub T b1 = some (.leaf x1)) (hb2 : usub T b2 = some (.leaf x2))
    (hb3 : usub T b3 = some (.leaf x3)) (h12 : b1 ≠ b2) (h13 : b1 ≠ b3) (h23 : b2 ≠ b3)
    {tm tm' : RTree X} (hm : usub T (med b1 b2 b3) = some tm) (hm' : usub T m' = some tm')
    {f : List Bool} (hf : pathE (med b1 b2 b3) m' = {f}) :
    ¬(f ∈ ancE b1 ↔ f ∈ ancE b2) ∨ ¬(f ∈ ancE b1 ↔ f ∈ ancE b3) ∨
      ¬(f ∈ ancE b2 ↔ f ∈ ancE b3) := by
  set m := med b1 b2 b3 with hmdef
  have n1 := ne_nil_of_usub hb1
  have n2 := ne_nil_of_usub hb2
  have n3 := ne_nil_of_usub hb3
  have hm0 := ne_nil_of_usub hm
  have hm0' := ne_nil_of_usub hm'
  have maj := mem_ancE_med n1 n2 n3
  rw [← hmdef] at maj
  -- leaves are not below one another
  have lf : ∀ {b c : List Bool} {x : X}, usub T b = some (.leaf x) → c ∈ [b1, b2, b3] →
      b <+: c → b = c := by
    intro b c x hb hc hbc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    have hs : (usub T c).isSome := by
      rcases hc with rfl | rfl | rfl <;> simp [hb1, hb2, hb3]
    exact (eq_of_leaf_prefix hb hbc hs).symm
  have pig := pig3 h12 h13 h23
  have two : ∀ e i j, i ≠ j → i ∈ [b1, b2, b3] → j ∈ [b1, b2, b3] → e ∈ ancE i → e ∈ ancE j →
      e ∈ ancE m := fun e i j hij hi hj hei hej => two_med n1 n2 n3 hij hi hj hei hej
  by_contra hall
  rw [not_or, not_or, not_not, not_not, not_not] at hall
  obtain ⟨e12, e13, e23⟩ := hall
  have hfm : f ∈ pathE m m' := by rw [hf]; exact Finset.mem_singleton_self f
  have hother : ∀ e, e ≠ f → (e ∈ ancE m ↔ e ∈ ancE m') := fun e he => by
    by_contra h
    have : e ∈ pathE m m' := by
      unfold pathE
      rw [Finset.mem_symmDiff]
      by_cases h1 : e ∈ ancE m
      · exact Or.inl ⟨h1, fun h2 => h ⟨fun _ => h2, fun _ => h1⟩⟩
      · exact Or.inr ⟨by by_contra h2; exact h ⟨fun h3 => absurd h3 h1, fun h3 => absurd h3 h2⟩,
          h1⟩
    rw [hf, Finset.mem_singleton] at this; exact he this
  have edge : ∀ {e v : List Bool}, v ≠ [] → e <+: v → e ≠ [] → e ≠ [false] → e ∈ ancE v :=
    fun hv h h0 h1 => (mem_ancE_iff hv).mpr ⟨h, h0, h1⟩
  rcases Finset.mem_symmDiff.mp hfm with ⟨hfm1, hfm2⟩ | ⟨hfm1, hfm2⟩
  · -- `f` is above the median and so above all three leaves; it is the edge above `m`
    have hall : f ∈ ancE b1 ∧ f ∈ ancE b2 ∧ f ∈ ancE b3 := by
      rw [maj] at hfm1; rcases hfm1 with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
      · exact ⟨h, e12.mp h, e13.mp h⟩
      · exact ⟨e12.mpr h, h, e23.mp h⟩
      · exact ⟨h, e12.mp h, e13.mp h⟩
    obtain ⟨hfp, hf0, hf1⟩ := (mem_ancE_iff hm0).mp hfm1
    have hm1 : m ≠ [false] := fun h => by rw [h] at hfm1; simp [ancE] at hfm1
    have hfmm : f = m := by
      by_contra hne
      have := (hother m (Ne.symm hne)).mp (edge hm0 (List.prefix_refl _) hm0 hm1)
      exact hfm2 (edge hm0' (hfp.trans ((mem_ancE_iff hm0').mp this).1) hf0 hf1)
    rw [hfmm] at hall
    have bin : ∀ {b : List Bool} {x : X}, usub T b = some (.leaf x) → b ∈ [b1, b2, b3] →
        m ∈ ancE b → m ++ [false] ∈ ancE b ∨ m ++ [true] ∈ ancE b := by
      intro b x hbx hb hmb
      have hb0 := ne_nil_of_usub hbx
      have hpb := ((mem_ancE_iff hb0).mp hmb).1
      have hne : m ≠ b := by
        intro h
        -- the median would be a leaf above the other leaves
        have hb' : b = b1 ∨ b = b2 ∨ b = b3 := by simpa using hb
        rcases hb' with rfl | rfl | rfl
        · exact h12 (lf hbx (by simp) (h ▸ ((mem_ancE_iff n2).mp hall.2.1).1))
        · exact h12 (lf hbx (by simp) (h ▸ ((mem_ancE_iff n1).mp hall.1).1)).symm
        · exact h13 (lf hbx (by simp) (h ▸ ((mem_ancE_iff n1).mp hall.1).1)).symm
      obtain ⟨c, hc⟩ := exists_child_prefix hpb hne
      have : m ++ [c] ∈ ancE b := edge hb0 hc (by simp) (by
        intro h; have := congrArg List.length h; simp only [List.length_append, List.length_cons,
            List.length_nil, zero_add, Nat.add_eq_right, List.length_eq_zero_iff] at this
        exact hm0 this)
      cases c
      · exact Or.inl this
      · exact Or.inr this
    obtain ⟨i, j, hij, hi, hj, hP⟩ := pig (fun b => m ++ [false] ∈ ancE b)
      (fun b => m ++ [true] ∈ ancE b) (bin hb1 (by simp) hall.1) (bin hb2 (by simp) hall.2.1)
      (bin hb3 (by simp) hall.2.2)
    rcases hP with ⟨hi', hj'⟩ | ⟨hi', hj'⟩
    · have := ((mem_ancE_iff hm0).mp (two _ i j hij hi hj hi' hj')).1.length_le; simp at this
    · have := ((mem_ancE_iff hm0).mp (two _ i j hij hi hj hi' hj')).1.length_le; simp at this
  · -- `f` is below the median and above none of the leaves; it is the edge above `m'`
    have hnone : f ∉ ancE b1 ∧ f ∉ ancE b2 ∧ f ∉ ancE b3 := by
      refine ⟨fun h => hfm2 ?_, fun h => hfm2 ?_, fun h => hfm2 ?_⟩ <;> rw [maj]
      · exact Or.inl ⟨h, e12.mp h⟩
      · exact Or.inl ⟨e12.mpr h, h⟩
      · exact Or.inr (Or.inr ⟨e13.mpr h, h⟩)
    obtain ⟨hfp, hf0, hf1⟩ := (mem_ancE_iff hm0').mp hfm1
    have hm1' : m' ≠ [false] := fun h => by rw [h] at hfm1; simp [ancE] at hfm1
    have hffm : f = m' := by
      by_contra hne
      have := (hother m' (Ne.symm hne)).mpr (edge hm0' (List.prefix_refl _) hm0' hm1')
      exact hfm2 (edge hm0 (hfp.trans ((mem_ancE_iff hm0).mp this).1) hf0 hf1)
    -- every edge above `m` is a proper prefix of `m'`
    have hup : ∀ e ∈ ancE m, e <+: m' ∧ e ≠ m' := fun e he => by
      have hne : e ≠ f := fun h => hfm2 (h ▸ he)
      exact ⟨((mem_ancE_iff hm0').mp ((hother e hne).mp he)).1, fun h => hne (h.trans hffm.symm)⟩
    -- leaves in a bin give an edge above `m` that is not a proper prefix of `m'`
    have bad : ∀ e, ¬(e <+: m' ∧ e ≠ m') → ∀ i j, i ≠ j → i ∈ [b1, b2, b3] → j ∈ [b1, b2, b3] →
        e ∈ ancE i → e ∈ ancE j → False := fun e he i j hij hi hj hei hej =>
      he (hup e (two e i j hij hi hj hei hej))
    have mem3 : ∀ {P : List Bool → Prop}, P b1 → P b2 → P b3 → ∀ b ∈ [b1, b2, b3], P b := by
      intro P k1 k2 k3 b hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl | rfl <;> assumption
    have hnone' : ∀ b ∈ [b1, b2, b3], f ∉ ancE b := mem3 hnone.1 hnone.2.1 hnone.2.2
    have hleaf : ∀ b ∈ [b1, b2, b3], ∃ x, usub T b = some (.leaf x) :=
      mem3 ⟨x1, hb1⟩ ⟨x2, hb2⟩ ⟨x3, hb3⟩
    -- the parent of `m'`
    obtain ⟨p, c, hpc⟩ : ∃ p c, m' = p ++ [c] := by
      refine ⟨m'.dropLast, m'.getLast hm0', ?_⟩
      exact (List.dropLast_append_getLast hm0').symm
    have hcf : ∀ b ∈ [b1, b2, b3], ∀ d, p ++ [d] <+: b → d = !c := by
      intro b hb d hd
      by_contra hne
      have hdc : d = c := by revert hne; cases d <;> cases c <;> simp
      subst hdc
      obtain ⟨x, hbx⟩ := hleaf b hb
      have hm1'' : p ++ [d] ≠ [false] := fun h => hm1' (hpc.trans h)
      apply hnone' b hb
      rw [hffm, hpc]
      exact edge (ne_nil_of_usub hbx) hd (by simp) hm1''
    by_cases hp : p ≠ [] ∧ p ≠ [false]
    · -- the parent edge of `m'` is above the median, so above two leaves; they lie below the
      -- other child of `p`
      have hp' : p ∈ ancE m := (hother p (fun h => by
        rw [hffm, hpc] at h; have := congrArg List.length h; simp at this)).mpr
        (edge hm0' (by rw [hpc]; exact List.prefix_append _ _) hp.1 hp.2)
      rw [maj] at hp'
      have step : ∀ b ∈ [b1, b2, b3], p ∈ ancE b → p ++ [!c] ∈ ancE b := by
        intro b hb hpb
        obtain ⟨x, hbx⟩ := hleaf b hb
        have hb0 := ne_nil_of_usub hbx
        have hpb' := ((mem_ancE_iff hb0).mp hpb).1
        have hne : p ≠ b := by
          intro h; subst h
          have := usub_leaf_append hbx (s := [c]) (by simp)
          rw [← hpc, hm'] at this; cases this
        obtain ⟨d, hd⟩ := exists_child_prefix hpb' hne
        rw [hcf b hb d hd] at hd
        have hn1 : p ++ [!c] ≠ [false] := by
          intro h
          have := congrArg List.length h
          simp only [List.length_append, List.length_cons, List.length_nil, zero_add,
              Nat.add_eq_right, List.length_eq_zero_iff] at this
          exact hp.1 this
        exact edge hb0 hd (by simp) hn1
      have nb : ¬(p ++ [!c] <+: m' ∧ p ++ [!c] ≠ m') := by
        rintro ⟨h, -⟩; rw [hpc] at h
        have := prefix_singleton_eq h (List.prefix_refl _); cases c <;> simp at this
      rcases hp' with ⟨k1, k2⟩ | ⟨k1, k2⟩ | ⟨k1, k2⟩
      · exact bad _ nb b1 b2 h12 (by simp) (by simp) (step b1 (by simp) k1) (step b2 (by simp) k2)
      · exact bad _ nb b2 b3 h23 (by simp) (by simp) (step b2 (by simp) k1) (step b3 (by simp) k2)
      · exact bad _ nb b1 b3 h13 (by simp) (by simp) (step b1 (by simp) k1) (step b3 (by simp) k2)
    · -- `m'` is a child of the root vertex or the right root vertex
      have hT : ∀ {b : List Bool}, [true] ∈ ancE b ↔ ∃ r, b = true :: r := by
        intro b
        rcases b with _ | ⟨a, r⟩
        · simp [ancE]
        · cases a <;> simp [ancE]
      have hF : ∀ {b : List Bool} {d : Bool}, [false, d] ∈ ancE b ↔ ∃ r, b = false :: d :: r := by
        intro b d
        rcases b with _ | ⟨a, r⟩
        · simp [ancE]
        · rcases r with _ | ⟨e, r⟩ <;> cases a <;> simp [ancE]
      have classify : ∀ b ∈ [b1, b2, b3], (∃ r, b = true :: r) ∨ b = [false] ∨
          ∃ d r, b = false :: d :: r := by
        intro b hb
        obtain ⟨x, hbx⟩ := hleaf b hb
        rcases b with _ | ⟨a, r⟩
        · exact absurd rfl (ne_nil_of_usub hbx)
        · cases a
          · rcases r with _ | ⟨d, r⟩
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr ⟨d, r, rfl⟩)
          · exact Or.inl ⟨r, rfl⟩
      have hfl : [false] ∈ [b1, b2, b3] → ∀ b ∈ [b1, b2, b3], b ≠ [false] → ∃ r, b = true :: r := by
        intro h0 b hb hne
        obtain ⟨x, hx⟩ := hleaf _ h0
        rcases classify b hb with h | h | ⟨d, r, rfl⟩
        · exact h
        · exact absurd h hne
        · exact absurd (lf hx hb ⟨d :: r, rfl⟩) (fun h => hne h.symm)
      have hp2 : p = [] ∨ p = [false] := by
        by_contra h; push Not at h; exact hp h
      -- at most one of the three leaves is `[false]`
      have two_ne : ∃ i j, i ≠ j ∧ i ∈ [b1, b2, b3] ∧ j ∈ [b1, b2, b3] ∧ i ≠ [false] ∧
          j ≠ [false] := by
        by_cases k1 : b1 = [false]
        · exact ⟨b2, b3, h23, by simp, by simp, fun h => h12 (k1.trans h.symm),
            fun h => h13 (k1.trans h.symm)⟩
        · by_cases k2 : b2 = [false]
          · exact ⟨b1, b3, h13, by simp, by simp, k1, fun h => h23 (k2.trans h.symm)⟩
          · exact ⟨b1, b2, h12, by simp, by simp, k1, k2⟩
      have hnb : ∀ e, ¬(e <+: m' ∧ e ≠ m') → (∃ i j, i ≠ j ∧ i ∈ [b1, b2, b3] ∧
          j ∈ [b1, b2, b3] ∧ e ∈ ancE i ∧ e ∈ ancE j) → False := by
        rintro e he ⟨i, j, hij, hi, hj, hei, hej⟩; exact bad e he i j hij hi hj hei hej
      rcases hp2 with rfl | rfl
      · -- `m' = [true]`: no leaf is on the right
        simp only [List.nil_append] at hpc
        have hc : c = true := by
          rcases c with _ | _
          · exact absurd hpc hm1'
          · rfl
        subst hc
        have hnT : ∀ b ∈ [b1, b2, b3], ¬∃ r, b = true :: r := fun b hb h =>
          hnone' b hb (by rw [hffm, hpc]; exact hT.mpr h)
        by_cases h0 : [false] ∈ [b1, b2, b3]
        · obtain ⟨i, -, -, hi, -, hi0, -⟩ := two_ne
          exact hnT i hi (hfl h0 i hi hi0)
        · have cl : ∀ b ∈ [b1, b2, b3], ∃ d r, b = false :: d :: r := fun b hb => by
            rcases classify b hb with h | h | h
            · exact absurd h (hnT b hb)
            · exact absurd (h ▸ hb) h0
            · exact h
          have bin : ∀ b ∈ [b1, b2, b3], [false, false] ∈ ancE b ∨ [false, true] ∈ ancE b :=
            fun b hb => by
              obtain ⟨d, r, rfl⟩ := cl b hb
              cases d
              · exact Or.inl (hF.mpr ⟨r, rfl⟩)
              · exact Or.inr (hF.mpr ⟨r, rfl⟩)
          obtain ⟨i, j, hij, hi, hj, hP⟩ := pig (fun b => [false, false] ∈ ancE b)
            (fun b => [false, true] ∈ ancE b) (bin b1 (by simp)) (bin b2 (by simp))
            (bin b3 (by simp))
          rcases hP with ⟨k1, k2⟩ | ⟨k1, k2⟩
          · exact hnb [false, false] (by rw [hpc]; simp) ⟨i, j, hij, hi, hj, k1, k2⟩
          · exact hnb [false, true] (by rw [hpc]; simp) ⟨i, j, hij, hi, hj, k1, k2⟩
      · -- `m' = [false, c]`
        by_cases h0 : [false] ∈ [b1, b2, b3]
        · obtain ⟨i, j, hij, hi, hj, hi0, hj0⟩ := two_ne
          exact hnb [true] (by rw [hpc]; simp) ⟨i, j, hij, hi, hj, hT.mpr (hfl h0 i hi hi0),
            hT.mpr (hfl h0 j hj hj0)⟩
        · have bin : ∀ b ∈ [b1, b2, b3], [false, !c] ∈ ancE b ∨ [true] ∈ ancE b := fun b hb => by
            rcases classify b hb with h | h | ⟨d, r, rfl⟩
            · exact Or.inr (hT.mpr h)
            · exact absurd (h ▸ hb) h0
            · have := hcf _ hb d ⟨r, rfl⟩
              subst this
              exact Or.inl (hF.mpr ⟨r, rfl⟩)
          obtain ⟨i, j, hij, hi, hj, hP⟩ := pig (fun b => [false, !c] ∈ ancE b)
            (fun b => [true] ∈ ancE b) (bin b1 (by simp)) (bin b2 (by simp)) (bin b3 (by simp))
          rcases hP with ⟨k1, k2⟩ | ⟨k1, k2⟩
          · refine hnb [false, !c] ?_ ⟨i, j, hij, hi, hj, k1, k2⟩
            rw [hpc]; rintro ⟨h, -⟩
            have := h.eq_of_length (by simp)
            cases c <;> simp at this
          · exact hnb [true] (by rw [hpc]; simp) ⟨i, j, hij, hi, hj, k1, k2⟩

end WantedExt.Biology.KestenStigumMaxLikelihoodWanted
