/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.KestenStigumMaxLikelihood.Distinguishing

/-!
# Tree geometry by ancestral edges

In the address model a vertex `a` is determined by its set of ancestral edges `ancE a` (the
edges on its path to the root `[false]`), and the edges separating two vertices are those
ancestral to exactly one of them. This file records the resulting description of meets,
medians, distances and quartets: the meet of two vertices has as ancestral edges the
intersection, a distance is a sum of edge weights over separating edges, and each edge
contributes to the four distances of a quartet according to the split it induces.
-/

@[expose] public section

namespace WantedExt.Biology.KestenStigumMaxLikelihoodWanted

open MathlibExt.Biology.Phylogenetics.BalancedMinimumEvolution

/-! ### Longest common prefixes and meets -/

-- The longest common prefix of two lists of bits.
def lcp : List Bool → List Bool → List Bool
  | x :: p, y :: q => if x = y then x :: lcp p q else []
  | _, _ => []

theorem prefix_lcp_iff {p q r : List Bool} : r <+: lcp p q ↔ r <+: p ∧ r <+: q := by
  induction p generalizing q r with
  | nil => cases q <;> cases r <;> simp [lcp]
  | cons x p ih =>
    rcases q with _ | ⟨y, q⟩
    · cases r <;> simp [lcp]
    · rcases r with _ | ⟨z, r⟩
      · simp
      · by_cases hxy : x = y
        · subst hxy
          simp only [lcp, ite_true, List.cons_prefix_cons, ih]
          tauto
        · simp only [lcp, hxy, ite_false, List.cons_prefix_cons]
          constructor
          · intro h; exact absurd h (by simp)
          · rintro ⟨⟨rfl, -⟩, ⟨rfl, -⟩⟩; exact absurd rfl hxy

theorem lcp_prefix_left (p q : List Bool) : lcp p q <+: p :=
  (prefix_lcp_iff.mp (List.prefix_refl _)).1

theorem lcp_prefix_right (p q : List Bool) : lcp p q <+: q :=
  (prefix_lcp_iff.mp (List.prefix_refl _)).2

/- The meet of two vertices: the deepest common vertex on their paths to the root `[false]`. -/
def meet : List Bool → List Bool → List Bool
  | false :: p, false :: q => false :: lcp p q
  | true :: p, true :: q => true :: lcp p q
  | _, _ => [false]

theorem ancE_meet {a b : List Bool} (ha : a ≠ []) (hb : b ≠ []) :
    ancE (meet a b) = ancE a ∩ ancE b := by
  ext e
  rw [Finset.mem_inter, mem_ancE_iff ha, mem_ancE_iff hb]
  rcases a with _ | ⟨x, p⟩
  · exact absurd rfl ha
  rcases b with _ | ⟨y, q⟩
  · exact absurd rfl hb
  cases x <;> cases y
  · rw [show meet (false :: p) (false :: q) = false :: lcp p q from rfl,
      mem_ancE_iff (by simp)]
    rcases e with _ | ⟨z, r⟩
    · simp
    · simp only [List.cons_prefix_cons, prefix_lcp_iff]
      tauto
  · rw [show meet (false :: p) (true :: q) = [false] from rfl, mem_ancE_iff (by simp)]
    rcases e with _ | ⟨z, r⟩
    · simp
    · simp only [List.cons_prefix_cons]
      constructor
      · rintro ⟨⟨rfl, hr⟩, -, h1⟩; exact absurd (by rw [List.prefix_nil.mp hr]) h1
      · rintro ⟨⟨⟨rfl, -⟩, -⟩, ⟨h, -⟩, -⟩; exact absurd h (by simp)
  · rw [show meet (true :: p) (false :: q) = [false] from rfl, mem_ancE_iff (by simp)]
    rcases e with _ | ⟨z, r⟩
    · simp
    · simp only [List.cons_prefix_cons]
      constructor
      · rintro ⟨⟨rfl, hr⟩, -, h1⟩; exact absurd (by rw [List.prefix_nil.mp hr]) h1
      · rintro ⟨⟨⟨rfl, -⟩, -⟩, ⟨h, -⟩, -⟩; exact absurd h (by simp)
  · rw [show meet (true :: p) (true :: q) = true :: lcp p q from rfl, mem_ancE_iff (by simp)]
    rcases e with _ | ⟨z, r⟩
    · simp
    · simp only [List.cons_prefix_cons, prefix_lcp_iff]
      tauto

theorem meet_ne_nil (a b : List Bool) : meet a b ≠ [] := by
  unfold meet; split <;> simp

theorem meet_comm (a b : List Bool) : meet a b = meet b a := by
  rcases a with _ | ⟨x, p⟩ <;> rcases b with _ | ⟨y, q⟩
  · rfl
  · cases y <;> rfl
  · cases x <;> rfl
  · have h : ∀ p q : List Bool, lcp p q = lcp q p := by
      intro p q
      have h1 : lcp p q <+: lcp q p := prefix_lcp_iff.mpr
          ⟨lcp_prefix_right _ _, lcp_prefix_left _ _⟩
      have h2 : lcp q p <+: lcp p q := prefix_lcp_iff.mpr
          ⟨lcp_prefix_right _ _, lcp_prefix_left _ _⟩
      exact h1.eq_of_length (le_antisymm h1.length_le h2.length_le)
    cases x <;> cases y <;> simp [meet, h]

variable {X : Type*}

theorem usub_meet_isSome {T : UTree X} {a b : List Bool} (ha : (usub T a).isSome) :
    (usub T (meet a b)).isSome := by
  rcases a with _ | ⟨x, p⟩
  · simp [usub] at ha
  rcases b with _ | ⟨y, q⟩
  · cases x <;> simp [meet, usub, rsub_nil]
  · cases x <;> cases y
    · exact usub_isSome_of_prefix (List.cons_prefix_cons.mpr ⟨rfl, lcp_prefix_left p q⟩)
        (meet_ne_nil _ _) ha
    · simp [meet, usub, rsub_nil]
    · simp [meet, usub, rsub_nil]
    · exact usub_isSome_of_prefix (List.cons_prefix_cons.mpr ⟨rfl, lcp_prefix_left p q⟩)
        (meet_ne_nil _ _) ha

/-! ### Ancestral edges form chains -/

theorem ancE_chain {a e e' : List Bool} (he : e ∈ ancE a) (he' : e' ∈ ancE a) :
    e <+: e' ∨ e' <+: e := by
  have ha : a ≠ [] := by rintro rfl; simp [ancE] at he
  exact prefix_or_prefix ((mem_ancE_iff ha).mp he).1 ((mem_ancE_iff ha).mp he').1

theorem ancE_down {a e e' : List Bool} (he : e ∈ ancE a) (h : e' <+: e) (h0 : e' ≠ [])
    (h1 : e' ≠ [false]) : e' ∈ ancE a := by
  have ha : a ≠ [] := by rintro rfl; simp [ancE] at he
  exact (mem_ancE_iff ha).mpr ⟨h.trans ((mem_ancE_iff ha).mp he).1, h0, h1⟩

theorem ancE_down' {a c e : List Bool} (he : e ≠ [] ∧ e ≠ [false]) (hec : e <+: c)
    (hca : c <+: a) : e ∈ ancE a := by
  have ha : a ≠ [] := by rintro rfl; exact he.1 (List.prefix_nil.mp (hec.trans hca))
  exact (mem_ancE_iff ha).mpr ⟨hec.trans hca, he.1, he.2⟩

theorem ancE_ne {a e : List Bool} (he : e ∈ ancE a) : e ≠ [] ∧ e ≠ [false] := by
  have ha : a ≠ [] := by rintro rfl; simp [ancE] at he
  exact ((mem_ancE_iff ha).mp he).2

/-! ### Distances by separating edges -/

-- The edges of a tree.
def edgesT (T : UTree X) : Finset (List Bool) := (uaddrs T).toFinset

-- Whether an edge separates two vertices (is ancestral to exactly one of them).
noncomputable def sep (a b e : List Bool) : ℝ :=
  open scoped Classical in if (e ∈ ancE a ↔ e ∈ ancE b) then 0 else 1

theorem mem_pathE_iff_sep {a b e : List Bool} : e ∈ pathE a b ↔ sep a b e = 1 := by
  classical
  unfold pathE sep
  rw [Finset.mem_symmDiff]
  split_ifs with h
  · simp [h]
  · simp only [iff_true]; tauto

theorem edist_eq_sum_sep {T : UTree X} {a b : List Bool} {tA tB : RTree X}
    (ha : usub T a = some tA) (hb : usub T b = some tB) :
    edist T a b = ∑ e ∈ edgesT T, uw T e * sep a b e := by
  classical
  unfold edist
  calc ∑ e ∈ pathE a b, uw T e = ∑ e ∈ pathE a b, uw T e * sep a b e :=
        Finset.sum_congr rfl fun e he => by rw [mem_pathE_iff_sep.mp he, mul_one]
    _ = ∑ e ∈ edgesT T, uw T e * sep a b e := by
        refine Finset.sum_subset (pathE_subset_uaddrs ha hb) (fun e _ he => ?_)
        rw [show sep a b e = 0 by
          by_contra h
          have : sep a b e = 1 := by unfold sep at h ⊢; split_ifs at h ⊢ <;> simp_all
          exact he (mem_pathE_iff_sep.mpr this), mul_zero]

/-! ### Quartets -/

-- The edges inducing the quartet split `{a, b} | {c, d}`, as an indicator.
noncomputable def qsplit (a b c d e : List Bool) : ℝ :=
  open scoped Classical in
  if (e ∈ ancE a ↔ e ∈ ancE b) ∧ (e ∈ ancE c ↔ e ∈ ancE d) ∧ ¬(e ∈ ancE a ↔ e ∈ ancE c) then 1
  else 0

/- **The quartet identity, edge by edge.** -/
theorem sep_quartet (a b c d e : List Bool) :
    sep a b e + sep c d e = sep a c e + sep b d e + 2 * qsplit a c b d e -
      2 * qsplit a b c d e := by
  classical
  unfold sep qsplit
  by_cases ha : e ∈ ancE a <;> by_cases hb : e ∈ ancE b <;> by_cases hc : e ∈ ancE c <;>
    by_cases hd : e ∈ ancE d <;> simp [ha, hb, hc, hd] <;> norm_num

/- **Compatibility**: no two edges induce the quartet splits `{a, b} | {c, d}` and
`{a, c} | {b, d}`. -/
theorem qsplit_compat {a b c d e e' : List Bool} (h : qsplit a b c d e = 1)
    (h' : qsplit a c b d e' = 1) : False := by
  classical
  unfold qsplit at h h'
  have h1 : (e ∈ ancE a ↔ e ∈ ancE b) ∧ (e ∈ ancE c ↔ e ∈ ancE d) ∧ ¬(e ∈ ancE a ↔ e ∈ ancE c) := by
    by_contra hn; simp [hn] at h
  have h2 : (e' ∈ ancE a ↔ e' ∈ ancE c) ∧ (e' ∈ ancE b ↔ e' ∈ ancE d) ∧
      ¬(e' ∈ ancE a ↔ e' ∈ ancE b) := by
    by_contra hn; simp [hn] at h'
  · obtain ⟨hab, hcd, hac⟩ := h1
    obtain ⟨hac', hbd', hab'⟩ := h2
    -- the edge `e` lies in two of the chains, as does `e'`; a shared chain makes them comparable
    have key : ∀ x y : List Bool, e ∈ ancE x → e' ∈ ancE x →
        (e <+: e' → e' ∈ ancE y → e ∈ ancE y) ∧ (e' <+: e → e ∈ ancE y → e' ∈ ancE y) := by
      intro x y hx hx'
      exact ⟨fun hp hy => ancE_down hy hp (ancE_ne hx).1 (ancE_ne hx).2,
        fun hp hy => ancE_down hy hp (ancE_ne hx').1 (ancE_ne hx').2⟩
    by_cases hea : e ∈ ancE a <;> by_cases hea' : e' ∈ ancE a
    · -- `e ∈ a, b` and `e' ∈ a, c`
      have heb := hab.mp hea
      have hec : e ∉ ancE c := fun h => hac ⟨fun _ => h, fun _ => hea⟩
      have hec' := hac'.mp hea'
      have heb' : e' ∉ ancE b := fun h => hab' ⟨fun _ => h, fun _ => hea'⟩
      rcases ancE_chain hea hea' with hp | hp
      · exact hec ((key a c hea hea').1 hp hec')
      · exact heb' ((key a b hea hea').2 hp heb)
    · -- `e ∈ a, b` and `e' ∈ b, d`
      have heb := hab.mp hea
      have hed : e ∉ ancE d := fun h => hac ⟨fun _ => hcd.mpr h, fun _ => hea⟩
      have heb' : e' ∈ ancE b := by
        by_contra hn; exact hab' ⟨fun h => absurd h hea', fun h => absurd h hn⟩
      have hed' := hbd'.mp heb'
      rcases ancE_chain heb heb' with hp | hp
      · exact hed ((key b d heb heb').1 hp hed')
      · exact hea' ((key b a heb heb').2 hp hea)
    · -- `e ∈ c, d` and `e' ∈ a, c`
      have hec : e ∈ ancE c := by
        by_contra hn; exact hac ⟨fun h => absurd h hea, fun h => absurd h hn⟩
      have hed := hcd.mp hec
      have hec' := hac'.mp hea'
      have hed' : e' ∉ ancE d := fun h => hab' ⟨fun _ => hbd'.mpr h, fun _ => hea'⟩
      rcases ancE_chain hec hec' with hp | hp
      · exact hea ((key c a hec hec').1 hp hea')
      · exact hed' ((key c d hec hec').2 hp hed)
    · -- `e ∈ c, d` and `e' ∈ b, d`
      have hec : e ∈ ancE c := by
        by_contra hn; exact hac ⟨fun h => absurd h hea, fun h => absurd h hn⟩
      have hed := hcd.mp hec
      have heb : e ∉ ancE b := fun h => hea (hab.mpr h)
      have heb' : e' ∈ ancE b := by
        by_contra hn; exact hab' ⟨fun h => absurd h hea', fun h => absurd h hn⟩
      have hed' := hbd'.mp heb'
      have hec' : e' ∉ ancE c := fun h => hea' (hac'.mpr h)
      rcases ancE_chain hed hed' with hp | hp
      · exact heb ((key d b hed hed').1 hp heb')
      · exact hec' ((key d c hed hed').2 hp hec)

-- The weight of the edges inducing the quartet split `{a, b} | {c, d}`.
noncomputable def qW (T : UTree X) (a b c d : List Bool) : ℝ :=
  ∑ e ∈ edgesT T, uw T e * qsplit a b c d e

theorem qsplit_nonneg (a b c d e : List Bool) : 0 ≤ qsplit a b c d e := by
  unfold qsplit; split_ifs <;> norm_num

theorem qW_nonneg {T : UTree X} (hT : ∀ w ∈ utreeEdgeLengths T, 0 ≤ w) (a b c d : List Bool) :
    0 ≤ qW T a b c d :=
  Finset.sum_nonneg fun _ he =>
    mul_nonneg (hT _ (uw_mem (List.mem_toFinset.mp he))) (qsplit_nonneg _ _ _ _ _)

/- **The quartet identity** for the distances among four vertices. -/
theorem edist_quartet {T : UTree X} {a b c d : List Bool} {ta tb tc td : RTree X}
    (ha : usub T a = some ta) (hb : usub T b = some tb) (hc : usub T c = some tc)
    (hd : usub T d = some td) :
    edist T a b + edist T c d = edist T a c + edist T b d + 2 * qW T a c b d -
      2 * qW T a b c d := by
  rw [edist_eq_sum_sep ha hb, edist_eq_sum_sep hc hd, edist_eq_sum_sep ha hc,
    edist_eq_sum_sep hb hd]
  unfold qW
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  have := sep_quartet a b c d e
  linear_combination uw T e * this

theorem qW_eq_zero_of_pos {T : UTree X} {a b c d : List Bool} (h : 0 < qW T a b c d) :
    qW T a c b d = 0 := by
  obtain ⟨e, he, hpos⟩ : ∃ e ∈ edgesT T, 0 < uw T e * qsplit a b c d e := by
    by_contra hall; push Not at hall
    have := Finset.sum_nonpos hall; unfold qW at h; linarith
  have h1 : qsplit a b c d e = 1 := by
    unfold qsplit at hpos ⊢; split_ifs at hpos ⊢ <;> simp_all
  refine Finset.sum_eq_zero fun e' _ => ?_
  have : qsplit a c b d e' = 0 := by
    by_contra hn
    have h' : qsplit a c b d e' = 1 := by unfold qsplit at hn ⊢; split_ifs at hn ⊢ <;> simp_all
    exact qsplit_compat h1 h'
  rw [this, mul_zero]

/- **Different quartet topologies force a longer cross pair.** If no edge of `T` separates
`{a, b}` from `{c, d}` while some edge of `T'` separates `{a', b'}` from `{c', d'}`, and the
distances `a, c` and `b, d` agree, then `d(a, b) + d(c, d) > d'(a', b') + d'(c', d')`. -/
theorem quartet_gap {T T' : UTree X} (hT : ∀ w ∈ utreeEdgeLengths T, 0 ≤ w)
    {a b c d a' b' c' d' : List Bool}
    {ta tb tc td ta' tb' tc' td' : RTree X}
    (ha : usub T a = some ta) (hb : usub T b = some tb) (hc : usub T c = some tc)
    (hd : usub T d = some td) (ha' : usub T' a' = some ta') (hb' : usub T' b' = some tb')
    (hc' : usub T' c' = some tc') (hd' : usub T' d' = some td')
    (h0 : qW T a b c d = 0) (h1 : 0 < qW T' a' b' c' d')
    (hac : edist T a c = edist T' a' c') (hbd : edist T b d = edist T' b' d') :
    edist T' a' b' + edist T' c' d' < edist T a b + edist T c d := by
  have e0 := edist_quartet ha hb hc hd
  have e1 := edist_quartet ha' hb' hc' hd'
  have z1 := qW_eq_zero_of_pos h1
  have p0 := qW_nonneg hT a c b d
  rw [h0] at e0
  rw [z1] at e1
  linarith

/-! ### Medians -/

theorem inter_nested {a b c : List Bool} :
    ancE a ∩ ancE b ⊆ ancE a ∩ ancE c ∨ ancE a ∩ ancE c ⊆ ancE a ∩ ancE b := by
  by_contra h
  push Not at h
  obtain ⟨h1, h2⟩ := h
  obtain ⟨i, hi, hni⟩ := Finset.not_subset.mp h1
  obtain ⟨j, hj, hnj⟩ := Finset.not_subset.mp h2
  rw [Finset.mem_inter] at hi hj hni hnj
  rcases ancE_chain hi.1 hj.1 with hp | hp
  · exact hni ⟨hi.1, ancE_down hj.2 hp (ancE_ne hi.1).1 (ancE_ne hi.1).2⟩
  · exact hnj ⟨hj.1, ancE_down hi.2 hp (ancE_ne hj.1).1 (ancE_ne hj.1).2⟩

theorem nested_of_card {s t : Finset (List Bool)} (h : s ⊆ t ∨ t ⊆ s) (hc : s.card ≤ t.card) :
    s ⊆ t := by
  rcases h with h | h
  · exact h
  · have := Finset.eq_of_subset_of_card_le h hc; rw [this]

/- The median of three vertices: the deepest of their pairwise meets. -/
def med (a b c : List Bool) : List Bool :=
  if (ancE (meet a c)).card ≤ (ancE (meet a b)).card ∧
      (ancE (meet b c)).card ≤ (ancE (meet a b)).card then meet a b
  else if (ancE (meet a c)).card ≤ (ancE (meet b c)).card then meet b c
  else meet a c

/- **The median's ancestral edges are those ancestral to at least two of the three.** -/
theorem mem_ancE_med {a b c : List Bool} (ha : a ≠ []) (hb : b ≠ []) (hc : c ≠ []) (e : List Bool) :
    e ∈ ancE (med a b c) ↔
      (e ∈ ancE a ∧ e ∈ ancE b) ∨ (e ∈ ancE b ∧ e ∈ ancE c) ∨ (e ∈ ancE a ∧ e ∈ ancE c) := by
  have mab := ancE_meet ha hb
  have mbc := ancE_meet hb hc
  have mac := ancE_meet ha hc
  -- the three pairwise intersections are nested
  have n1 : ancE a ∩ ancE b ⊆ ancE a ∩ ancE c ∨ ancE a ∩ ancE c ⊆ ancE a ∩ ancE b := inter_nested
  have n2 : ancE b ∩ ancE a ⊆ ancE b ∩ ancE c ∨ ancE b ∩ ancE c ⊆ ancE b ∩ ancE a := inter_nested
  have n3 : ancE c ∩ ancE a ⊆ ancE c ∩ ancE b ∨ ancE c ∩ ancE b ⊆ ancE c ∩ ancE a := inter_nested
  rw [Finset.inter_comm (ancE b) (ancE a)] at n2
  rw [Finset.inter_comm (ancE c) (ancE a), Finset.inter_comm (ancE c) (ancE b)] at n3
  have key : ∀ M : Finset (List Bool), ancE a ∩ ancE b ⊆ M → ancE b ∩ ancE c ⊆ M →
      ancE a ∩ ancE c ⊆ M → M ⊆ ancE a ∩ ancE b ∨ M ⊆ ancE b ∩ ancE c ∨ M ⊆ ancE a ∩ ancE c →
      (e ∈ M ↔ (e ∈ ancE a ∧ e ∈ ancE b) ∨ (e ∈ ancE b ∧ e ∈ ancE c) ∨
        (e ∈ ancE a ∧ e ∈ ancE c)) := by
    intro M h1 h2 h3 h4
    constructor
    · intro he
      rcases h4 with h | h | h
      · exact Or.inl (Finset.mem_inter.mp (h he))
      · exact Or.inr (Or.inl (Finset.mem_inter.mp (h he)))
      · exact Or.inr (Or.inr (Finset.mem_inter.mp (h he)))
    · rintro (h | h | h)
      · exact h1 (Finset.mem_inter.mpr h)
      · exact h2 (Finset.mem_inter.mpr h)
      · exact h3 (Finset.mem_inter.mpr h)
  have big : ∀ M : Finset (List Bool), (M = ancE a ∩ ancE b ∨ M = ancE b ∩ ancE c ∨
      M = ancE a ∩ ancE c) → (ancE a ∩ ancE b).card ≤ M.card → (ancE b ∩ ancE c).card ≤ M.card →
      (ancE a ∩ ancE c).card ≤ M.card →
      (e ∈ M ↔ (e ∈ ancE a ∧ e ∈ ancE b) ∨ (e ∈ ancE b ∧ e ∈ ancE c) ∨
        (e ∈ ancE a ∧ e ∈ ancE c)) := by
    intro M hM c1 c2 c3
    rcases hM with rfl | rfl | rfl
    · exact key _ le_rfl (nested_of_card n2.symm c2) (nested_of_card n1.symm c3) (Or.inl le_rfl)
    · exact key _ (nested_of_card n2 c1) le_rfl (nested_of_card n3 c3) (Or.inr (Or.inl le_rfl))
    · exact key _ (nested_of_card n1 c1) (nested_of_card n3.symm c2) le_rfl
        (Or.inr (Or.inr le_rfl))
  unfold med
  rw [mab, mbc, mac]
  split_ifs with hc1 hc2
  · rw [mab]; exact big _ (Or.inl rfl) le_rfl hc1.2 hc1.1
  · rw [mbc]
    refine big _ (Or.inr (Or.inl rfl)) ?_ le_rfl hc2
    by_contra hlt; push Not at hlt
    exact hc1 ⟨hc2.trans hlt.le, hlt.le⟩
  · rw [mac]
    push Not at hc2
    refine big _ (Or.inr (Or.inr rfl)) ?_ hc2.le le_rfl
    by_contra hlt; push Not at hlt
    exact hc1 ⟨hlt.le, (hc2.trans hlt).le⟩

theorem med_ne_nil (a b c : List Bool) : med a b c ≠ [] := by
  unfold med; split_ifs <;> exact meet_ne_nil _ _

theorem usub_med_isSome {T : UTree X} {a b c : List Bool} (ha : (usub T a).isSome)
    (hb : (usub T b).isSome) : (usub T (med a b c)).isSome := by
  unfold med; split_ifs
  · exact usub_meet_isSome ha
  · exact usub_meet_isSome hb
  · exact usub_meet_isSome ha

theorem eq_of_ancE_eq {a b : List Bool} (ha : a ≠ []) (hb : b ≠ []) (h : ancE a = ancE b) :
    a = b := by
  by_cases ha1 : a = [false]
  · subst ha1
    by_contra hne
    have hb1 : b ≠ [false] := fun h' => hne h'.symm
    have : b ∈ ancE b := (mem_ancE_iff hb).mpr ⟨List.prefix_refl _, hb, hb1⟩
    rw [← h] at this; simp [ancE] at this
  · by_cases hb1 : b = [false]
    · subst hb1
      have : a ∈ ancE a := (mem_ancE_iff ha).mpr ⟨List.prefix_refl _, ha, ha1⟩
      rw [h] at this; simp [ancE] at this
    · have h1 : a ∈ ancE b := h ▸ (mem_ancE_iff ha).mpr ⟨List.prefix_refl _, ha, ha1⟩
      have h2 : b ∈ ancE a := h.symm ▸ (mem_ancE_iff hb).mpr ⟨List.prefix_refl _, hb, hb1⟩
      have p1 := ((mem_ancE_iff hb).mp h1).1
      have p2 := ((mem_ancE_iff ha).mp h2).1
      exact p1.eq_of_length (le_antisymm p1.length_le p2.length_le)

/- **The distance from the median to one of the three vertices.** -/
theorem sep_med (a b c e : List Bool) (ha : a ≠ []) (hb : b ≠ []) (hc : c ≠ []) :
    2 * sep (med a b c) a e = sep a b e + sep a c e - sep b c e := by
  classical
  have hm := mem_ancE_med ha hb hc e
  unfold sep
  by_cases h1 : e ∈ ancE a <;> by_cases h2 : e ∈ ancE b <;> by_cases h3 : e ∈ ancE c <;>
    simp_all <;> norm_num

theorem edist_med {T : UTree X} {a b c : List Bool} {ta tb tc tm : RTree X}
    (ha : usub T a = some ta) (hb : usub T b = some tb) (hc : usub T c = some tc)
    (hm : usub T (med a b c) = some tm) :
    2 * edist T (med a b c) a = edist T a b + edist T a c - edist T b c := by
  rw [edist_eq_sum_sep hm ha, edist_eq_sum_sep ha hb, edist_eq_sum_sep ha hc,
    edist_eq_sum_sep hb hc, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  have := sep_med a b c e (ne_nil_of_usub ha) (ne_nil_of_usub hb) (ne_nil_of_usub hc)
  linear_combination uw T e * this

/- **Two medians agree** when no edge induces either of the splits `{a, b} | {d, c}` and
`{a, c} | {d, b}`. -/
theorem med_eq_med {a b c d : List Bool} (ha : a ≠ []) (hb : b ≠ []) (hc : c ≠ []) (hd : d ≠ [])
    (h1 : ∀ e, qsplit a b d c e = 0) (h2 : ∀ e, qsplit a c d b e = 0) :
    med a b c = med d b c := by
  classical
  refine eq_of_ancE_eq (med_ne_nil _ _ _) (med_ne_nil _ _ _) (Finset.ext fun e => ?_)
  rw [mem_ancE_med ha hb hc, mem_ancE_med hd hb hc]
  have k1 := h1 e
  have k2 := h2 e
  unfold qsplit at k1 k2
  by_cases xa : e ∈ ancE a <;> by_cases xb : e ∈ ancE b <;> by_cases xc : e ∈ ancE c <;>
    by_cases xd : e ∈ ancE d <;> simp_all

theorem qsplit_eq_zero_of_qW {T : UTree X} (hpos : ∀ w ∈ utreeEdgeLengths T, 0 < w)
    {a b c d : List Bool} {ta tc : RTree X} (ha : usub T a = some ta) (hc : usub T c = some tc)
    (h : qW T a b c d = 0) (e : List Bool) : qsplit a b c d e = 0 := by
  classical
  by_cases he : e ∈ edgesT T
  · have hnn : ∀ e' ∈ edgesT T, 0 ≤ uw T e' * qsplit a b c d e' := fun e' he' =>
      mul_nonneg (hpos _ (uw_mem (List.mem_toFinset.mp he'))).le (qsplit_nonneg _ _ _ _ _)
    have := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp h e he
    rcases mul_eq_zero.mp this with h0 | h0
    · exact absurd h0 (hpos _ (uw_mem (List.mem_toFinset.mp he))).ne'
    · exact h0
  · -- `e` is not an edge, so it is ancestral to no vertex
    unfold qsplit
    have hna : e ∉ ancE a := fun h' => he (List.mem_toFinset.mpr (by
        have := (mem_ancE_iff (ne_nil_of_usub ha)).mp h'
        exact (mem_uaddrs_iff T e).mpr ⟨this.2.1, this.2.2,
          usub_isSome_of_prefix this.1 this.2.1 (by rw [ha]; rfl)⟩))
    have hnc : e ∉ ancE c := fun h' => he (List.mem_toFinset.mpr (by
        have := (mem_ancE_iff (ne_nil_of_usub hc)).mp h'
        exact (mem_uaddrs_iff T e).mpr ⟨this.2.1, this.2.2,
          usub_isSome_of_prefix this.1 this.2.1 (by rw [hc]; rfl)⟩))
    simp [hna, hnc]

/-! ### Betweenness -/

-- A vertex `m` lies between `a` and `b` (on the path joining them).
def btw (a m b : List Bool) : Prop := ∀ e, ¬((e ∈ ancE a ↔ e ∈ ancE b) ∧ ¬(e ∈ ancE m ↔ e ∈ ancE a))

theorem btw_symm {a m b : List Bool} (h : btw a m b) : btw b m a := by
  intro e ⟨h1, h2⟩; exact h e ⟨h1.symm, fun h3 => h2 (h3.trans h1.symm)⟩

theorem btw_left (a b : List Bool) : btw a a b := fun _ ⟨_, h⟩ => h Iff.rfl

theorem btw_right (a b : List Bool) : btw a b b := fun _ ⟨h1, h2⟩ => h2 h1.symm

theorem sep_btw {a m b : List Bool} (h : btw a m b) (e : List Bool) :
    sep a b e = sep a m e + sep m b e := by
  classical
  have := h e
  unfold sep
  by_cases ha : e ∈ ancE a <;> by_cases hb : e ∈ ancE b <;> by_cases hm : e ∈ ancE m <;>
    simp_all

theorem edist_btw {T : UTree X} {a m b : List Bool} {ta tm tb : RTree X}
    (ha : usub T a = some ta) (hm : usub T m = some tm) (hb : usub T b = some tb)
    (h : btw a m b) : edist T a b = edist T a m + edist T m b := by
  rw [edist_eq_sum_sep ha hb, edist_eq_sum_sep ha hm, edist_eq_sum_sep hm hb,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [sep_btw h e]; ring

theorem sep_le (a m b e : List Bool) : sep a b e ≤ sep a m e + sep m b e := by
  classical
  unfold sep
  by_cases ha : e ∈ ancE a <;> by_cases hb : e ∈ ancE b <;> by_cases hm : e ∈ ancE m <;>
    simp_all

/- **Betweenness from distances**, with positive edge weights. -/
theorem btw_of_edist {T : UTree X} (hpos : ∀ w ∈ utreeEdgeLengths T, 0 < w) {a m b : List Bool}
    {ta tm tb : RTree X} (ha : usub T a = some ta) (hm : usub T m = some tm)
    (hb : usub T b = some tb) (h : edist T a m + edist T m b = edist T a b) : btw a m b := by
  classical
  intro e ⟨h1, h2⟩
  -- `e` is an edge of `T` (it separates `m` from `a`)
  have hsep : sep a m e = 1 := by unfold sep; simp only [show ¬(e ∈ ancE a ↔ e ∈ ancE m) from
    fun h' => h2 h'.symm, ite_false]
  have he : e ∈ edgesT T := pathE_subset_uaddrs ha hm (mem_pathE_iff_sep.mpr hsep)
  rw [edist_eq_sum_sep ha hm, edist_eq_sum_sep hm hb, edist_eq_sum_sep ha hb,
    ← Finset.sum_add_distrib] at h
  have hle : ∀ e' ∈ edgesT T, uw T e' * sep a b e' ≤ uw T e' * sep a m e' + uw T e' * sep m b e' :=
    fun e' he' => by
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (sep_le _ _ _ _)
        (hpos _ (uw_mem (List.mem_toFinset.mp he'))).le
  have hlt : uw T e * sep a b e < uw T e * sep a m e + uw T e * sep m b e := by
    have hab : sep a b e = 0 := by unfold sep; simp [h1]
    have hmb : sep m b e = 1 := by
      unfold sep; split_ifs with h' <;> [exact absurd (h'.trans h1.symm) (fun h'' => h2 h''); rfl]
    rw [hab, hsep, hmb]
    have := hpos _ (uw_mem (List.mem_toFinset.mp he)); linarith
  have := Finset.sum_lt_sum hle ⟨e, he, hlt⟩
  linarith

/- If `y` lies between `a` and `c`, and `c` between `a` and `x`, then `c` lies between `y`
and `x`. -/
theorem btw_trans_left {a y c x : List Bool} (h1 : btw a y c) (h2 : btw a c x) : btw y c x := by
  intro e ⟨hyx, hcy⟩
  have k1 := h1 e
  have k2 := h2 e
  by_cases ha : e ∈ ancE a <;> by_cases hy : e ∈ ancE y <;> by_cases hc : e ∈ ancE c <;>
    by_cases hx : e ∈ ancE x <;> simp_all

/- If `m` lies between `a` and `b` but not between `a` and `x`, then it lies between `x` and
`b`. -/
theorem btw_of_not_btw {a m b x : List Bool} (h : btw a m b) (hn : ¬btw a m x) : btw x m b := by
  intro e ⟨hxb, hmx⟩
  obtain ⟨e', he'⟩ : ∃ e', (e' ∈ ancE a ↔ e' ∈ ancE x) ∧ ¬(e' ∈ ancE m ↔ e' ∈ ancE a) := by
    by_contra hall; push Not at hall; exact hn fun e'' h'' => by
      obtain ⟨h1, h2⟩ := h''; exact h2 (hall e'' h1)
  have k := h e
  have k' := h e'
  -- `e` induces `{a, m} | {x, b}` and `e'` induces `{a, x} | {m, b}`: incompatible
  have q1 : qsplit a m x b e = 1 := by
    unfold qsplit; rw [ite_eq_left_iff.mpr (fun hn => absurd ?_ hn)]
    by_cases ha : e ∈ ancE a <;> by_cases hm : e ∈ ancE m <;> by_cases hx : e ∈ ancE x <;>
      by_cases hb : e ∈ ancE b <;> simp_all
  have q2 : qsplit a x m b e' = 1 := by
    unfold qsplit; rw [ite_eq_left_iff.mpr (fun hn => absurd ?_ hn)]
    by_cases ha : e' ∈ ancE a <;> by_cases hm : e' ∈ ancE m <;> by_cases hx : e' ∈ ancE x <;>
      by_cases hb : e' ∈ ancE b <;> simp_all
  exact qsplit_compat q1 q2

/-! ### Quartet weights from distances -/

theorem qsplit_swap12 (a b c d e : List Bool) : qsplit a b c d e = qsplit b a c d e := by
  classical
  unfold qsplit
  by_cases ha : e ∈ ancE a <;> by_cases hb : e ∈ ancE b <;> by_cases hc : e ∈ ancE c <;>
    by_cases hd : e ∈ ancE d <;> simp [ha, hb, hc, hd]

theorem qsplit_swap34 (a b c d e : List Bool) : qsplit a b c d e = qsplit a b d c e := by
  classical
  unfold qsplit
  by_cases ha : e ∈ ancE a <;> by_cases hb : e ∈ ancE b <;> by_cases hc : e ∈ ancE c <;>
    by_cases hd : e ∈ ancE d <;> simp [ha, hb, hc, hd]

theorem qsplit_swap (a b c d e : List Bool) : qsplit a b c d e = qsplit c d a b e := by
  classical
  unfold qsplit
  by_cases ha : e ∈ ancE a <;> by_cases hb : e ∈ ancE b <;> by_cases hc : e ∈ ancE c <;>
    by_cases hd : e ∈ ancE d <;> simp [ha, hb, hc, hd]

theorem qW_swap34 (T : UTree X) (a b c d : List Bool) : qW T a b c d = qW T a b d c := by
  unfold qW; simp only [qsplit_swap34 a b c d]

/- **Quartet topologies transfer** between two trees with the same distances among four
vertices: if neither `{x, u} | {y, v}` nor `{x, v} | {y, u}` has weight in `T`, the same holds in
`T'`. -/
theorem qW_transfer {T T' : UTree X} (hT : ∀ w ∈ utreeEdgeLengths T, 0 ≤ w)
    (hT' : ∀ w ∈ utreeEdgeLengths T', 0 ≤ w) {x y u v x' y' u' v' : List Bool}
    {tx ty tu tv tx' ty' tu' tv' : RTree X}
    (hx : usub T x = some tx) (hy : usub T y = some ty) (hu : usub T u = some tu)
    (hv : usub T v = some tv) (hx' : usub T' x' = some tx') (hy' : usub T' y' = some ty')
    (hu' : usub T' u' = some tu') (hv' : usub T' v' = some tv')
    (d1 : edist T x y = edist T' x' y') (d2 : edist T x u = edist T' x' u')
    (d3 : edist T x v = edist T' x' v') (d4 : edist T y u = edist T' y' u')
    (d5 : edist T y v = edist T' y' v') (d6 : edist T u v = edist T' u' v')
    (h1 : qW T x u y v = 0) (h2 : qW T x v y u = 0) :
    qW T' x' u' y' v' = 0 ∧ qW T' x' v' y' u' = 0 := by
  have e1 := edist_quartet hx hu hy hv
  have e2 := edist_quartet hx hv hy hu
  have e1' := edist_quartet hx' hu' hy' hv'
  have e2' := edist_quartet hx' hv' hy' hu'
  have s0 := qW_swap34 T x y u v
  have s1 := qW_swap34 T' x' y' u' v'
  have edu : edist T v u = edist T u v := by unfold edist pathE; rw [symmDiff_comm]
  have edu' : edist T' v' u' = edist T' u' v' := by unfold edist pathE; rw [symmDiff_comm]
  have edy : edist T u y = edist T y u := by unfold edist pathE; rw [symmDiff_comm]
  have edy' : edist T' u' y' = edist T' y' u' := by unfold edist pathE; rw [symmDiff_comm]
  have edv : edist T v y = edist T y v := by unfold edist pathE; rw [symmDiff_comm]
  have edv' : edist T' v' y' = edist T' y' v' := by unfold edist pathE; rw [symmDiff_comm]
  have p0 := qW_nonneg hT x y u v
  have pa := qW_nonneg hT' x' u' y' v'
  have pb := qW_nonneg hT' x' v' y' u'
  have pc := qW_nonneg hT' x' y' u' v'
  constructor
  · by_contra hne
    have hpos : 0 < qW T' x' u' y' v' := lt_of_le_of_ne pa (Ne.symm hne)
    have z := qW_eq_zero_of_pos hpos
    rw [h1] at e1
    linarith
  · by_contra hne
    have hpos : 0 < qW T' x' v' y' u' := lt_of_le_of_ne pb (Ne.symm hne)
    have z := qW_eq_zero_of_pos hpos
    rw [h2] at e2
    linarith

/-! ### Splits by a subtree -/

/- Four vertices split by the subtree below `c` (`a, x` below it, `b, w` not) have quartet
topology `{a, x} | {b, w}`. -/
theorem qsplit_eq_zero_of_below {c a x b w : List Bool} (ha : c <+: a) (hx : c <+: x)
    (hb : ¬c <+: b) (hw : ¬c <+: w) (e : List Bool) :
    qsplit a b x w e = 0 ∧ qsplit a w x b e = 0 := by
  classical
  have ha0 : a ≠ [] ∨ c = [] := by
    by_cases h : c = []
    · exact Or.inr h
    · left; rintro rfl; exact h (List.prefix_nil.mp ha)
  have mem : ∀ y : List Bool, e ∈ ancE y → e <+: y := fun y hy => by
    have hy0 : y ≠ [] := by rintro rfl; simp [ancE] at hy
    exact ((mem_ancE_iff hy0).mp hy).1
  -- the indicators at `e` of `a` and `x` agree, or those of `b` and `w` are both false
  have key : (e ∈ ancE a ↔ e ∈ ancE x) ∨ (e ∉ ancE b ∧ e ∉ ancE w) := by
    by_cases hec : e <+: c
    · left
      by_cases he : e ≠ [] ∧ e ≠ [false]
      · have h1 : e ∈ ancE a := ancE_down' he hec ha
        have h2 : e ∈ ancE x := ancE_down' he hec hx
        exact ⟨fun _ => h2, fun _ => h1⟩
      · constructor <;> intro h <;> exact absurd (ancE_ne h) (by tauto)
    · by_cases hce : c <+: e
      · right
        exact ⟨fun h => hb (hce.trans (mem b h)), fun h => hw (hce.trans (mem w h))⟩
      · left
        have na : e ∉ ancE a := fun h => by
          rcases prefix_or_prefix (mem a h) ha with h' | h'
          · exact hec h'
          · exact hce h'
        have nx : e ∉ ancE x := fun h => by
          rcases prefix_or_prefix (mem x h) hx with h' | h'
          · exact hec h'
          · exact hce h'
        exact ⟨fun h => absurd h na, fun h => absurd h nx⟩
  unfold qsplit
  rcases key with h | ⟨h1, h2⟩
  · constructor <;> simp only [ite_eq_right_iff, one_ne_zero, imp_false] <;> tauto
  · constructor <;> simp only [ite_eq_right_iff, one_ne_zero, imp_false] <;> tauto

theorem prefix_singleton_eq {v x : List Bool} {b b' : Bool} (h : v ++ [b] <+: x)
    (h' : v ++ [b'] <+: x) : b = b' := by
  have hl : (v ++ [b]).length = (v ++ [b']).length := by simp
  have := List.prefix_of_prefix_length_le h h' hl.le
  have e := this.eq_of_length hl
  simpa using e

theorem med_comm12 {a b c : List Bool} (ha : a ≠ []) (hb : b ≠ []) (hc : c ≠ []) :
    med a b c = med b a c := by
  refine eq_of_ancE_eq (med_ne_nil _ _ _) (med_ne_nil _ _ _) (Finset.ext fun e => ?_)
  rw [mem_ancE_med ha hb hc, mem_ancE_med hb ha hc]; tauto

theorem med_comm23 {a b c : List Bool} (ha : a ≠ []) (hb : b ≠ []) (hc : c ≠ []) :
    med a b c = med a c b := by
  refine eq_of_ancE_eq (med_ne_nil _ _ _) (med_ne_nil _ _ _) (Finset.ext fun e => ?_)
  rw [mem_ancE_med ha hb hc, mem_ancE_med ha hc hb]; tauto

/- **The median of three vertices in the three branches at `v` is `v`.** -/
theorem med_of_branches {v a1 a2 w : List Bool} (hv : v ≠ []) (h1 : v ++ [false] <+: a1)
    (h2 : v ++ [true] <+: a2) (hw : ¬v <+: w) (hw0 : w ≠ []) : med a1 a2 w = v := by
  have ha1 : a1 ≠ [] := by rintro rfl; simp at h1
  have ha2 : a2 ≠ [] := by rintro rfl; simp at h2
  have hv1 : v <+: a1 := (List.prefix_append v [false]).trans h1
  have hv2 : v <+: a2 := (List.prefix_append v [true]).trans h2
  refine eq_of_ancE_eq (med_ne_nil _ _ _) hv (Finset.ext fun e => ?_)
  rw [mem_ancE_med ha1 ha2 hw0]
  constructor
  · rintro (⟨e1, e2⟩ | ⟨e2, e3⟩ | ⟨e1, e3⟩)
    · -- a common ancestor of `a1` and `a2` is an ancestor of `v`
      obtain ⟨p1, n0, n1⟩ := (mem_ancE_iff ha1).mp e1
      obtain ⟨p2, -, -⟩ := (mem_ancE_iff ha2).mp e2
      refine (mem_ancE_iff hv).mpr ⟨?_, n0, n1⟩
      rcases prefix_or_prefix p1 hv1 with h | h
      · exact h
      · by_cases hev : e = v
        · rw [hev]
        · exfalso
          obtain ⟨s, rfl⟩ := h
          rcases s with _ | ⟨b, s⟩
          · simp at hev
          · have k0 : v ++ [b] <+: v ++ b :: s := by
              simp
            have k1 : v ++ [b] <+: a1 := k0.trans p1
            have k2 : v ++ [b] <+: a2 := k0.trans p2
            have q1 := prefix_singleton_eq k1 h1
            have q2 := prefix_singleton_eq k2 h2
            rw [q1] at q2; exact absurd q2 (by decide)
    · obtain ⟨p2, n0, n1⟩ := (mem_ancE_iff ha2).mp e2
      obtain ⟨p3, -, -⟩ := (mem_ancE_iff hw0).mp e3
      refine (mem_ancE_iff hv).mpr ⟨?_, n0, n1⟩
      rcases prefix_or_prefix p2 hv2 with h | h
      · exact h
      · exact absurd (h.trans p3) hw
    · obtain ⟨p1, n0, n1⟩ := (mem_ancE_iff ha1).mp e1
      obtain ⟨p3, -, -⟩ := (mem_ancE_iff hw0).mp e3
      refine (mem_ancE_iff hv).mpr ⟨?_, n0, n1⟩
      rcases prefix_or_prefix p1 hv1 with h | h
      · exact h
      · exact absurd (h.trans p3) hw
  · intro he
    obtain ⟨p, n0, n1⟩ := (mem_ancE_iff hv).mp he
    exact Or.inl ⟨(mem_ancE_iff ha1).mpr ⟨p.trans hv1, n0, n1⟩,
      (mem_ancE_iff ha2).mpr ⟨p.trans hv2, n0, n1⟩⟩

theorem btw_trans {a m c x : List Bool} (h1 : btw a m c) (h2 : btw a c x) : btw a m x := by
  intro e ⟨hax, hma⟩
  have k1 := h1 e
  have k2 := h2 e
  by_cases ha : e ∈ ancE a <;> by_cases hm : e ∈ ancE m <;> by_cases hc : e ∈ ancE c <;>
    by_cases hx : e ∈ ancE x <;> simp_all

/- **Two points on a path are nested** as seen from one end. -/
theorem btw_nested {a b m m' : List Bool} (h : btw a m b) (h' : btw a m' b) :
    btw a m m' ∨ btw a m' m := by
  by_contra hn
  push Not at hn
  obtain ⟨n1, n2⟩ := hn
  obtain ⟨e, he⟩ : ∃ e, (e ∈ ancE a ↔ e ∈ ancE m') ∧ ¬(e ∈ ancE m ↔ e ∈ ancE a) := by
    by_contra hall; push Not at hall; exact n1 fun e'' h'' => h'' |>.2 (hall e'' h''.1)
  obtain ⟨e', he'⟩ : ∃ e, (e ∈ ancE a ↔ e ∈ ancE m) ∧ ¬(e ∈ ancE m' ↔ e ∈ ancE a) := by
    by_contra hall; push Not at hall; exact n2 fun e'' h'' => h'' |>.2 (hall e'' h''.1)
  have k := h e
  have k' := h' e
  have l := h e'
  have l' := h' e'
  have q1 : qsplit a m' m b e = 1 := by
    unfold qsplit; rw [ite_eq_left_iff.mpr (fun hn => absurd ?_ hn)]
    by_cases ha : e ∈ ancE a <;> by_cases hm : e ∈ ancE m <;> by_cases hx : e ∈ ancE m' <;>
      by_cases hb : e ∈ ancE b <;> simp_all
  have q2 : qsplit a m m' b e' = 1 := by
    unfold qsplit; rw [ite_eq_left_iff.mpr (fun hn => absurd ?_ hn)]
    by_cases ha : e' ∈ ancE a <;> by_cases hm : e' ∈ ancE m <;> by_cases hx : e' ∈ ancE m' <;>
      by_cases hb : e' ∈ ancE b <;> simp_all
  exact qsplit_compat q1 q2

/- A vertex between `x` and each of three vertices lies between `x` and their median. -/
theorem btw_med {x m y1 y2 y3 : List Bool} (h1 : y1 ≠ []) (h2 : y2 ≠ []) (h3 : y3 ≠ [])
    (b1 : btw x m y1) (b2 : btw x m y2) (b3 : btw x m y3) : btw x m (med y1 y2 y3) := by
  intro e ⟨hxm, hmx⟩
  rw [mem_ancE_med h1 h2 h3] at hxm
  have k1 := b1 e
  have k2 := b2 e
  have k3 := b3 e
  by_cases hx : e ∈ ancE x <;> by_cases hm : e ∈ ancE m <;> by_cases c1 : e ∈ ancE y1 <;>
    by_cases c2 : e ∈ ancE y2 <;> by_cases c3 : e ∈ ancE y3 <;> simp_all

/- Betweenness with the root vertex `[false]`: the ancestors of `y` are ancestors of `a`. -/
theorem btw_root_iff {a y : List Bool} : btw a y [false] ↔ ancE y ⊆ ancE a := by
  have h0 : ancE [false] = ∅ := by
    ext e; simp only [Finset.notMem_empty, iff_false]
    intro h; obtain ⟨p, n0, n1⟩ := (mem_ancE_iff (by simp)).mp h
    rcases List.prefix_cons_iff.mp p |>.imp id id with h' | h'
    · exact n0 h'
    · obtain ⟨t, rfl, ht⟩ := h'; exact n1 (by rw [List.prefix_nil.mp ht])
  constructor
  · intro h e he
    by_contra ha
    exact h e ⟨by rw [h0]; simp [ha], fun h' => ha (h'.mp he)⟩
  · intro h e ⟨hx, hm⟩
    rw [h0] at hx
    simp only [Finset.notMem_empty, iff_false] at hx
    exact hm ⟨fun h' => absurd (h h') hx, fun h' => absurd h' hx⟩

theorem prefix_of_ancE_subset {a y : List Bool} (hy : y ≠ []) (hy1 : y ≠ [false])
    (h : ancE y ⊆ ancE a) : y <+: a := by
  have : y ∈ ancE y := (mem_ancE_iff hy).mpr ⟨List.prefix_refl _, hy, hy1⟩
  have ha : a ≠ [] := by
    rintro rfl; have := h this; simp [ancE] at this
  exact ((mem_ancE_iff ha).mp (h this)).1

/- **Two candidates cannot both be bad** for the same vertex `X`: if `m` lies between `a` and
`a'`, `m'` between `a'` and `a`, and `m` is closer to `a`, then `m` lies between `a` and `X` or
`m'` lies between `a'` and `X`. -/
theorem not_both_bad {T : UTree X} (hT : ∀ w ∈ utreeEdgeLengths T, 0 ≤ w)
    {a a' m m' x : List Bool} {ta tm tm' : RTree X} (ha : usub T a = some ta)
    (hm : usub T m = some tm) (hm' : usub T m' = some tm')
    (h1 : btw a m a') (h2 : btw a' m' a) (hord : edist T a m < edist T a m')
    (bad : ¬btw a m x) (bad' : ¬btw a' m' x) : False := by
  have k : btw a m' x := btw_symm (btw_of_not_btw h2 bad')
  rcases btw_nested h1 (btw_symm h2) with h | h
  · exact bad (btw_trans h k)
  · have := edist_btw ha hm' hm h
    have : 0 ≤ edist T m' m := Finset.sum_nonneg fun e _ => uw_nonneg hT e
    linarith

/- **Concatenating paths**: if `c` lies between `y` and `p`, and `p` between `c` and `x`, with
`c ≠ p`, then `p` lies between `y` and `x`. -/
theorem btw_concat {y c p x : List Bool} (h1 : btw y c p) (h2 : btw c p x)
    (hcp : ∃ e, ¬(e ∈ ancE c ↔ e ∈ ancE p)) : btw y p x := by
  obtain ⟨e', he'⟩ := hcp
  intro e ⟨hyx, hpy⟩
  have k1 := h1 e
  have k2 := h2 e
  have l1 := h1 e'
  have l2 := h2 e'
  have q1 : qsplit y x c p e = 1 := by
    unfold qsplit; rw [ite_eq_left_iff.mpr (fun hn => absurd ?_ hn)]
    by_cases ha : e ∈ ancE y <;> by_cases hm : e ∈ ancE c <;> by_cases hx : e ∈ ancE p <;>
      by_cases hb : e ∈ ancE x <;> simp_all
  have q2 : qsplit y c x p e' = 1 := by
    unfold qsplit; rw [ite_eq_left_iff.mpr (fun hn => absurd ?_ hn)]
    by_cases ha : e' ∈ ancE y <;> by_cases hm : e' ∈ ancE c <;> by_cases hx : e' ∈ ancE p <;>
      by_cases hb : e' ∈ ancE x <;> simp_all
  exact qsplit_compat q1 q2

theorem exists_sep_of_ne {T : UTree X} {c p : List Bool} {tc tp : RTree X}
    (hc : usub T c = some tc) (hp : usub T p = some tp) (hne : c ≠ p) :
    ∃ e, ¬(e ∈ ancE c ↔ e ∈ ancE p) := by
  by_contra h
  push Not at h
  exact hne (eq_of_ancE_eq (ne_nil_of_usub hc) (ne_nil_of_usub hp) (Finset.ext h))

/- Two sets of vertices are **split-disjoint** if no edge separates two vertices of the first
and two vertices of the second. -/
def SplitDisj (P Q : Finset (List Bool)) : Prop :=
  ∀ e, ∀ x ∈ P, ∀ x' ∈ P, ∀ z ∈ Q, ∀ z' ∈ Q,
    (e ∈ ancE x ↔ e ∈ ancE x') ∨ (e ∈ ancE z ↔ e ∈ ancE z')

/- A vertex **spanned** by a set of vertices: it agrees with them on every edge on which they all
agree. -/
def Spanned (P : Finset (List Bool)) (m : List Bool) : Prop :=
  ∀ e, ∀ x ∈ P, ¬(e ∈ ancE m ↔ e ∈ ancE x) → ∃ x' ∈ P, ¬(e ∈ ancE x' ↔ e ∈ ancE x)

theorem spanned_mem {P : Finset (List Bool)} {m : List Bool} (hm : m ∈ P) : Spanned P m :=
  fun _ _ _ h => ⟨m, hm, h⟩

theorem spanned_med {P : Finset (List Bool)} {a1 a2 w : List Bool} (h1 : a1 ∈ P) (h2 : a2 ∈ P)
    (n1 : a1 ≠ []) (n2 : a2 ≠ []) (nw : w ≠ []) : Spanned P (med a1 a2 w) := by
  intro e x _ h
  rw [mem_ancE_med n1 n2 nw] at h
  by_cases cx : e ∈ ancE x
  · by_cases c1 : e ∈ ancE a1
    · by_cases c2 : e ∈ ancE a2
      · exact absurd (Iff.intro (fun _ => cx) (fun _ => Or.inl ⟨c1, c2⟩)) h
      · exact ⟨a2, h2, fun k => c2 (k.mpr cx)⟩
    · exact ⟨a1, h1, fun k => c1 (k.mpr cx)⟩
  · have hm : (e ∈ ancE a1 ∧ e ∈ ancE a2) ∨ (e ∈ ancE a2 ∧ e ∈ ancE w) ∨
        (e ∈ ancE a1 ∧ e ∈ ancE w) := by
      by_contra hn; exact h ⟨fun k => absurd k hn, fun k => absurd k cx⟩
    rcases hm with ⟨c1, -⟩ | ⟨c2, -⟩ | ⟨c1, -⟩
    · exact ⟨a1, h1, fun k => cx (k.mp c1)⟩
    · exact ⟨a2, h2, fun k => cx (k.mp c2)⟩
    · exact ⟨a1, h1, fun k => cx (k.mp c1)⟩

/- **Betweenness toward a split-disjoint set does not depend on the vertex chosen in it.** -/
theorem btw_uniform {P Q : Finset (List Bool)} (hPQ : SplitDisj P Q) {a m b b' : List Bool}
    (ha : a ∈ P) (hm : Spanned P m) (hb : b ∈ Q) (hb' : b' ∈ Q) (h : btw a m b) :
    btw a m b' := by
  intro e ⟨hab', hma⟩
  have k := h e
  obtain ⟨x', hx', hx'a⟩ := hm e a ha hma
  have hbb : ¬(e ∈ ancE b ↔ e ∈ ancE b') := fun hbb => k ⟨hab'.trans hbb.symm, hma⟩
  rcases hPQ e x' hx' a ha b hb b' hb' with h' | h'
  · exact hx'a h'
  · exact hbb h'

end WantedExt.Biology.KestenStigumMaxLikelihoodWanted
