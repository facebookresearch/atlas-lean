/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
public import Mathlib.Data.Nat.Dist

/-!
# Conflict-free synteny blocks

Lemaitre, Tannier, Gautier and Sagot, *Precise detection of rearrangement breakpoints in
mammalian chromosomes* (2008), Methods, “Building the synteny blocks”, Figures 2–3,
<https://doi.org/10.1186/1471-2105-9-286>. Both conflict tests use the **original** weak
components. The construction below specifies the blocks; it does not give a running-time bound.
-/

@[expose] public section

namespace Cslib.Bioinformatics.Rearrangement.Synteny

/-- A finite input is obtained by taking a finite anchor type `V`. Each anchor pairs one marker
in each genome. Axis `false` is the reference, `true` the other genome. Ranks are supplied in
chromosomal order, and may repeat on different chromosomes. `forward` means positive relative
orientation. Chromosome identifiers are local to each genome. -/
structure Anchors (V : Type*) where
  chrom : Bool → V → ℕ
  rank : Bool → V → ℕ
  forward : V → Bool
  unique : ∀ t a b, chrom t a = chrom t b → rank t a = rank t b → a = b

namespace Anchors

variable {V : Type*} (D : Anchors V)

/-- The other rank in the reference reading direction; decreasing ranks on a negative run
become increasing signed coordinates. -/
def oriented (a : V) : ℤ := if D.forward a then D.rank true a else -(D.rank true a : ℤ)

/-- A directed chaining arc: both rank increments in the common orientation are in `[1,k]`. -/
structure Arc (k : ℕ) (a b : V) : Prop where
  chrom : ∀ t, D.chrom t a = D.chrom t b
  sign : D.forward a = D.forward b
  first_lt : D.rank false a < D.rank false b
  first_gap : D.rank false b ≤ D.rank false a + k
  other_lt : D.oriented a < D.oriented b
  other_gap : D.oriented b ≤ D.oriented a + k

/-- The directed-increment test is exactly the paper's maximum of the two absolute rank
differences, with no finite distance across unequal chromosome pairs. -/
theorem arc_iff_max_dist {k : ℕ} {a b : V} : D.Arc k a b ↔
    (∀ t, D.chrom t a = D.chrom t b) ∧ D.forward a = D.forward b ∧
    D.rank false a < D.rank false b ∧ D.oriented a < D.oriented b ∧
    max (Nat.dist (D.rank false a) (D.rank false b))
      (Nat.dist (D.rank true a) (D.rank true b)) ≤ k := by
  constructor
  · intro h
    refine ⟨h.chrom, h.sign, h.first_lt, h.other_lt, max_le ?_ ?_⟩
    · rw [Nat.dist_eq_sub_of_le h.first_lt.le]
      have := h.first_gap
      omega
    · have ho := h.other_lt
      have hg := h.other_gap
      cases he : D.forward a <;> simp [oriented, ← h.sign, he, Nat.dist] at * <;> omega
  · rintro ⟨hc, hs, hf, ho, h⟩
    obtain ⟨hl, hr⟩ := max_le_iff.mp h
    refine ⟨hc, hs, hf, ?_, ho, ?_⟩
    · rw [Nat.dist_eq_sub_of_le hf.le] at hl
      omega
    · cases he : D.forward a <;> simp [oriented, ← hs, he, Nat.dist] at * <;> omega

/-- Weak graph of all directed chaining arcs (the paper's `Gₖ`). -/
def original (k : ℕ) : SimpleGraph V := SimpleGraph.fromRel (D.Arc k)

/-- The relative orders of two anchors agree after orienting the other chromosome. -/
def Agree (a b : V) : Prop :=
  (D.rank false a < D.rank false b ↔ D.oriented a < D.oriented b) ∧
  (D.rank false b < D.rank false a ↔ D.oriented b < D.oriented a)

/-- Type I compares one endpoint with one endpoint of an original arc in the same original
component. The arc incident to `y` is undirected here, so either endpoint is tested. -/
def TypeI (k : ℕ) (a b : V) : Prop := ∃ x y z, (x = a ∨ x = b) ∧
  (D.original k).Reachable x y ∧ (D.original k).Adj y z ∧ ¬D.Agree x y

/-- For endpoints `a,b` on one chromosome of axis `t`, `x` lies strictly between their markers
on that chromosome. No condition is imposed on the chromosome or rank of its mate. -/
def Between (t : Bool) (a x b : V) : Prop := D.chrom t x = D.chrom t a ∧
  ((D.rank t a < D.rank t x ∧ D.rank t x < D.rank t b) ∨
    (D.rank t b < D.rank t x ∧ D.rank t x < D.rank t a))

/-- Type II looks for a strictly intervening marker whose different **original** component
has at least `k` anchors. -/
def TypeII (k : ℕ) (a b : V) : Prop := ∃ x t, D.Between t a x b ∧
  ¬(D.original k).Reachable a x ∧ k ≤ ((D.original k).connectedComponentMk x).supp.ncard

/-- Retain a directed arc precisely when neither conflict exists in the original graph. -/
def Survives (k : ℕ) (a b : V) : Prop := D.Arc k a b ∧ ¬D.TypeI k a b ∧ ¬D.TypeII k a b

/-- Weak graph after simultaneous conflict deletion (`Hₖ`), on the unchanged anchor type. -/
def retained (k : ℕ) : SimpleGraph V := SimpleGraph.fromRel (D.Survives k)

/-- Output a retained component only at a positive threshold and strictly above that threshold. -/
def IsBlock (k : ℕ) (C : (D.retained k).ConnectedComponent) : Prop := 0 < k ∧ k < C.supp.ncard

section Enumeration

variable [Fintype V] [DecidableEq V]

instance (k : ℕ) (a b : V) : Decidable (D.Arc k a b) :=
  decidable_of_iff ((∀ t, D.chrom t a = D.chrom t b) ∧ D.forward a = D.forward b ∧
    D.rank false a < D.rank false b ∧ D.rank false b ≤ D.rank false a + k ∧
    D.oriented a < D.oriented b ∧ D.oriented b ≤ D.oriented a + k)
    ⟨fun ⟨c, s, l, h, l', h'⟩ ↦ ⟨c, s, l, h, l', h'⟩,
     fun h ↦ ⟨h.chrom, h.sign, h.first_lt, h.first_gap, h.other_lt, h.other_gap⟩⟩

instance (k : ℕ) : DecidableRel (D.original k).Adj :=
  inferInstanceAs (DecidableRel (SimpleGraph.fromRel (D.Arc k)).Adj)

instance (a b : V) : Decidable (D.Agree a b) := inferInstanceAs (Decidable (_ ∧ _))

instance (k : ℕ) (a b : V) : Decidable (D.TypeI k a b) :=
  inferInstanceAs (Decidable (∃ _ _ _, _))

instance (t : Bool) (a x b : V) : Decidable (D.Between t a x b) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- Test a component-size threshold by enumerating its finite support. -/
def decideComponentSize (G : SimpleGraph V) [DecidableRel G.Adj] (c : G.ConnectedComponent)
    (m : ℕ) : Decidable (m ≤ c.supp.ncard) :=
  decidable_of_iff (m ≤ c.supp.toFinset.card) (by rw [Set.ncard_eq_toFinset_card'])

instance (k : ℕ) (a b : V) : Decidable (D.TypeII k a b) := by
  letI (x : V) : Decidable (k ≤ ((D.original k).connectedComponentMk x).supp.ncard) :=
    decideComponentSize _ _ _
  exact inferInstanceAs (Decidable (∃ _ _, _))

instance (k : ℕ) (a b : V) : Decidable (D.Survives k a b) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

instance (k : ℕ) : DecidableRel (D.retained k).Adj :=
  inferInstanceAs (DecidableRel (SimpleGraph.fromRel (D.Survives k)).Adj)

instance (k : ℕ) (C : (D.retained k).ConnectedComponent) : Decidable (D.IsBlock k C) := by
  letI : Decidable (k + 1 ≤ C.supp.ncard) := decideComponentSize _ _ _
  exact inferInstanceAs (Decidable (0 < k ∧ k + 1 ≤ C.supp.ncard))

/-- Exhaustive finite enumeration of the qualifying components. No bound on its cost is asserted. -/
def blocks (k : ℕ) : Finset (D.retained k).ConnectedComponent :=
  Finset.univ.filter (D.IsBlock k)

@[simp] theorem mem_blocks (k : ℕ) (C : (D.retained k).ConnectedComponent) :
    C ∈ D.blocks k ↔ D.IsBlock k C := Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))

end Enumeration

variable {D} {k : ℕ} {a b x y : V}

private theorem adj_of_survives (h : D.Survives k a b) : (D.retained k).Adj a b :=
  ⟨fun e ↦ h.1.first_lt.ne (congrArg _ e), Or.inl h⟩

theorem retained_le_original : D.retained k ≤ D.original k := by
  intro u v h
  exact ⟨h.1, h.2.imp And.left And.left⟩

private theorem same_data (h : (D.original k).Reachable a b) :
    (∀ t, D.chrom t a = D.chrom t b) ∧ D.forward a = D.forward b := by
  obtain ⟨w⟩ := h
  induction w with
  | nil => exact ⟨fun _ ↦ rfl, rfl⟩
  | cons e _ ih =>
    rcases e.2 with h | h
    · exact ⟨fun t ↦ (h.chrom t).trans (ih.1 t), h.sign.trans ih.2⟩
    · exact ⟨fun t ↦ (h.chrom t).symm.trans (ih.1 t), h.sign.symm.trans ih.2⟩

private theorem endpoint_agrees (h : D.Survives k a b) (hx : x = a ∨ x = b)
    (hr : (D.original k).Reachable x y) {z : V} (hz : (D.original k).Adj y z) : D.Agree x y :=
  by_contra fun hn ↦ h.2.1 ⟨x, y, z, hx, hr, hz, hn⟩

private theorem incident_agrees (h : (D.retained k).Adj a b)
    (hr : (D.original k).Reachable a x) {z : V} (hz : (D.original k).Adj x z) : D.Agree a x := by
  rcases h.2 with hab | hba
  · exact endpoint_agrees hab (Or.inl rfl) hr hz
  · exact endpoint_agrees hba (Or.inr rfl) hr hz

private theorem block_incident {C : (D.retained k).ConnectedComponent} (hC : D.IsBlock k C)
    (ha : a ∈ C.supp) : ∃ b, (D.retained k).Adj a b := by
  obtain ⟨x, hx, hne⟩ := Set.exists_ne_of_one_lt_ncard (lt_of_le_of_lt hC.1 hC.2) a
  exact (C.reachable_of_mem_supp ha hx).nonempty_neighborSet_left hne.symm

/-- Every pair of anchors in an output block agrees in reference and oriented other rank.
They have one chromosome pair and one relative orientation. -/
theorem block_order {C : (D.retained k).ConnectedComponent} (hC : D.IsBlock k C)
    (ha : a ∈ C.supp) (hb : b ∈ C.supp) :
    (∀ t, D.chrom t a = D.chrom t b) ∧ D.forward a = D.forward b ∧ D.Agree a b := by
  have hr := (C.reachable_of_mem_supp ha hb).mono retained_le_original
  obtain ⟨u, hu⟩ := block_incident hC ha
  obtain ⟨v, hv⟩ := block_incident hC hb
  exact ⟨(same_data hr).1, (same_data hr).2, incident_agrees hu hr (retained_le_original hv)⟩

private theorem between_axes (h : D.Survives k a b) (hr : (D.original k).Reachable a x)
    {z : V} (hz : (D.original k).Adj x z) (t : Bool) :
    D.Between t a x b ↔ D.rank false a < D.rank false x ∧ D.rank false x < D.rank false b := by
  have e := adj_of_survives h
  have ax := (incident_agrees e hr hz).1
  have xb := (incident_agrees e.symm ((retained_le_original e.symm).reachable.trans hr) hz).2
  have ch := (same_data hr).1 t
  have sx := (same_data hr).2
  have sb := h.1.sign
  have ab := h.1.other_lt
  cases t with
  | false => simp only [Between, ch, true_and]; omega
  | true =>
    rw [ax, xb]
    simp only [Between, ch, true_and, oriented, ← sx, ← sb] at *
    split at ab <;> rename_i hs <;> simp [hs] at * <;> omega

private theorem between_nested {z : V} {t : Bool} (h : D.Between t a x b)
    (hz : D.Between t a z x) : D.Between t a z b := by
  refine ⟨hz.1, ?_⟩
  rcases h.2 with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases hz.2 with ⟨_, _⟩ | ⟨_, _⟩ <;> omega

/-- A survivor straddling another surviving endpoint in the same original component can be
shortened to that endpoint. The new arc inherits both endpoint comparisons; either of its open
rank windows is contained in the corresponding window of the old arc. -/
theorem survives_shorter (h : D.Survives k a b) (hr : (D.original k).Reachable a x)
    (hx : (D.retained k).Adj x y) {t : Bool} (hin : D.Between t a x b) : D.Survives k a x := by
  have hy := retained_le_original hx
  have haxis := between_axes h hr hy
  obtain ⟨hal, hbl⟩ := (haxis t).mp hin
  have e := adj_of_survives h
  have hao := (incident_agrees e hr hy).1.mp hal
  have hbo := (incident_agrees e.symm
    ((retained_le_original e.symm).reachable.trans hr) hy).2.mp hbl
  obtain ⟨hc, hs⟩ := same_data hr
  refine ⟨⟨hc, hs, hal, hbl.le.trans h.1.first_gap, hao, hbo.le.trans h.1.other_gap⟩, ?_, ?_⟩
  · rintro ⟨u, v, w, hu, huv, hvw, hbad⟩
    rcases hu with rfl | rfl
    · exact hbad (incident_agrees e huv hvw)
    · exact hbad (incident_agrees hx huv hvw)
  · rintro ⟨z, i, hz, hsep, hsize⟩
    exact h.2.2 ⟨z, i, between_nested ((haxis i).mpr ⟨hal, hbl⟩) hz, hsep, hsize⟩

private theorem reached_between [Finite V] (h : D.Survives k a b)
    {C : (D.retained k).ConnectedComponent} (hC : D.IsBlock k C) (hx : x ∈ C.supp)
    {t : Bool} (hin : D.Between t a x b) : (D.retained k).Reachable a x := by
  by_cases hr : (D.original k).Reachable a x
  · obtain ⟨y, hy⟩ := block_incident hC hx
    exact (adj_of_survives (survives_shorter h hr hy hin)).reachable
  · have hs : C.supp ⊆ ((D.original k).connectedComponentMk x).supp := by
      rw [← (C.mem_supp_iff x).mp hx]
      exact SimpleGraph.ConnectedComponent.connectedComponentMk_supp_subset_supp
        retained_le_original _ rfl
    exact (h.2.2 ⟨x, t, hin, hr, hC.2.le.trans (Set.ncard_le_ncard hs)⟩).elim

private theorem in_component_of_bracket [Finite V] {C E : (D.retained k).ConnectedComponent}
    (hE : D.IsBlock k E) (hx : x ∈ E.supp) (ha : a ∈ C.supp) (hb : b ∈ C.supp) {t : Bool}
    (hc : D.chrom t x = D.chrom t a) (hla : D.rank t a ≤ D.rank t x)
    (hlb : D.rank t x ≤ D.rank t b) : x ∈ C.supp := by
  obtain ⟨p⟩ := C.reachable_of_mem_supp ha hb
  have chrom_eq {v : V} (hv : v ∈ C.supp) : D.chrom t x = D.chrom t v :=
    hc.trans ((same_data ((C.reachable_of_mem_supp ha hv).mono retained_le_original)).1 t)
  rcases hla.eq_or_lt with he | hlt
  · rwa [D.unique t x a hc he.symm]
  obtain ⟨d, hd, hfst, hsnd⟩ := p.exists_boundary_dart {v | D.rank t v < D.rank t x} hlt
    (not_lt.mpr hlb)
  have hreach := p.reachable_of_mem_support p.start_mem_support
    (p.dart_fst_mem_support_of_mem_darts hd)
  have hf : d.fst ∈ C.supp := (SimpleGraph.ConnectedComponent.sound hreach).symm.trans ha
  have hs := C.mem_supp_of_adj_mem_supp hf d.adj
  change D.rank t d.fst < D.rank t x at hfst
  change ¬D.rank t d.snd < D.rank t x at hsnd
  rcases (le_of_not_gt hsnd).eq_or_lt with he | hgt
  · rwa [D.unique t x d.snd (chrom_eq hs) he]
  rcases d.adj.2 with e | e
  · have h := reached_between e hE hx ⟨chrom_eq hf, Or.inl ⟨hfst, hgt⟩⟩
    exact (SimpleGraph.ConnectedComponent.sound h).symm.trans hf
  · have h := reached_between e hE hx ⟨chrom_eq hs, Or.inr ⟨hfst, hgt⟩⟩
    exact (SimpleGraph.ConnectedComponent.sound h).symm.trans hs

/-- Closed rank interval spanned by a component on one axis, tagged by chromosome. -/
def rankSpan (C : (D.retained k).ConnectedComponent) (t : Bool) : Set (ℕ × ℕ) :=
  {p | ∃ a ∈ C.supp, ∃ b ∈ C.supp, D.chrom t a = p.1 ∧ p.2 ∈ Set.Icc (D.rank t a) (D.rank t b)}

/-- The closed rank spans of distinct output blocks are disjoint on each genome, even if the
blocks came from the same original component. This is stronger than disjoint vertex supports. -/
theorem disjoint_rankSpan [Finite V] {C E : (D.retained k).ConnectedComponent}
    (hC : D.IsBlock k C) (hE : D.IsBlock k E) (hne : C ≠ E) (t : Bool) :
    Disjoint (D.rankSpan C t) (D.rankSpan E t) := by
  apply Set.disjoint_left.mpr
  rintro p ⟨a, ha, b, hb, hca, lab, rab⟩ ⟨u, hu, v, hv, hcu, luv, ruv⟩
  have hc := hcu.trans hca.symm
  rcases le_total (D.rank t a) (D.rank t u) with h | h
  · exact hne (C.eq_of_common_vertex
      (in_component_of_bracket hE hu ha hb hc h (luv.trans rab)) hu)
  · exact hne (C.eq_of_common_vertex ha
      (in_component_of_bracket hC ha hu hv hc.symm h (lab.trans ruv)))

/-- A single anchor attains the lower (`upper = false`) or upper endpoint on the given genome. -/
def IsEnd (C : (D.retained k).ConnectedComponent) (t upper : Bool) (a : V) : Prop :=
  a ∈ C.supp ∧ ∀ x ∈ C.supp, if upper then D.rank t x ≤ D.rank t a else D.rank t a ≤ D.rank t x

/-- On each genome both extrema exist and are unique anchors, not just unique rank values. -/
theorem existsUnique_end [Finite V] (C : (D.retained k).ConnectedComponent) (t upper : Bool) :
    ∃! a, D.IsEnd C t upper a := by
  classical
  let s := C.supp.toFinite.toFinset
  have hm (a : V) : a ∈ s ↔ a ∈ C.supp := Set.Finite.mem_toFinset _
  obtain ⟨x, hx⟩ := C.nonempty_supp
  have hs : s.Nonempty := ⟨x, (hm x).mpr hx⟩
  have ex : ∃ a, D.IsEnd C t upper a := by
    cases upper
    · obtain ⟨a, ha, h⟩ := s.exists_min_image (D.rank t) hs
      exact ⟨a, (hm _).mp ha, fun y hy ↦ h y ((hm _).mpr hy)⟩
    · obtain ⟨a, ha, h⟩ := s.exists_max_image (D.rank t) hs
      exact ⟨a, (hm _).mp ha, fun y hy ↦ h y ((hm _).mpr hy)⟩
  obtain ⟨a, ha⟩ := ex
  refine ⟨a, ha, fun y hy ↦ D.unique t y a ?_ ?_⟩
  · exact (same_data ((C.reachable_of_mem_supp hy.1 ha.1).mono retained_le_original)).1 t
  · have hay := ha.2 y hy.1
    have hya := hy.2 a ha.1
    cases upper <;> exact le_antisymm (by assumption) (by assumption)

/-- Orthologous extremities: the *same anchor* attains the corresponding extremum in the other
genome. Lower pairs with lower for a forward block and with upper for a reversed block. -/
theorem end_other {C : (D.retained k).ConnectedComponent} (hC : D.IsBlock k C) {upper : Bool}
    (ha : D.IsEnd C false upper a) : D.IsEnd C true (if D.forward a then upper else !upper) a := by
  refine ⟨ha.1, fun x hx ↦ ?_⟩
  obtain ⟨_, hs, hag⟩ := block_order hC ha.1 hx
  obtain ⟨hax, hxa⟩ := hag
  have h := ha.2 x hx
  cases upper <;> cases he : D.forward a <;>
    simp [oriented, ← hs, he] at * <;> omega

/-- Physical realization by nonempty closed marker intervals. Only markers on the same
chromosome are compared: an earlier rank must end strictly before the later marker starts. -/
structure MarkerIntervals (P : Type*) [LinearOrder P] (D : Anchors V) where
  left : Bool → V → P
  right : Bool → V → P
  valid : ∀ t a, left t a ≤ right t a
  separated : ∀ t a b, D.chrom t a = D.chrom t b → D.rank t a < D.rank t b → right t a < left t b

namespace MarkerIntervals

variable {P : Type*} [LinearOrder P] (M : MarkerIntervals P D)

/-- Physical block coordinates: the closed hull of the component's marker intervals on its
chromosome. This retains bases between markers as well as the markers themselves. -/
def span (C : (D.retained k).ConnectedComponent) (t : Bool) : Set (ℕ × P) :=
  {p | ∃ a ∈ C.supp, ∃ b ∈ C.supp, D.chrom t a = p.1 ∧ p.2 ∈ Set.Icc (M.left t a) (M.right t b)}

private theorem bounds_mono {t : Bool} (hc : D.chrom t a = D.chrom t b)
    (hr : D.rank t a ≤ D.rank t b) : M.left t a ≤ M.left t b ∧ M.right t a ≤ M.right t b := by
  rcases hr.eq_or_lt with he | hlt
  · cases D.unique t a b hc he
    exact ⟨le_rfl, le_rfl⟩
  · have e := (M.separated t a b hc hlt).le
    exact ⟨(M.valid t a).trans e, e.trans (M.valid t b)⟩

/-- Physical coordinates run from the left end of the least-rank marker to the right end of
the greatest-rank marker on this axis. `end_other` identifies the corresponding anchor pair. -/
theorem mem_span_iff {C : (D.retained k).ConnectedComponent} {t : Bool}
    (ha : D.IsEnd C t false a) (hb : D.IsEnd C t true b) (p : ℕ × P) :
    p ∈ M.span C t ↔ D.chrom t a = p.1 ∧ p.2 ∈ Set.Icc (M.left t a) (M.right t b) := by
  constructor
  · rintro ⟨u, hu, v, hv, hc, lo, hi⟩
    have cau := (same_data ((C.reachable_of_mem_supp ha.1 hu).mono retained_le_original)).1 t
    have cvb := (same_data ((C.reachable_of_mem_supp hv hb.1).mono retained_le_original)).1 t
    exact ⟨cau.trans hc, ((M.bounds_mono cau (ha.2 u hu)).1).trans lo,
      hi.trans (M.bounds_mono cvb (hb.2 v hv)).2⟩
  · exact fun h ↦ ⟨a, ha.1, b, hb.1, h⟩

/-- On either genome the physical intervals of distinct output blocks never intersect. -/
theorem disjoint_span [Finite V] {C E : (D.retained k).ConnectedComponent}
    (hC : D.IsBlock k C) (hE : D.IsBlock k E) (hne : C ≠ E) (t : Bool) :
    Disjoint (M.span C t) (M.span E t) := by
  apply Set.disjoint_left.mpr
  rintro p ⟨a, ha, b, hb, hca, la, rb⟩ ⟨u, hu, v, hv, hcu, lu, rv⟩
  have cau := hca.trans hcu.symm
  have hcb := ((block_order hC ha hb).1 t).symm.trans cau
  have hcv := ((block_order hE hu hv).1 t).symm.trans cau.symm
  have hub : D.rank t u ≤ D.rank t b := by
    by_contra! h
    exact (M.separated t b u hcb h).not_ge (lu.trans rb)
  have hav : D.rank t a ≤ D.rank t v := by
    by_contra! h
    exact (M.separated t v a hcv h).not_ge (la.trans rv)
  rcases le_total (D.rank t a) (D.rank t u) with h | h
  · exact hne (C.eq_of_common_vertex (in_component_of_bracket hE hu ha hb cau.symm h hub) hu)
  · exact hne (C.eq_of_common_vertex ha (in_component_of_bracket hC ha hu hv cau h hav))

end MarkerIntervals
end Anchors
end Cslib.Bioinformatics.Rearrangement.Synteny
