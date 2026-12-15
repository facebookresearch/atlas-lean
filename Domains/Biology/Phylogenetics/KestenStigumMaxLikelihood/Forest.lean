/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.KestenStigumMaxLikelihood.Quartet

/-!
# Counting unclean vertices

A vertex of a cluster all of whose descendants within `C` levels are unclean has, by local
density, exponentially many unclean descendants `C` levels down. Counting along each residue of
the depth modulo `C`, the number of such vertices is at most `C |O| / (F - 1)` for the overlap set
`O` and the frontier bound `F`.
-/

@[expose] public section

namespace WantedExt.Biology.KestenStigumMaxLikelihoodWanted

open MathlibExt.Biology.Phylogenetics.BalancedMinimumEvolution

variable {X : Type*} [DecidableEq X]

section count

variable (ℓ : ℕ) {℘ : ℕ}

omit [DecidableEq X] in
theorem dense_top {t : RTreeU X} (h : DenseOff ℓ ℘ ℓ t) : 2 ^ ℓ - ℘ ≤ cnt t ℓ := by
  rcases t with x | ⟨a, s⟩ | ⟨a, l, b, r⟩
  · simp [cnt]
  · exact h.1 rfl
  · exact h.1 rfl

omit [DecidableEq X] in
/- **Counts grow geometrically** in a locally dense tree. -/
theorem cnt_grow (hℓ : 1 ≤ ℓ) :
    ∀ (t : RTreeU X) (r : ℕ), 1 ≤ r → r ≤ ℓ → DenseOff ℓ ℘ r t → ∀ m : ℕ,
      cnt t r * (2 ^ ℓ - ℘) ^ m ≤ cnt t (r + m * ℓ) := by
  intro t
  induction t with
  | leaf x =>
    intro r _ _ _ m
    simp only [cnt]
    rw [pow_add, pow_mul']
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.sub_le _ _) _)
  | unary a s ih =>
    intro r hr1 hrl hD m
    obtain ⟨r0, rfl⟩ : ∃ r0, r = r0 + 1 := ⟨r - 1, by omega⟩
    rw [show r0 + 1 + m * ℓ = (r0 + m * ℓ) + 1 by ring]
    simp only [cnt]
    have hn : nextR ℓ (r0 + 1) = if r0 = 0 then ℓ else r0 := by
      unfold nextR; split_ifs <;> omega
    have hs := hD.2
    rw [hn] at hs
    by_cases h0 : r0 = 0
    · subst h0
      rw [ite_eq_left rfl] at hs
      rcases m with _ | m
      · simp
      · have k1 := ih ℓ hℓ le_rfl hs m
        have k2 := dense_top ℓ hs
        rw [cnt_zero, one_mul, pow_succ]
        calc (2 ^ ℓ - ℘) ^ m * (2 ^ ℓ - ℘) ≤ (2 ^ ℓ - ℘) ^ m * cnt s ℓ :=
              Nat.mul_le_mul_left _ k2
          _ = cnt s ℓ * (2 ^ ℓ - ℘) ^ m := by ring
          _ ≤ cnt s (ℓ + m * ℓ) := k1
          _ = cnt s (0 + (m + 1) * ℓ) := by ring_nf
    · rw [ite_eq_right h0] at hs
      exact ih r0 (by omega) (by omega) hs m
  | node a l b t ihl iht =>
    intro r hr1 hrl hD m
    obtain ⟨r0, rfl⟩ : ∃ r0, r = r0 + 1 := ⟨r - 1, by omega⟩
    rw [show r0 + 1 + m * ℓ = (r0 + m * ℓ) + 1 by ring]
    simp only [cnt]
    have hn : nextR ℓ (r0 + 1) = if r0 = 0 then ℓ else r0 := by
      unfold nextR; split_ifs <;> omega
    have hl := hD.2.1
    have ht := hD.2.2
    rw [hn] at hl ht
    by_cases h0 : r0 = 0
    · subst h0
      rw [ite_eq_left rfl] at hl ht
      rcases m with _ | m
      · simp
      · have k1 := ihl ℓ hℓ le_rfl hl m
        have k2 := dense_top ℓ hl
        have k3 := iht ℓ hℓ le_rfl ht m
        have k4 := dense_top ℓ ht
        rw [cnt_zero, cnt_zero]
        have e1 : cnt l (0 + (m + 1) * ℓ) = cnt l (ℓ + m * ℓ) := by ring_nf
        have e2 : cnt t (0 + (m + 1) * ℓ) = cnt t (ℓ + m * ℓ) := by ring_nf
        rw [e1, e2]
        have m1 : (2 ^ ℓ - ℘) ^ (m + 1) ≤ cnt l ℓ * (2 ^ ℓ - ℘) ^ m := by
          rw [pow_succ, mul_comm]; exact Nat.mul_le_mul_right _ k2
        have m2 : (2 ^ ℓ - ℘) ^ (m + 1) ≤ cnt t ℓ * (2 ^ ℓ - ℘) ^ m := by
          rw [pow_succ, mul_comm]; exact Nat.mul_le_mul_right _ k4
        nlinarith
    · rw [ite_eq_right h0] at hl ht
      have k1 := ihl r0 (by omega) (by omega) hl m
      have k2 := iht r0 (by omega) (by omega) ht m
      nlinarith

omit [DecidableEq X] in
theorem cnt_mono_succ : ∀ (t : RTreeU X) (j : ℕ), cnt t j ≤ cnt t (j + 1)
  | .leaf _, j => by simp only [cnt]; rw [pow_succ]; omega
  | .unary _ s, 0 => by simp only [cnt]; rw [cnt_zero]
  | .unary _ s, j + 1 => by simp only [cnt]; exact cnt_mono_succ s j
  | .node _ l _ t, 0 => by simp only [cnt]; rw [cnt_zero, cnt_zero]; omega
  | .node _ l _ t, j + 1 => by
    simp only [cnt]; have := cnt_mono_succ l j; have := cnt_mono_succ t j; omega

omit [DecidableEq X] in
theorem cnt_mono (t : RTreeU X) {i j : ℕ} (h : i ≤ j) : cnt t i ≤ cnt t j := by
  induction j with
  | zero => rw [Nat.le_zero.mp h]
  | succ j ih =>
    rcases Nat.lt_or_ge i (j + 1) with k | k
    · exact (ih (by omega)).trans (cnt_mono_succ t j)
    · rw [show i = j + 1 by omega]

end count

omit [DecidableEq X] in
theorem cnt_comb' {a b : ℝ} {L R : Option (RTreeU X)} {W : RTreeU X} (h : comb a L b R = some W)
    (j : ℕ) : cnt W (j + 1) = L.elim 0 (fun P => cnt P j) + R.elim 0 (fun P => cnt P j) := by
  have := cnt_comb a b L R j
  rw [h] at this; exact this

omit [DecidableEq X] in
theorem comb_labels_sub {a b : ℝ} {L R : Option (RTreeU X)} {W : RTreeU X}
    (h : comb a L b R = some W) :
    (∀ P, L = some P → ∀ y ∈ P.labels, y ∈ W.labels) ∧
      (∀ P, R = some P → ∀ y ∈ P.labels, y ∈ W.labels) := by
  rcases L with _ | L <;> rcases R with _ | R <;> simp only [comb, Option.some.injEq,
    reduceCtorEq] at h <;> subst h <;>
    refine ⟨fun P hP y hy => ?_, fun P hP y hy => ?_⟩ <;> simp only [reduceCtorEq,
      Option.some.injEq] at hP <;> subst hP <;>
    simp [RTreeU.labels_unary, RTreeU.labels_node, hy]

section positions

variable (ℓ : ℕ) (M : Finset X → Prop) [DecidablePred M] {T₀ : UTree X}
  (hL₀ : ∀ x : X, x ∈ T₀.labels) (hnd₀ : T₀.labels.Nodup)

open scoped Classical in
/- The vertices of a cluster `j` levels below `w`. -/
noncomputable def positions (c w : List Bool) (j : ℕ) : Finset (List Bool) :=
  (((allLists j).filter fun s => s.length = j).image (w ++ ·)).filter (InCl ℓ M T₀ c)

theorem mem_positions {c w u : List Bool} {j : ℕ} :
    u ∈ positions ℓ M (T₀ := T₀) c w j ↔ w <+: u ∧ u.length = w.length + j ∧ InCl ℓ M T₀ c u := by
  classical
  simp only [positions, Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨⟨s, ⟨-, hs⟩, rfl⟩, h⟩
    exact ⟨List.prefix_append _ _, by simp [hs], h⟩
  · rintro ⟨⟨s, rfl⟩, hl, h⟩
    exact ⟨⟨s, ⟨mem_allLists (by simp at hl; omega), by simp at hl; omega⟩, rfl⟩, h⟩

include hL₀ hnd₀ in
/- **Counts are vertex counts** while no leaf is reached. -/
theorem positions_ge (hℓ : 1 ≤ ℓ) : ∀ (j : ℕ) {c w : List Bool}, InCl ℓ M T₀ c w →
    (∀ x ∈ piece ℓ M T₀ c w, w.length + j ≤ (uaddr T₀ x).length) →
    ∀ {W : RTreeU X}, gpA ℓ M T₀ w = some W → cnt W j ≤ (positions ℓ M (T₀ := T₀) c w j).card := by
  classical
  intro j
  induction j with
  | zero =>
    intro c w hw _ W _
    rw [cnt_zero]
    exact Finset.card_pos.mpr ⟨w, (mem_positions ℓ M).mpr ⟨List.prefix_refl _, by simp, hw⟩⟩
  | succ j ih =>
    intro c w hw hdep W hW
    obtain ⟨W', hW', hWl⟩ := gpA_inCl ℓ M hL₀ hnd₀ hℓ hw
    rw [hW] at hW'; cases hW'
    obtain ⟨t, ht, -⟩ := gpA_usub ℓ M hW
    rcases t with x' | ⟨a, l, b, r⟩
    · exfalso
      have hg : gpA ℓ M T₀ w = some (.leaf x') := by simp [gpA, ht, gp]
      rw [hW] at hg; cases hg
      have e := gpA_leaf ℓ M hnd₀ hW
      have hx' : x' ∈ piece ℓ M T₀ c w := by
        rw [← hWl, List.mem_toFinset]; simp [RTreeU.labels, RTreeU.leaves]
      have := hdep x' hx'
      rw [e] at this; omega
    · have hc := gpA_comb ℓ M hℓ hW ht
      rw [cnt_comb' hc j]
      obtain ⟨sub0, sub1⟩ := comb_labels_sub hc
      have child : ∀ (d : Bool) {Wd : RTreeU X}, gpA ℓ M T₀ (w ++ [d]) = some Wd →
          cnt Wd j ≤ (positions ℓ M (T₀ := T₀) c (w ++ [d]) j).card := by
        intro d Wd hWd
        have hsub : ∀ y ∈ Wd.labels, y ∈ piece ℓ M T₀ c (w ++ [d]) := by
          intro y hy
          have hyW : y ∈ W.labels := by
            cases d
            · exact sub0 Wd hWd y hy
            · exact sub1 Wd hWd y hy
          have hyp : y ∈ piece ℓ M T₀ c w := by rw [← hWl]; exact List.mem_toFinset.mpr hyW
          exact (mem_piece ℓ M).mpr ⟨((mem_piece ℓ M).mp hyp).1,
            (gpA_labels_below ℓ M hnd₀ hWd hy).2⟩
        obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil _ (labels_ne_nil' Wd)
        have hwd : InCl ℓ M T₀ c (w ++ [d]) :=
          ⟨hw.1, hw.2.1.trans (List.prefix_append _ _), ⟨y, hsub y hy⟩⟩
        exact ih hwd (fun x hx => by
          have := hdep x (piece_mono ℓ M (List.prefix_append _ _) hx)
          simp only [List.length_append, List.length_singleton]; omega) hWd
      -- the two families of positions are disjoint and lie among those of `w`
      have hsplit : positions ℓ M (T₀ := T₀) c (w ++ [false]) j ∪
          positions ℓ M (T₀ := T₀) c (w ++ [true]) j ⊆ positions ℓ M (T₀ := T₀) c w (j + 1) := by
        intro u hu
        rw [Finset.mem_union, mem_positions, mem_positions] at hu
        rw [mem_positions]
        rcases hu with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;>
          exact ⟨(List.prefix_append _ _).trans h1, by simp at h2; omega, h3⟩
      have hdisj : Disjoint (positions ℓ M (T₀ := T₀) c (w ++ [false]) j)
          (positions ℓ M (T₀ := T₀) c (w ++ [true]) j) := by
        rw [Finset.disjoint_left]
        intro u h1 h2
        rw [mem_positions] at h1 h2
        have := prefix_singleton_eq h1.1 h2.1
        simp at this
      have tot := Finset.card_le_card hsplit
      rw [Finset.card_union_of_disjoint hdisj] at tot
      have e0 : (gpA ℓ M T₀ (w ++ [false])).elim 0 (fun P => cnt P j) ≤
          (positions ℓ M (T₀ := T₀) c (w ++ [false]) j).card := by
        rcases h0 : gpA ℓ M T₀ (w ++ [false]) with _ | W0
        · simp
        · exact child false h0
      have e1 : (gpA ℓ M T₀ (w ++ [true])).elim 0 (fun P => cnt P j) ≤
          (positions ℓ M (T₀ := T₀) c (w ++ [true]) j).card := by
        rcases h1 : gpA ℓ M T₀ (w ++ [true]) with _ | W1
        · simp
        · exact child true h1
      omega

include hL₀ hnd₀ in
/- **Frontier bound**: a vertex of a cluster with no cluster leaf within `C ≥ ℓ` levels below it
has at least `(2^ℓ - 1)^(C/ℓ - 1)` cluster vertices `C` levels below it. -/
theorem frontier_ge (hℓ : 1 ≤ ℓ) {c w : List Bool} (hw : InCl ℓ M T₀ c w) {C : ℕ} (hC : ℓ ≤ C)
    (hdep : ∀ x ∈ piece ℓ M T₀ c w, w.length + C ≤ (uaddr T₀ x).length) :
    (2 ^ ℓ - 1) ^ (C / ℓ - 1) ≤ (positions ℓ M (T₀ := T₀) c w C).card := by
  obtain ⟨W, hW, -⟩ := gpA_inCl ℓ M hL₀ hnd₀ hℓ hw
  obtain ⟨t, ht, hg⟩ : ∃ t, usub T₀ w = some t ∧ gp ℓ M (offs ℓ w.length) t = some W := by
    simp only [gpA] at hW
    rcases ht : usub T₀ w with _ | t
    · rw [ht] at hW; simp at hW
    · rw [ht] at hW; exact ⟨t, rfl, hW⟩
  have hD := denseOff_gp hg
  have hr : 1 ≤ offs ℓ w.length ∧ offs ℓ w.length ≤ ℓ := by
    unfold offs; have := Nat.mod_lt w.length (by omega : 0 < ℓ); omega
  have k1 := cnt_grow ℓ hℓ W _ hr.1 hr.2 hD (C / ℓ - 1)
  have k2 : offs ℓ w.length + (C / ℓ - 1) * ℓ ≤ C := by
    have h1 : 1 ≤ C / ℓ := (Nat.one_le_div_iff (by omega)).mpr hC
    have h2 := Nat.div_mul_le_self C ℓ
    have h3 : (C / ℓ - 1) * ℓ + ℓ = C / ℓ * ℓ := by
      rw [Nat.sub_mul, one_mul]; have : ℓ ≤ C / ℓ * ℓ := by nlinarith
      omega
    omega
  have k3 := cnt_mono W k2
  have k4 := positions_ge ℓ M hL₀ hnd₀ hℓ C hw hdep hW
  have k5 := cnt_pos W (offs ℓ w.length)
  calc (2 ^ ℓ - 1) ^ (C / ℓ - 1) ≤ cnt W (offs ℓ w.length) * (2 ^ ℓ - 1) ^ (C / ℓ - 1) :=
        Nat.le_mul_of_pos_left _ k5
    _ ≤ _ := k1
    _ ≤ _ := k3
    _ ≤ _ := k4

end positions

section forest

variable (ℓ : ℕ) (M : Finset X → Prop) [DecidablePred M] {T₀ T₁ : UTree X}

variable (T₀ T₁) in
/- A vertex of a cluster all of whose cluster descendants within `C` levels are unclean. -/
def Full (c u : List Bool) (C : ℕ) : Prop :=
  ∀ u', InCl ℓ M T₀ c u' → u <+: u' → u'.length ≤ u.length + C → ¬CleanV ℓ M T₀ T₁ c u'

variable (hpos₀ : ∀ w ∈ utreeEdgeLengths T₀, 0 < w) (hpos₁ : ∀ w ∈ utreeEdgeLengths T₁, 0 < w)
  (hL₀ : ∀ x : X, x ∈ T₀.labels) (hL₁ : ∀ x : X, x ∈ T₁.labels)
  (hnd₀ : T₀.labels.Nodup)
  (hMM : ∀ S, M S → ∀ y ∈ S, ∀ z ∈ S,
    edist T₀ (uaddr T₀ y) (uaddr T₀ z) = edist T₁ (uaddr T₁ y) (uaddr T₁ z))

theorem inCl_mem_vset {c u : List Bool} (h : InCl ℓ M T₀ c u) : u ∈ Vset T₀ := by
  obtain ⟨x, hx⟩ := h.2.2
  exact mem_vset (List.mem_toFinset.mp (Finset.mem_filter.mp (piece_sub ℓ M c u hx)).1)
    ((mem_piece ℓ M).mp hx).2

theorem inCl_up {c u u' : List Bool} (h : InCl ℓ M T₀ c u') (hcu : c <+: u) (huu : u <+: u') :
    InCl ℓ M T₀ c u := ⟨h.1, hcu, h.2.2.imp fun _ hx => piece_mono ℓ M huu hx⟩

open scoped Classical in
include hpos₀ hpos₁ hL₀ hL₁ hnd₀ hMM in
/- **Counting full vertices of one residue** (derived here): in the forest of unclean cluster
vertices at depths `≡ r (mod C)`, full vertices have at least `F` children and the leaves carry
distinct overlap pairs, so `(F - 1)` times the number of full vertices is at most `|O|`. -/
theorem full_count (hℓ : 3 ≤ ℓ) {C : ℕ} (hC : ℓ ≤ C) (r : ℕ) :
    ((2 ^ ℓ - 1) ^ (C / ℓ - 1) - 1) *
      ((CR ℓ M T₀ ×ˢ Vset T₀).filter fun n => InCl ℓ M T₀ n.1 n.2 ∧ Full ℓ M T₀ T₁ n.1 n.2 C ∧
        n.2.length % C = r).card ≤ (Opairs ℓ M T₀ T₁).card := by
  set F := (2 ^ ℓ - 1) ^ (C / ℓ - 1)
  set N := (CR ℓ M T₀ ×ˢ Vset T₀).filter fun n => InCl ℓ M T₀ n.1 n.2 ∧
    ¬CleanV ℓ M T₀ T₁ n.1 n.2 ∧ n.2.length % C = r
  set Fu := (CR ℓ M T₀ ×ˢ Vset T₀).filter fun n => InCl ℓ M T₀ n.1 n.2 ∧
    Full ℓ M T₀ T₁ n.1 n.2 C ∧ n.2.length % C = r
  have hCpos : 0 < C := by omega
  -- the parent at `C` levels up
  let par : List Bool × List Bool → Option (List Bool × List Bool) := fun n =>
    if C ≤ n.2.length ∧ InCl ℓ M T₀ n.1 (n.2.take (n.2.length - C)) then
      some (n.1, n.2.take (n.2.length - C)) else none
  have modsub : ∀ a, C ≤ a → (a - C) % C = a % C := fun a ha => by
    have := Nat.add_mod_right (a - C) C
    rw [Nat.sub_add_cancel ha] at this; exact this.symm
  have par_mem : ∀ n ∈ N, ∀ m, par n = some m → m ∈ N := by
    intro n hn m hm
    simp only [par] at hm
    split_ifs at hm with h
    cases hm
    simp only [N, Finset.mem_filter] at hn
    obtain ⟨-, -, hn2, hn3⟩ := hn
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h.2.1, inCl_mem_vset ℓ M h.2⟩, h.2,
      fun hcl => hn2 (hcl.mono ℓ M (List.take_prefix _ _)), ?_⟩
    simp only [List.length_take]
    rw [min_eq_left (by omega), modsub _ h.1, hn3]
  -- children
  let ch : List Bool × List Bool → Finset (List Bool × List Bool) := fun m =>
    N.filter fun n => par n = some m
  set L := N.filter fun m => ch m = ∅
  -- the sum of children counts is the number of non-roots
  have hsum : ∑ m ∈ N, (ch m).card ≤ N.card := by
    rw [← Finset.card_biUnion (fun m₁ _ m₂ _ hne => by
      change Disjoint (ch m₁) (ch m₂)
      rw [Finset.disjoint_left]
      intro n h1 h2
      have e1 := (Finset.mem_filter.mp h1).2
      have e2 := (Finset.mem_filter.mp h2).2
      rw [e1] at e2; exact hne (Option.some.inj e2))]
    exact Finset.card_le_card (Finset.biUnion_subset.mpr fun m _ => Finset.filter_subset _ _)
  -- full vertices have many children
  have hfullN : Fu ⊆ N := by
    intro n hn
    simp only [Fu, N, Finset.mem_filter] at hn ⊢
    obtain ⟨h0, h1, h2, h3⟩ := hn
    exact ⟨h0, h1, h2 n.2 h1 (List.prefix_refl _) (by omega), h3⟩
  have hFch : ∀ m ∈ Fu, F ≤ (ch m).card := by
    intro m hm
    simp only [Fu, Finset.mem_filter] at hm
    obtain ⟨-, hin, hfu, hres⟩ := hm
    have hleaf : ∀ x ∈ piece ℓ M T₀ m.1 m.2, m.2.length + C ≤ (uaddr T₀ x).length := by
      intro x hx
      by_contra hlt
      push Not at hlt
      have hxin : InCl ℓ M T₀ m.1 (uaddr T₀ x) :=
        ⟨hin.1, hin.2.1.trans ((mem_piece ℓ M).mp hx).2, ⟨x, (mem_piece ℓ M).mpr
          ⟨((mem_piece ℓ M).mp hx).1, List.prefix_refl _⟩⟩⟩
      exact hfu _ hxin ((mem_piece ℓ M).mp hx).2 (by omega) (cleanV_leaf ℓ M hL₀)
    have hfr := frontier_ge ℓ M hL₀ hnd₀ (by omega) hin hC hleaf
    refine hfr.trans ?_
    rw [← Finset.card_image_of_injective _ (f := fun u => (m.1, u)) (fun a b h => by
      simpa using h)]
    refine Finset.card_le_card fun n hn => ?_
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hn
    obtain ⟨hmu, hlen, hinu⟩ := (mem_positions ℓ M).mp hu
    have hunc : ¬CleanV ℓ M T₀ T₁ m.1 u := hfu u hinu hmu (by omega)
    have htake : u.take (u.length - C) = m.2 := by
      rw [List.prefix_iff_eq_take.mp hmu]; congr 1; omega
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hin.1,
      inCl_mem_vset ℓ M hinu⟩, hinu, hunc, ?_⟩, ?_⟩
    · rw [hlen, Nat.add_mod_right, hres]
    · simp only [par]
      rw [ite_eq_left ⟨by omega, by rw [htake]; exact hin⟩, htake]
  -- leaves carry distinct overlap pairs
  have hleaves : L.card ≤ (Opairs ℓ M T₀ T₁).card := by
    have pick : ∀ m ∈ L, ∃ v, m.2 <+: v ∧ m.2 ≠ v ∧ (m.1, v) ∈ Opairs ℓ M T₀ T₁ := by
      intro m hm
      obtain ⟨hmN, -⟩ := Finset.mem_filter.mp hm
      simp only [N, Finset.mem_filter] at hmN
      exact opair_below ℓ M hL₀ hL₁ hnd₀ hpos₀ hpos₁ hℓ hMM hmN.2.1.1 hmN.2.2.1
    choose! v hv1 hv2 hv3 using pick
    refine Finset.card_le_card_of_injOn (fun m => (m.1, v m)) (fun m hm => hv3 m hm) ?_
    intro m hm m' hm' he
    simp only [Prod.mk.injEq] at he
    obtain ⟨he1, he2⟩ := he
    obtain ⟨hmN, hmL⟩ := Finset.mem_filter.mp hm
    obtain ⟨hmN', hmL'⟩ := Finset.mem_filter.mp hm'
    have hNm := hmN
    have hNm' := hmN'
    simp only [N, Finset.mem_filter] at hNm hNm'
    have comp : m.2 <+: m'.2 ∨ m'.2 <+: m.2 := prefix_or_prefix (hv1 m hm) (he2 ▸ hv1 m' hm')
    -- two comparable leaves of the same residue coincide
    have one : ∀ {a b : List Bool × List Bool}, a ∈ L → b ∈ N → a.1 = b.1 → a.2 <+: b.2 →
        a.2 = b.2 := by
      intro a b ha hb h1 h2
      obtain ⟨haN, haL⟩ := Finset.mem_filter.mp ha
      have hbN := hb
      simp only [N, Finset.mem_filter] at haN hbN
      by_contra hne
      have hlt : a.2.length < b.2.length :=
        lt_of_le_of_ne h2.length_le fun h => hne (h2.eq_of_length h)
      have hdiv : C ≤ b.2.length - a.2.length := by
        have hm : (b.2.length - a.2.length) % C = 0 :=
          Nat.sub_mod_eq_zero_of_mod_eq (hbN.2.2.2.trans haN.2.2.2.symm)
        exact Nat.le_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero hm)
      set w := b.2.take (a.2.length + C)
      have hw : a.2 <+: w := prefix_take_of_le h2 (by omega)
      have hwb : w <+: b.2 := List.take_prefix _ _
      have hwl : w.length = a.2.length + C := by simp [w]; omega
      have hwin : InCl ℓ M T₀ a.1 w := inCl_up ℓ M (h1 ▸ hbN.2.1) (haN.2.1.2.1.trans hw) hwb
      have hwN : (a.1, w) ∈ N := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨(Finset.mem_product.mp haN.1).1,
        inCl_mem_vset ℓ M hwin⟩, hwin, fun hcl => (h1 ▸ hbN.2.2.1) (hcl.mono ℓ M hwb), by
        rw [hwl, Nat.add_mod_right]; exact haN.2.2.2⟩
      have hpar : par (a.1, w) = some a := by
        simp only [par]
        have ht : w.take (w.length - C) = a.2 := by
          rw [List.prefix_iff_eq_take.mp hw]; congr 1; omega
        rw [ite_eq_left ⟨by omega, by rw [ht]; exact haN.2.1⟩, ht]
      have : (a.1, w) ∈ ch a := Finset.mem_filter.mpr ⟨hwN, hpar⟩
      rw [haL] at this; simp at this
    have e1 : m.1 = m'.1 := he1
    rcases comp with k | k
    · exact Prod.ext e1 (one hm hmN' e1 k)
    · exact Prod.ext e1 (one hm' hmN e1.symm k).symm
  -- conclude
  have hdisj : Disjoint Fu L := by
    rw [Finset.disjoint_left]
    intro m hm hmL
    have h1 := hFch m hm
    have h2 := (Finset.mem_filter.mp hmL).2
    rw [h2, Finset.card_empty] at h1
    have : 1 ≤ F := Nat.one_le_pow _ _ (by
      have : 2 ^ 1 ≤ 2 ^ ℓ := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega)
    omega
  have hsplit : ∑ m ∈ N, (ch m).card ≥ F * Fu.card + (N \ (Fu ∪ L)).card := by
    have hFuL : Fu ∪ L ⊆ N := Finset.union_subset hfullN (Finset.filter_subset _ _)
    rw [← Finset.sum_sdiff hFuL, Finset.sum_union hdisj]
    have a1 : F * Fu.card ≤ ∑ m ∈ Fu, (ch m).card := by
      rw [mul_comm, ← smul_eq_mul, ← Finset.sum_const]; exact Finset.sum_le_sum hFch
    have a2 : (N \ (Fu ∪ L)).card ≤ ∑ m ∈ N \ (Fu ∪ L), (ch m).card := by
      rw [Finset.card_eq_sum_ones]
      refine Finset.sum_le_sum fun m hm => ?_
      obtain ⟨hmN, hm'⟩ := Finset.mem_sdiff.mp hm
      have : m ∉ L := fun h => hm' (Finset.mem_union_right _ h)
      have hne : ch m ≠ ∅ := fun h => this (Finset.mem_filter.mpr ⟨hmN, h⟩)
      exact Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne)
    omega
  have hcardN : N.card = Fu.card + L.card + (N \ (Fu ∪ L)).card := by
    have hFuL : Fu ∪ L ⊆ N := Finset.union_subset hfullN (Finset.filter_subset _ _)
    rw [← Finset.card_union_of_disjoint hdisj, ← Finset.card_sdiff_add_card_eq_card hFuL]
    ring
  have : (F - 1) * Fu.card ≤ L.card := by
    have h1 := hsum
    rw [Nat.sub_mul, one_mul]
    omega
  exact this.trans hleaves

open scoped Classical in
include hpos₀ hpos₁ hL₀ hL₁ hnd₀ hMM in
/- **Counting full vertices.** -/
theorem full_total (hℓ : 3 ≤ ℓ) {C : ℕ} (hC : ℓ ≤ C) :
    ((2 ^ ℓ - 1) ^ (C / ℓ - 1) - 1) *
      ((CR ℓ M T₀ ×ˢ Vset T₀).filter fun n => InCl ℓ M T₀ n.1 n.2 ∧
        Full ℓ M T₀ T₁ n.1 n.2 C).card ≤ C * (Opairs ℓ M T₀ T₁).card := by
  have hsub : ((CR ℓ M T₀ ×ˢ Vset T₀).filter fun n => InCl ℓ M T₀ n.1 n.2 ∧
      Full ℓ M T₀ T₁ n.1 n.2 C) ⊆ (Finset.range C).biUnion fun r =>
        (CR ℓ M T₀ ×ˢ Vset T₀).filter fun n => InCl ℓ M T₀ n.1 n.2 ∧
          Full ℓ M T₀ T₁ n.1 n.2 C ∧ n.2.length % C = r := by
    intro n hn
    obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.mp hn
    exact Finset.mem_biUnion.mpr ⟨n.2.length % C, Finset.mem_range.mpr (Nat.mod_lt _ (by omega)),
      Finset.mem_filter.mpr ⟨h1, h2, h3, rfl⟩⟩
  refine (Nat.mul_le_mul_left _ ((Finset.card_le_card hsub).trans Finset.card_biUnion_le)).trans ?_
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum fun r _ =>
    full_count ℓ M hpos₀ hpos₁ hL₀ hL₁ hnd₀ hMM hℓ hC r).trans ?_
  simp

end forest

end WantedExt.Biology.KestenStigumMaxLikelihoodWanted
