/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.NeuralNetworks.GraphMessagePassing

/-!
# Stabilization bound for 1-WL color refinement

This file proves the partition-refinement and finite-round stabilization properties of the
exact 1-dimensional Weisfeiler–Leman (1-WL) color refinement `wlColor`, `wlColors`, and
`wlDistinguishesAt` from `GraphMessagePassing.lean`.

At each round `k + 1`, the exact color `wlColor G initial (k + 1) v` is the pair of the
previous color `wlColor G initial k v` and the multiset of neighbor colors at round `k`.
Consequently:

- Color equality is antitone in the round number (each round refines the partition of the
  previous round), and `wlDistinguishesAt` is monotone in the round number.
- Once two consecutive rounds `k` and `k + 1` induce the same color equality relation on a
  graph, every later round `m ≥ k` induces that same equality relation.
- On a finite graph with vertex type `V`, stabilization is reached by round
  `Fintype.card V - 1`.
- Across two finite graphs `G` on `V` and `H` on `W`, if their color multisets agree at
  round `min (Fintype.card V) (Fintype.card W) - 1`, then they agree at every round `k`.
  Equivalently, for every `K ≥ min (Fintype.card V) (Fintype.card W) - 1` (in particular
  `K = Fintype.card V - 1`, `K = Fintype.card V`, or `K = Fintype.card V + Fintype.card W`),
  1-WL distinguishes `G` and `H` at some round if and only if it distinguishes them at
  round `K`.

## Main results

- `wlColor_eq_of_le`: cross-graph monotonicity of exact 1-WL color refinement.
- `wlColors_eq_of_le`: agreement of color multisets propagates to earlier rounds.
- `wlDistinguishesAt_mono`: 1-WL distinguishability is monotone in the round number.
- `wlColor_eq_iff_of_stabilizes`: if rounds `k` and `k + 1` induce the same vertex color
  equality relation on `G`, then every round `m ≥ k` induces that same relation.
- `wlColor_eq_iff_at_card_sub_one`: single-graph 1-WL partition stabilization by round
  `Fintype.card V - 1`.
- `wlColors_eq_of_cross_stabilizes`: if `wlColors` agree at round `k` and cross-graph color
  equality at round `k` implies equality at round `k + 1`, then `wlColors` agree at every
  round.
- `wlColors_eq_of_eq_at_min_card_sub_one`: cross-graph color-multiset stabilization by
  round `min (Fintype.card V) (Fintype.card W) - 1`.
- `exists_wlDistinguishesAt_iff_of_le`: 1-WL distinguishes two finite graphs at some round
  if and only if it distinguishes them at any round
  `K ≥ min (Fintype.card V) (Fintype.card W) - 1`.
-/

@[expose] public section

set_option autoImplicit false

namespace CSLibExt.MachineLearning.NeuralNetworks.GraphMessagePassing

universe u

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {W : Type*} [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj]

/-- Classical equality on exact colors, for counting distinct colors. -/
private noncomputable instance {C : Type u} (k : ℕ) : DecidableEq (WLColor C k) :=
  fun a b => Classical.propDecidable (a = b)

/-- One-step unfolding of `wlColor`: the color at round `k + 1` is the pair of the
color at round `k` and the multiset of neighbor colors at round `k`. -/
private theorem wlColor_succ {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {C : Type u} (initial : V → C) (k : ℕ) (v : V) :
    wlColor G initial (k + 1) v =
      (wlColor G initial k v,
        (G.neighborFinset v).val.map (wlColor G initial k)) := rfl

/-- Equal colors at round `k + 1` project to equal colors at round `k`. -/
private theorem wlColor_eq_of_succ {V W : Type*} [Fintype V] [Fintype W]
    (G : SimpleGraph V) [DecidableRel G.Adj] (H : SimpleGraph W)
    [DecidableRel H.Adj] {C : Type u} (initialG : V → C) (initialH : W → C)
    {k : ℕ} {v : V} {w : W}
    (h : wlColor G initialG (k + 1) v = wlColor H initialH (k + 1) w) :
    wlColor G initialG k v = wlColor H initialH k w := by
  have h2 := congrArg Prod.fst h
  rw [wlColor_succ, wlColor_succ] at h2
  exact h2

/-- Colors at round `k` are the first projections of colors at round `k + 1`. -/
private theorem wlColor_fst_succ {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {C : Type u} (initial : V → C) (k : ℕ) (v : V) :
    wlColor G initial k v = (wlColor G initial (k + 1) v).1 := by
  rw [wlColor_succ]

/-- The color multiset at round `k` is the pointwise first projection of the one at
round `k + 1`. -/
private theorem wlColors_map_fst_succ {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {C : Type u} (initial : V → C) (k : ℕ) :
    wlColors G initial k = (wlColors G initial (k + 1)).map (fun c => c.1) := by
  unfold wlColors
  rw [Multiset.map_map]
  apply Multiset.map_congr rfl
  intro v _
  exact wlColor_fst_succ G initial k v

/-- If `g`-values are determined by `f`-values across two vertex types, then equal
`f`-multisets give equal `g`-multisets. -/
private theorem Multiset.map_eq_of_factor {V W α β : Type*} (fV : V → α)
    (gV : V → β) (fW : W → α) (gW : W → β)
    (hfac : ∀ v w, fV v = fW w → gV v = gW w) (s : Multiset V) (t : Multiset W)
    (h : s.map fV = t.map fW) : s.map gV = t.map gW := by
  classical
  revert h t
  induction s using Multiset.induction_on with
  | empty =>
      intro t h
      have hc := congrArg Multiset.card h
      rw [Multiset.map_zero, Multiset.card_map, Multiset.card_zero] at hc
      have ht : t = 0 := Multiset.card_eq_zero.mp hc.symm
      subst ht
      rw [Multiset.map_zero, Multiset.map_zero]
  | cons a s ih =>
      intro t h
      rw [Multiset.map_cons] at h
      have hmem : fV a ∈ t.map fW := h ▸ Multiset.mem_cons_self _ _
      obtain ⟨b, hbt, hfb⟩ := Multiset.mem_map.mp hmem
      have hcons : b ::ₘ (t.erase b) = t := Multiset.cons_erase hbt
      have hmap : t.map fW = fW b ::ₘ (t.erase b).map fW := by
        conv_lhs => rw [← hcons]
        rw [Multiset.map_cons]
      rw [hmap, ← hfb] at h
      have hstep : s.map fV = (t.erase b).map fW := by
        have hh := congrArg (fun M => M.erase (fW b)) h
        rwa [Multiset.erase_cons_head, Multiset.erase_cons_head] at hh
      have ih' := ih _ hstep
      have hgab : gV a = gW b := hfac a b hfb.symm
      have hmapG : t.map gW = gW b ::ₘ (t.erase b).map gW := by
        conv_lhs => rw [← hcons]
        rw [Multiset.map_cons]
      rw [hmapG, Multiset.map_cons, hgab, ih']

/-- Cross-graph monotonicity of exact 1-WL color refinement: equal exact colors at a later
round `k₂` imply equal exact colors at every earlier round `k₁ ≤ k₂`. -/
theorem wlColor_eq_of_le {C : Type u} (initialG : V → C) (initialH : W → C)
    {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) {v : V} {w : W}
    (h : wlColor G initialG k₂ v = wlColor H initialH k₂ w) :
    wlColor G initialG k₁ v = wlColor H initialH k₁ w := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  clear hk
  revert h
  induction d with
  | zero => intro h; simpa using h
  | succ d ih =>
      intro h
      apply ih
      have e : k₁ + (d + 1) = (k₁ + d) + 1 := by omega
      rw [e] at h
      exact wlColor_eq_of_succ G H initialG initialH h

/-- Agreement of 1-WL color multisets at a later round `k₂` implies agreement at every
earlier round `k₁ ≤ k₂`. -/
theorem wlColors_eq_of_le {C : Type u} (initialG : V → C) (initialH : W → C)
    {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂)
    (h : wlColors G initialG k₂ = wlColors H initialH k₂) :
    wlColors G initialG k₁ = wlColors H initialH k₁ := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  clear hk
  revert h
  induction d with
  | zero => intro h; simpa using h
  | succ d ih =>
      intro h
      apply ih
      have e : k₁ + (d + 1) = (k₁ + d) + 1 := by omega
      rw [e] at h
      have eG := wlColors_map_fst_succ G initialG (k₁ + d)
      have eH := wlColors_map_fst_succ H initialH (k₁ + d)
      rw [eG, eH, h]

/-- 1-WL distinguishability is monotone in the round number: once 1-WL distinguishes two
graphs at round `k₁`, it distinguishes them at every later round `k₂ ≥ k₁`. -/
theorem wlDistinguishesAt_mono {C : Type u} (initialG : V → C) (initialH : W → C)
    {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂)
    (h : wlDistinguishesAt G H initialG initialH k₁) :
    wlDistinguishesAt G H initialG initialH k₂ := by
  intro hcon
  exact h (wlColors_eq_of_le G H initialG initialH hk hcon)

/-- Stabilization persistence on a single graph: if rounds `k` and `k + 1` induce the same
color equality relation on `V`, then every later round `m ≥ k` induces that same equality
relation. -/
theorem wlColor_eq_iff_of_stabilizes {C : Type u} (initial : V → C) {k m : ℕ}
    (hstab : ∀ u v : V, wlColor G initial k u = wlColor G initial k v →
      wlColor G initial (k + 1) u = wlColor G initial (k + 1) v)
    (hm : k ≤ m) (u v : V) :
    wlColor G initial m u = wlColor G initial m v ↔
      wlColor G initial k u = wlColor G initial k v := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
  clear hm
  revert u v
  induction d with
  | zero => intro u v; simp
  | succ d ih =>
      intro u v
      have e : k + (d + 1) = (k + d) + 1 := by omega
      rw [e]
      constructor
      · intro hstep
        have hkd := wlColor_eq_of_succ G G initial initial hstep
        exact (ih u v).mp hkd
      · intro hk0
        have hkd : wlColor G initial (k + d) u = wlColor G initial (k + d) v :=
          (ih u v).mpr hk0
        have hkk : wlColor G initial k u = wlColor G initial k v :=
          wlColor_eq_of_le G G initial initial (Nat.le_add_right k d) hkd
        have hk1 := hstab u v hkk
        have hnb : (G.neighborFinset u).val.map (wlColor G initial k) =
            (G.neighborFinset v).val.map (wlColor G initial k) := by
          have h2 := congrArg (fun c => c.2) hk1
          rwa [wlColor_succ, wlColor_succ] at h2
        have hfacD : ∀ x y : V, wlColor G initial k x = wlColor G initial k y →
            wlColor G initial (k + d) x = wlColor G initial (k + d) y :=
          fun x y hxy => (ih x y).mpr hxy
        have hnbD := Multiset.map_eq_of_factor (wlColor G initial k)
          (wlColor G initial (k + d)) (wlColor G initial k)
          (wlColor G initial (k + d)) hfacD _ _ hnb
        have eU := wlColor_succ G initial (k + d) u
        have eV := wlColor_succ G initial (k + d) v
        rw [eU, eV, hkd, hnbD]

/-- A surjection between finite types of equal cardinality is injective. -/
private theorem Function.Injective.of_surjective_of_card_eq {α β : Type*}
    [Fintype α] [Fintype β] {f : α → β} (hsurj : Function.Surjective f)
    (hcard : Fintype.card α = Fintype.card β) : Function.Injective f := by
  have e := Fintype.equivOfCardEq hcard.symm
  have hsurj' : Function.Surjective (⇑e ∘ f) := e.surjective.comp hsurj
  have hinj' : Function.Injective (⇑e ∘ f) :=
    Finite.injective_iff_surjective.mpr hsurj'
  intro a b hab
  exact hinj' (congrArg ⇑e hab)

/-- Colors at round `k` are the first projections of colors at round `k + 1`, as
finsets. -/
private theorem image_fst_eq {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {C : Type u} (initial : V → C) (k : ℕ) :
    Finset.univ.image (wlColor G initial k) =
      (Finset.univ.image (wlColor G initial (k + 1))).image (fun c => c.1) := by
  classical
  rw [Finset.image_image]
  apply Finset.image_congr
  intro v _
  exact wlColor_fst_succ G initial k v

/-- The number of distinct colors is monotone in the round number. -/
private theorem image_card_mono {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {C : Type u} (initial : V → C) (k : ℕ) :
    (Finset.univ.image (wlColor G initial k)).card ≤
      (Finset.univ.image (wlColor G initial (k + 1))).card := by
  classical
  rw [image_fst_eq G initial k]
  exact Finset.card_image_le

/-- If two consecutive rounds have the same number of distinct colors, the color
equality relation does not refine. -/
private theorem stabilized_of_image_card_eq {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {C : Type u} (initial : V → C)
    (k : ℕ)
    (h : (Finset.univ.image (wlColor G initial k)).card =
      (Finset.univ.image (wlColor G initial (k + 1))).card) :
    ∀ u v : V, wlColor G initial k u = wlColor G initial k v →
      wlColor G initial (k + 1) u = wlColor G initial (k + 1) v := by
  classical
  have hmem : ∀ c : ↥(Finset.univ.image (wlColor G initial (k + 1))), (c.val).1 ∈
      Finset.univ.image (wlColor G initial k) := by
    intro c
    obtain ⟨v, _, hvv⟩ := Finset.mem_image.mp c.property
    have e1 := wlColor_fst_succ G initial k v
    rw [← hvv, ← e1]
    exact Finset.mem_image.mpr ⟨v, Finset.mem_univ v, rfl⟩
  have hsurj : Function.Surjective
      (fun c : ↥(Finset.univ.image (wlColor G initial (k + 1))) =>
        (⟨(c.val).1, hmem c⟩ :
          ↥(Finset.univ.image (wlColor G initial k)))) := by
    intro t
    obtain ⟨v, _, hvv⟩ := Finset.mem_image.mp t.property
    refine ⟨⟨wlColor G initial (k + 1) v, ?_⟩, ?_⟩
    · exact Finset.mem_image.mpr ⟨v, Finset.mem_univ v, rfl⟩
    · apply Subtype.ext
      change (wlColor G initial (k + 1) v).1 = t.val
      have e1 := wlColor_fst_succ G initial k v
      rw [← e1]
      exact hvv
  have hcard : Fintype.card ↥(Finset.univ.image (wlColor G initial (k + 1))) =
      Fintype.card ↥(Finset.univ.image (wlColor G initial k)) := by
    rw [Fintype.card_coe, Fintype.card_coe, h]
  have hinj := Function.Injective.of_surjective_of_card_eq hsurj hcard
  intro u v huv
  have hsu : wlColor G initial (k + 1) u ∈
      Finset.univ.image (wlColor G initial (k + 1)) :=
    Finset.mem_image.mpr ⟨u, Finset.mem_univ u, rfl⟩
  have hsv : wlColor G initial (k + 1) v ∈
      Finset.univ.image (wlColor G initial (k + 1)) :=
    Finset.mem_image.mpr ⟨v, Finset.mem_univ v, rfl⟩
  have h_eq : (⟨wlColor G initial (k + 1) u, hsu⟩ :
        ↥(Finset.univ.image (wlColor G initial (k + 1)))) =
      ⟨wlColor G initial (k + 1) v, hsv⟩ := by
    apply hinj
    apply Subtype.ext
    change (wlColor G initial (k + 1) u).1 = (wlColor G initial (k + 1) v).1
    have eU := wlColor_fst_succ G initial k u
    have eV := wlColor_fst_succ G initial k v
    rw [← eU, ← eV]
    exact huv
  exact congrArg Subtype.val h_eq

/-- On a finite graph, color refinement stabilizes at some round `k ≤ card - 1`. -/
private theorem exists_stabilized_le_card_sub_one {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {C : Type u} (initial : V → C) :
    ∃ k ≤ Fintype.card V - 1, ∀ u v : V, wlColor G initial k u =
        wlColor G initial k v →
      wlColor G initial (k + 1) u = wlColor G initial (k + 1) v := by
  classical
  rcases eq_or_ne (Fintype.card V) 0 with hN0 | hN0
  · have hI : IsEmpty V := Fintype.card_eq_zero_iff.mp hN0
    exact ⟨0, Nat.zero_le _, fun u _ _ => (hI.false u).elim⟩
  · have hNpos : 0 < Fintype.card V := Nat.pos_of_ne_zero hN0
    suffices hex : ∃ k < Fintype.card V,
        (Finset.univ.image (wlColor G initial k)).card =
          (Finset.univ.image (wlColor G initial (k + 1))).card by
      obtain ⟨k, hkN, hkeq⟩ := hex
      exact ⟨k, Nat.le_pred_of_lt hkN,
        stabilized_of_image_card_eq G initial k hkeq⟩
    by_contra hcon
    have hne : ∀ k < Fintype.card V,
        (Finset.univ.image (wlColor G initial k)).card ≠
          (Finset.univ.image (wlColor G initial (k + 1))).card := by
      intro k hk heq
      exact hcon ⟨k, hk, heq⟩
    have hlt : ∀ k < Fintype.card V,
        (Finset.univ.image (wlColor G initial k)).card <
          (Finset.univ.image (wlColor G initial (k + 1))).card := by
      intro k hk
      have hle := image_card_mono G initial k
      have hne' := hne k hk
      omega
    have hgrowth : ∀ j, j ≤ Fintype.card V →
        (Finset.univ.image (wlColor G initial 0)).card + j ≤
          (Finset.univ.image (wlColor G initial j)).card := by
      intro j
      induction j with
      | zero => intro _; simp
      | succ j ih =>
          intro hj
          have hj' : j ≤ Fintype.card V := by omega
          have hstep : (Finset.univ.image (wlColor G initial j)).card <
              (Finset.univ.image (wlColor G initial (j + 1))).card :=
            hlt j (by omega)
          have ih' := ih hj'
          omega
    have hN := hgrowth (Fintype.card V) le_rfl
    have hle := Finset.card_image_le (s := (Finset.univ : Finset V))
      (f := wlColor G initial (Fintype.card V))
    rw [Finset.card_univ] at hle
    have hne : (Finset.univ.image (wlColor G initial 0)).Nonempty := by
      rw [Finset.image_nonempty, Finset.univ_nonempty_iff]
      exact Fintype.card_pos_iff.mp hNpos
    have hpos : 0 < (Finset.univ.image (wlColor G initial 0)).card :=
      Finset.card_pos.mpr hne
    omega

/-- Single-graph 1-WL stabilization bound: on a finite graph with vertex type `V`, exact 1-WL
color refinement stabilizes by round `Fintype.card V - 1`, so every later round `m` induces
the same vertex color equality relation. -/
theorem wlColor_eq_iff_at_card_sub_one {C : Type u} (initial : V → C) {m : ℕ}
    (hm : Fintype.card V - 1 ≤ m) (u v : V) :
    wlColor G initial m u = wlColor G initial m v ↔
      wlColor G initial (Fintype.card V - 1) u = wlColor G initial (Fintype.card V - 1) v := by
  obtain ⟨k, hkN, hstab⟩ := exists_stabilized_le_card_sub_one G initial
  have hm' : k ≤ m := le_trans hkN hm
  have h1 := wlColor_eq_iff_of_stabilizes G initial hstab hm' u v
  have h2 := wlColor_eq_iff_of_stabilizes G initial hstab hkN u v
  exact h1.trans h2.symm

/-- Upward propagation of cross-graph agreement from a stabilized round: agreement at
round `k` plus cross-graph stabilization at `k` gives agreement at every later round
together with cross-graph stabilization at every later round. -/
private theorem wlColors_eq_upward_of_cross_stabilizes {V W : Type*}
    [Fintype V] [Fintype W] (G : SimpleGraph V) [DecidableRel G.Adj]
    (H : SimpleGraph W) [DecidableRel H.Adj] {C : Type u} (initialG : V → C)
    (initialH : W → C) {k : ℕ}
    (hcol : wlColors G initialG k = wlColors H initialH k)
    (hstab : ∀ (v : V) (w : W), wlColor G initialG k v = wlColor H initialH k w →
      wlColor G initialG (k + 1) v = wlColor H initialH (k + 1) w) :
    ∀ d, wlColors G initialG (k + d) = wlColors H initialH (k + d) ∧
      (∀ (v : V) (w : W), wlColor G initialG (k + d) v =
        wlColor H initialH (k + d) w →
        wlColor G initialG (k + d + 1) v = wlColor H initialH (k + d + 1) w) := by
  intro d
  induction d with
  | zero =>
      refine ⟨?_, ?_⟩
      · simpa using hcol
      · simpa using hstab
  | succ d ih =>
      obtain ⟨hPd, hQd⟩ := ih
      have hP : wlColors G initialG (k + (d + 1)) =
          wlColors H initialH (k + (d + 1)) := by
        have e : k + (d + 1) = (k + d) + 1 := by omega
        rw [e]
        unfold wlColors at hPd ⊢
        exact Multiset.map_eq_of_factor _ _ _ _ hQd _ _ hPd
      have hQ : ∀ (v : V) (w : W), wlColor G initialG (k + (d + 1)) v =
          wlColor H initialH (k + (d + 1)) w →
          wlColor G initialG (k + (d + 1) + 1) v =
            wlColor H initialH (k + (d + 1) + 1) w := by
        intro v w hvw
        have e : k + (d + 1) = (k + d) + 1 := by omega
        rw [e] at hvw
        have hnb : (G.neighborFinset v).val.map (wlColor G initialG (k + d)) =
            (H.neighborFinset w).val.map (wlColor H initialH (k + d)) := by
          have h2 := congrArg (fun c => c.2) hvw
          rwa [wlColor_succ, wlColor_succ] at h2
        have hnbS := Multiset.map_eq_of_factor (wlColor G initialG (k + d))
          (wlColor G initialG ((k + d) + 1)) (wlColor H initialH (k + d))
          (wlColor H initialH ((k + d) + 1)) hQd _ _ hnb
        have e2 : k + (d + 1) + 1 = ((k + d) + 1) + 1 := by omega
        rw [e2]
        have eV := wlColor_succ G initialG ((k + d) + 1) v
        have eW := wlColor_succ H initialH ((k + d) + 1) w
        rw [eV, eW, hvw, hnbS]
      exact ⟨hP, hQ⟩

/-- Cross-graph stabilization persistence: if `G` and `H` have the same 1-WL color multiset
at round `k` and cross-graph color equality at round `k` implies equality at round `k + 1`,
then `G` and `H` have the same 1-WL color multiset at every round `m`. -/
theorem wlColors_eq_of_cross_stabilizes {C : Type u}
    (initialG : V → C) (initialH : W → C) {k : ℕ}
    (hcol : wlColors G initialG k = wlColors H initialH k)
    (hstab : ∀ (v : V) (w : W), wlColor G initialG k v = wlColor H initialH k w →
      wlColor G initialG (k + 1) v = wlColor H initialH (k + 1) w)
    (m : ℕ) :
    wlColors G initialG m = wlColors H initialH m := by
  rcases le_total m k with hm | hm
  · exact wlColors_eq_of_le G H initialG initialH hm hcol
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
    exact (wlColors_eq_upward_of_cross_stabilizes G H initialG initialH hcol
      hstab d).1

/-- The color multiset has one entry per vertex. -/
private theorem wlColors_card {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {C : Type u} (initial : V → C) (k : ℕ) :
    (wlColors G initial k).card = Fintype.card V := by
  unfold wlColors
  rw [Multiset.card_map]
  exact Finset.card_univ

/-- The joint number of distinct colors across two graphs is monotone in the round. -/
private theorem joint_card_mono {V W : Type*} [Fintype V] [Fintype W]
    (G : SimpleGraph V) [DecidableRel G.Adj] (H : SimpleGraph W)
    [DecidableRel H.Adj] {C : Type u} (initialG : V → C) (initialH : W → C)
    (k : ℕ) :
    ((Finset.univ.image (wlColor G initialG k)) ∪
      (Finset.univ.image (wlColor H initialH k))).card ≤
      (((Finset.univ.image (wlColor G initialG (k + 1))) ∪
        (Finset.univ.image (wlColor H initialH (k + 1)))).card) := by
  classical
  rw [image_fst_eq G initialG k, image_fst_eq H initialH k, ← Finset.image_union]
  exact Finset.card_image_le

/-- If the joint color count is stable across two consecutive rounds, cross-graph color
equality does not refine. -/
private theorem cross_stabilized_of_joint_card_eq {V W : Type*} [Fintype V]
    [Fintype W] (G : SimpleGraph V) [DecidableRel G.Adj] (H : SimpleGraph W)
    [DecidableRel H.Adj] {C : Type u} (initialG : V → C) (initialH : W → C)
    (k : ℕ)
    (h : ((Finset.univ.image (wlColor G initialG k)) ∪
      (Finset.univ.image (wlColor H initialH k))).card =
      (((Finset.univ.image (wlColor G initialG (k + 1))) ∪
        (Finset.univ.image (wlColor H initialH (k + 1)))).card)) :
    ∀ (v : V) (w : W), wlColor G initialG k v = wlColor H initialH k w →
      wlColor G initialG (k + 1) v = wlColor H initialH (k + 1) w := by
  classical
  set SU := ((Finset.univ.image (wlColor G initialG (k + 1))) ∪
    (Finset.univ.image (wlColor H initialH (k + 1))))
  set TU := ((Finset.univ.image (wlColor G initialG k)) ∪
    (Finset.univ.image (wlColor H initialH k)))
  have hmem : ∀ c : ↥SU, (c.val).1 ∈ TU := by
    intro c
    have hcprop : c.val ∈ ((Finset.univ.image (wlColor G initialG (k + 1))) ∪
      (Finset.univ.image (wlColor H initialH (k + 1)))) := c.property
    rcases Finset.mem_union.mp hcprop with hc | hc
    · obtain ⟨v, _, hvv⟩ := Finset.mem_image.mp hc
      have e1 := wlColor_fst_succ G initialG k v
      rw [← hvv, ← e1]
      change wlColor G initialG k v ∈ ((Finset.univ.image (wlColor G initialG k)) ∪
        (Finset.univ.image (wlColor H initialH k)))
      exact Finset.mem_union.mpr (Or.inl
        (Finset.mem_image.mpr ⟨v, Finset.mem_univ v, rfl⟩))
    · obtain ⟨w, _, hww⟩ := Finset.mem_image.mp hc
      have e1 := wlColor_fst_succ H initialH k w
      rw [← hww, ← e1]
      change wlColor H initialH k w ∈ ((Finset.univ.image (wlColor G initialG k)) ∪
        (Finset.univ.image (wlColor H initialH k)))
      exact Finset.mem_union.mpr (Or.inr
        (Finset.mem_image.mpr ⟨w, Finset.mem_univ w, rfl⟩))
  have hsurj : Function.Surjective
      (fun c : ↥SU => (⟨(c.val).1, hmem c⟩ : ↥TU)) := by
    intro t
    have htprop : t.val ∈ ((Finset.univ.image (wlColor G initialG k)) ∪
      (Finset.univ.image (wlColor H initialH k))) := t.property
    rcases Finset.mem_union.mp htprop with ht | ht
    · obtain ⟨v, _, hvv⟩ := Finset.mem_image.mp ht
      refine ⟨⟨wlColor G initialG (k + 1) v, ?_⟩, ?_⟩
      · change wlColor G initialG (k + 1) v ∈
          ((Finset.univ.image (wlColor G initialG (k + 1))) ∪
          (Finset.univ.image (wlColor H initialH (k + 1))))
        exact Finset.mem_union.mpr (Or.inl
          (Finset.mem_image.mpr ⟨v, Finset.mem_univ v, rfl⟩))
      · apply Subtype.ext
        change (wlColor G initialG (k + 1) v).1 = t.val
        have e1 := wlColor_fst_succ G initialG k v
        rw [← e1]
        exact hvv
    · obtain ⟨w, _, hww⟩ := Finset.mem_image.mp ht
      refine ⟨⟨wlColor H initialH (k + 1) w, ?_⟩, ?_⟩
      · change wlColor H initialH (k + 1) w ∈
          ((Finset.univ.image (wlColor G initialG (k + 1))) ∪
          (Finset.univ.image (wlColor H initialH (k + 1))))
        exact Finset.mem_union.mpr (Or.inr
          (Finset.mem_image.mpr ⟨w, Finset.mem_univ w, rfl⟩))
      · apply Subtype.ext
        change (wlColor H initialH (k + 1) w).1 = t.val
        have e1 := wlColor_fst_succ H initialH k w
        rw [← e1]
        exact hww
  have hcard : Fintype.card ↥SU = Fintype.card ↥TU := by
    rw [Fintype.card_coe, Fintype.card_coe, h]
  have hinj := Function.Injective.of_surjective_of_card_eq hsurj hcard
  intro v w hvw
  have hsv : wlColor G initialG (k + 1) v ∈ SU := by
    change wlColor G initialG (k + 1) v ∈
      ((Finset.univ.image (wlColor G initialG (k + 1))) ∪
      (Finset.univ.image (wlColor H initialH (k + 1))))
    exact Finset.mem_union.mpr (Or.inl
      (Finset.mem_image.mpr ⟨v, Finset.mem_univ v, rfl⟩))
  have hsw : wlColor H initialH (k + 1) w ∈ SU := by
    change wlColor H initialH (k + 1) w ∈
      ((Finset.univ.image (wlColor G initialG (k + 1))) ∪
      (Finset.univ.image (wlColor H initialH (k + 1))))
    exact Finset.mem_union.mpr (Or.inr
      (Finset.mem_image.mpr ⟨w, Finset.mem_univ w, rfl⟩))
  have h_eq : (⟨wlColor G initialG (k + 1) v, hsv⟩ : ↥SU) =
      ⟨wlColor H initialH (k + 1) w, hsw⟩ := by
    apply hinj
    apply Subtype.ext
    change (wlColor G initialG (k + 1) v).1 = (wlColor H initialH (k + 1) w).1
    have eV := wlColor_fst_succ G initialG k v
    have eW := wlColor_fst_succ H initialH k w
    rw [← eV, ← eW]
    exact hvw
  exact congrArg Subtype.val h_eq

/-- A map whose image has full cardinality is injective. -/
private theorem Function.Injective.of_image_card_eq {V C : Type*} [Fintype V]
    [DecidableEq C] (f : V → C)
    (h : (Finset.univ.image f).card = Fintype.card V) : Function.Injective f := by
  have hsurj : Function.Surjective
      (fun v : V => (⟨f v, Finset.mem_image.mpr ⟨v, Finset.mem_univ v, rfl⟩⟩ :
        ↥(Finset.univ.image f))) := by
    intro t
    obtain ⟨v, _, hvv⟩ := Finset.mem_image.mp t.property
    exact ⟨v, Subtype.ext hvv⟩
  have hcard : Fintype.card V = Fintype.card ↥(Finset.univ.image f) := by
    rw [Fintype.card_coe, h]
  have hinj := Function.Injective.of_surjective_of_card_eq hsurj hcard
  intro a b hab
  exact hinj (Subtype.ext hab)

/-- If a map on `N ≥ 2` vertices has exactly `N - 1` distinct values, there is a unique
colliding pair. -/
private theorem exists_unique_collision_pair {V C : Type*} [Fintype V]
    [DecidableEq C] (f : V → C) (N : ℕ)
    (hN : Fintype.card V = N) (h2 : 2 ≤ N)
    (himg : (Finset.univ.image f).card = N - 1) :
    ∃ p q, p ≠ q ∧ f p = f q ∧ ∀ y₁ y₂, f y₁ = f y₂ →
      y₁ = y₂ ∨ (y₁ = p ∧ y₂ = q) ∨ (y₁ = q ∧ y₂ = p) := by
  classical
  have hlt : (Finset.univ.image f).card < (Finset.univ : Finset V).card := by
    rw [himg, Finset.card_univ, hN]
    omega
  have hmaps : Set.MapsTo f ↑(Finset.univ : Finset V)
      ↑(Finset.univ.image f) := by
    intro x _
    rw [Finset.mem_coe]
    exact Finset.mem_image.mpr ⟨x, Finset.mem_univ x, rfl⟩
  obtain ⟨p, _, q, _, hpq, hfpq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hlt hmaps
  have key : ∀ a : V, a ≠ p → a ≠ q → f a = f p → False := by
    intro a hap haq hfa
    have hq : q ∈ (Finset.univ : Finset V) := Finset.mem_univ q
    have ha : a ∈ (Finset.univ.erase q) :=
      Finset.mem_erase.mpr ⟨haq, Finset.mem_univ a⟩
    have hs : ((Finset.univ.erase q).erase a).card = N - 2 := by
      rw [Finset.card_erase_of_mem ha, Finset.card_erase_of_mem hq,
        Finset.card_univ, hN]
      omega
    have hp : p ∈ ((Finset.univ.erase q).erase a) := Finset.mem_erase.mpr
      ⟨fun h => hap h.symm, Finset.mem_erase.mpr ⟨hpq, Finset.mem_univ p⟩⟩
    have hsub : Finset.univ.image f ⊆
        (((Finset.univ.erase q).erase a).image f) := by
      intro c hc
      obtain ⟨x, _, hxc⟩ := Finset.mem_image.mp hc
      by_cases hxq : x = q
      · subst hxq
        exact Finset.mem_image.mpr ⟨p, hp, hfpq.trans hxc⟩
      · by_cases hxa : x = a
        · subst hxa
          exact Finset.mem_image.mpr ⟨p, hp, hfa.symm.trans hxc⟩
        · have hx : x ∈ ((Finset.univ.erase q).erase a) :=
            Finset.mem_erase.mpr
              ⟨hxa, Finset.mem_erase.mpr ⟨hxq, Finset.mem_univ x⟩⟩
          exact Finset.mem_image.mpr ⟨x, hx, hxc⟩
    have hle : (Finset.univ.image f).card ≤
        ((((Finset.univ.erase q).erase a).image f)).card :=
      Finset.card_le_card hsub
    have hle2 : ((((Finset.univ.erase q).erase a).image f)).card ≤
        (((Finset.univ.erase q).erase a)).card := Finset.card_image_le
    omega
  refine ⟨p, q, hpq, hfpq, ?_⟩
  intro y₁ y₂ hy
  by_cases hy12 : y₁ = y₂
  · exact Or.inl hy12
  · by_cases hcase : (y₁ = p ∧ y₂ = q) ∨ (y₁ = q ∧ y₂ = p)
    · exact Or.inr hcase
    · exfalso
      by_cases hdisj : y₁ ≠ p ∧ y₁ ≠ q ∧ y₂ ≠ p ∧ y₂ ≠ q
      · obtain ⟨_, h1q, h2p, h2q⟩ := hdisj
        have hq : q ∈ (Finset.univ : Finset V) := Finset.mem_univ q
        have hy₂ : y₂ ∈ (Finset.univ.erase q) :=
          Finset.mem_erase.mpr ⟨h2q, Finset.mem_univ y₂⟩
        have hs : ((Finset.univ.erase q).erase y₂).card = N - 2 := by
          rw [Finset.card_erase_of_mem hy₂, Finset.card_erase_of_mem hq,
            Finset.card_univ, hN]
          omega
        have hp : p ∈ ((Finset.univ.erase q).erase y₂) :=
          Finset.mem_erase.mpr
            ⟨fun h => h2p h.symm,
              Finset.mem_erase.mpr ⟨hpq, Finset.mem_univ p⟩⟩
        have hy₁ : y₁ ∈ ((Finset.univ.erase q).erase y₂) :=
          Finset.mem_erase.mpr
            ⟨hy12, Finset.mem_erase.mpr ⟨h1q, Finset.mem_univ y₁⟩⟩
        have hsub : Finset.univ.image f ⊆
            (((Finset.univ.erase q).erase y₂).image f) := by
          intro c hc
          obtain ⟨x, _, hxc⟩ := Finset.mem_image.mp hc
          by_cases hxq : x = q
          · subst hxq
            exact Finset.mem_image.mpr ⟨p, hp, hfpq.trans hxc⟩
          · by_cases hxy : x = y₂
            · subst hxy
              exact Finset.mem_image.mpr ⟨y₁, hy₁, hy.trans hxc⟩
            · have hx : x ∈ ((Finset.univ.erase q).erase y₂) :=
                Finset.mem_erase.mpr
                  ⟨hxy, Finset.mem_erase.mpr ⟨hxq, Finset.mem_univ x⟩⟩
              exact Finset.mem_image.mpr ⟨x, hx, hxc⟩
        have hle : (Finset.univ.image f).card ≤
            ((((Finset.univ.erase q).erase y₂).image f)).card :=
          Finset.card_le_card hsub
        have hle2 : ((((Finset.univ.erase q).erase y₂).image f)).card ≤
            (((Finset.univ.erase q).erase y₂)).card := Finset.card_image_le
        omega
      · have hover : y₁ = p ∨ y₁ = q ∨ y₂ = p ∨ y₂ = q := by
          by_contra hc
          push Not at hc
          exact hdisj ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2⟩
        rcases hover with hy1p | hy1q | hy2p | hy2q
        · have h2p : y₂ ≠ p := fun h => hy12 (hy1p.trans h.symm)
          have h2q : y₂ ≠ q := fun h => hcase (Or.inl ⟨hy1p, h⟩)
          have hfa : f y₂ = f p := by
            rw [← hy1p]
            exact hy.symm
          exact key y₂ h2p h2q hfa
        · have h2q : y₂ ≠ q := fun h => hy12 (hy1q.trans h.symm)
          have h2p : y₂ ≠ p := fun h => hcase (Or.inr ⟨hy1q, h⟩)
          have hfa : f y₂ = f p := by
            have hqq : f y₂ = f q := by
              rw [← hy1q]
              exact hy.symm
            exact hqq.trans hfpq.symm
          exact key y₂ h2p h2q hfa
        · have h1p : y₁ ≠ p := fun h => hy12 (h.trans hy2p.symm)
          have h1q : y₁ ≠ q := fun h => hcase (Or.inr ⟨h, hy2p⟩)
          have hfa : f y₁ = f p := hy.trans (congrArg f hy2p)
          exact key y₁ h1p h1q hfa
        · have h1q : y₁ ≠ q := fun h => hy12 (h.trans hy2q.symm)
          have h1p : y₁ ≠ p := fun h => hcase (Or.inl ⟨h, hy2q⟩)
          have hfa : f y₁ = f p := hy.trans (congrArg f hy2q |>.trans hfpq.symm)
          exact key y₁ h1p h1q hfa

/-- A color-preserving bijection gives equal color multisets. -/
private theorem wlColors_eq_of_equiv_preserving {V W : Type*} [Fintype V]
    [Fintype W] (G : SimpleGraph V) [DecidableRel G.Adj] (H : SimpleGraph W)
    [DecidableRel H.Adj] {C : Type u} (initialG : V → C) (initialH : W → C)
    (j : ℕ) (φ : V ≃ W)
    (hφ : ∀ v, wlColor H initialH j (φ v) = wlColor G initialG j v) :
    wlColors G initialG j = wlColors H initialH j := by
  unfold wlColors
  conv_rhs => rw [← Finset.map_univ_equiv φ]
  rw [Finset.map_val, Multiset.map_map]
  apply Multiset.map_congr rfl
  intro v _
  exact (hφ v).symm

/-- Equal color multisets give equal color images. -/
private theorem image_eq_of_wlColors_eq {V W : Type*} [Fintype V] [Fintype W]
    (G : SimpleGraph V) [DecidableRel G.Adj] (H : SimpleGraph W)
    [DecidableRel H.Adj] {C : Type u} (initialG : V → C) (initialH : W → C)
    (j : ℕ) (h : wlColors G initialG j = wlColors H initialH j) :
    Finset.univ.image (wlColor G initialG j) =
      Finset.univ.image (wlColor H initialH j) := by
  classical
  have hT := congrArg Multiset.toFinset h
  unfold wlColors at hT
  rw [← Finset.image_toFinset, ← Finset.image_toFinset,
    Finset.val_toFinset, Finset.val_toFinset] at hT
  exact hT

/-- Cross-graph 1-WL stabilization bound: if two finite colored graphs `G` and `H` have the
same 1-WL color multiset at round `min (Fintype.card V) (Fintype.card W) - 1`, then they
have the same 1-WL color multiset at every round `k`. -/
theorem wlColors_eq_of_eq_at_min_card_sub_one {C : Type u}
    (initialG : V → C) (initialH : W → C)
    (h : wlColors G initialG (min (Fintype.card V) (Fintype.card W) - 1) =
      wlColors H initialH (min (Fintype.card V) (Fintype.card W) - 1))
    (k : ℕ) :
    wlColors G initialG k = wlColors H initialH k := by
  classical
  have hcard : Fintype.card V = Fintype.card W := by
    have hc := congrArg Multiset.card h
    rw [wlColors_card, wlColors_card] at hc
    exact hc
  have hmin : min (Fintype.card V) (Fintype.card W) = Fintype.card V := by
    rw [hcard, min_self]
  rw [hmin] at h
  rcases eq_or_ne (Fintype.card V) 0 with hV0 | hV0
  · have hW0 : Fintype.card W = 0 := by omega
    have hIV : IsEmpty V := Fintype.card_eq_zero_iff.mp hV0
    have hIW : IsEmpty W := Fintype.card_eq_zero_iff.mp hW0
    have eV : (Finset.univ : Finset V) = ∅ := @Finset.univ_eq_empty V _ hIV
    have eW : (Finset.univ : Finset W) = ∅ := @Finset.univ_eq_empty W _ hIW
    unfold wlColors
    rw [eV, eW]
    simp
  · by_cases hex : ∃ j < Fintype.card V - 1,
      (((Finset.univ.image (wlColor G initialG j)) ∪
        (Finset.univ.image (wlColor H initialH j))).card =
        (((Finset.univ.image (wlColor G initialG (j + 1))) ∪
          (Finset.univ.image (wlColor H initialH (j + 1)))).card))
    · obtain ⟨j, hjK, hjeq⟩ := hex
      have hstab :=
        cross_stabilized_of_joint_card_eq G H initialG initialH j hjeq
      have hagree :=
        wlColors_eq_of_le G H initialG initialH (le_of_lt hjK) h
      exact wlColors_eq_of_cross_stabilizes G H initialG initialH hagree hstab k
    · -- strict chain: the joint color count strictly increases below `K₀`
      have hlt : ∀ j < Fintype.card V - 1,
          (((Finset.univ.image (wlColor G initialG j)) ∪
            (Finset.univ.image (wlColor H initialH j))).card <
            (((Finset.univ.image (wlColor G initialG (j + 1))) ∪
              (Finset.univ.image (wlColor H initialH (j + 1)))).card)) := by
        intro j hj
        have hle := joint_card_mono G H initialG initialH j
        have hne : (((Finset.univ.image (wlColor G initialG j)) ∪
            (Finset.univ.image (wlColor H initialH j))).card ≠
            (((Finset.univ.image (wlColor G initialG (j + 1))) ∪
              (Finset.univ.image (wlColor H initialH (j + 1)))).card)) :=
          fun heq => hex ⟨j, hj, heq⟩
        omega
      have hgrowth : ∀ j, j ≤ Fintype.card V - 1 →
          (((Finset.univ.image (wlColor G initialG 0)) ∪
            (Finset.univ.image (wlColor H initialH 0))).card + j ≤
            (((Finset.univ.image (wlColor G initialG j)) ∪
              (Finset.univ.image (wlColor H initialH j))).card)) := by
        intro j
        induction j with
        | zero => intro _; simp
        | succ j ih =>
            intro hj
            have ih' := ih (by omega)
            have hstep := hlt j (by omega)
            omega
      have hGne : (Finset.univ.image (wlColor G initialG 0)).Nonempty := by
        rw [Finset.image_nonempty, Finset.univ_nonempty_iff]
        exact Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero hV0)
      have h0pos : 0 < (((Finset.univ.image (wlColor G initialG 0)) ∪
          (Finset.univ.image (wlColor H initialH 0))).card) := by
        have hUne : ((((Finset.univ.image (wlColor G initialG 0)) ∪
            (Finset.univ.image (wlColor H initialH 0))))).Nonempty := by
          obtain ⟨x, hx⟩ := hGne
          exact ⟨x, Finset.mem_union.mpr (Or.inl hx)⟩
        exact Finset.card_pos.mpr hUne
      have himgK :=
        image_eq_of_wlColors_eq G H initialG initialH (Fintype.card V - 1) h
      have hJK : ((Finset.univ.image
            (wlColor G initialG (Fintype.card V - 1))) ∪
          (Finset.univ.image
            (wlColor H initialH (Fintype.card V - 1)))).card =
          Fintype.card V := by
        have hU : ((Finset.univ.image
              (wlColor G initialG (Fintype.card V - 1))) ∪
            (Finset.univ.image
              (wlColor H initialH (Fintype.card V - 1)))) =
            Finset.univ.image (wlColor G initialG (Fintype.card V - 1)) := by
          rw [← himgK, Finset.union_idempotent]
        have hUc := congrArg Finset.card hU
        have hge := hgrowth (Fintype.card V - 1) le_rfl
        have hle := Finset.card_image_le (s := (Finset.univ : Finset V))
          (f := wlColor G initialG (Fintype.card V - 1))
        rw [Finset.card_univ] at hle
        omega
      have hU : ((Finset.univ.image
            (wlColor G initialG (Fintype.card V - 1))) ∪
          (Finset.univ.image
            (wlColor H initialH (Fintype.card V - 1)))) =
          Finset.univ.image (wlColor G initialG (Fintype.card V - 1)) := by
        rw [← himgK, Finset.union_idempotent]
      have hcardV : (Finset.univ.image
          (wlColor G initialG (Fintype.card V - 1))).card =
          Fintype.card V := by
        have hUc := congrArg Finset.card hU
        omega
      have hcardW : (Finset.univ.image
          (wlColor H initialH (Fintype.card V - 1))).card =
          Fintype.card W := by
        rw [← himgK, hcardV, hcard]
      have hinjV : Function.Injective
          (wlColor G initialG (Fintype.card V - 1)) :=
        Function.Injective.of_image_card_eq _ hcardV
      have hinjW : Function.Injective
          (wlColor H initialH (Fintype.card V - 1)) :=
        Function.Injective.of_image_card_eq _ hcardW
      have hexW : ∀ v : V, ∃ w : W,
          wlColor H initialH (Fintype.card V - 1) w =
            wlColor G initialG (Fintype.card V - 1) v := by
        intro v
        have hmem : wlColor G initialG (Fintype.card V - 1) v ∈
            Finset.univ.image (wlColor H initialH (Fintype.card V - 1)) := by
          rw [← himgK]
          exact Finset.mem_image.mpr ⟨v, Finset.mem_univ v, rfl⟩
        obtain ⟨w, _, hww⟩ := Finset.mem_image.mp hmem
        exact ⟨w, hww⟩
      choose φ hφK using hexW
      have hφinj : Function.Injective φ := by
        intro v₁ v₂ hvv
        apply hinjV
        have e1 := hφK v₁
        have e2 := hφK v₂
        rw [hvv] at e1
        exact e1.symm.trans e2
      have hφsurj : Function.Surjective φ := by
        intro w
        have hmem : wlColor H initialH (Fintype.card V - 1) w ∈
            Finset.univ.image (wlColor G initialG (Fintype.card V - 1)) := by
          rw [himgK]
          exact Finset.mem_image.mpr ⟨w, Finset.mem_univ w, rfl⟩
        obtain ⟨v, _, hvv⟩ := Finset.mem_image.mp hmem
        exact ⟨v, hinjW (by rw [hφK v, hvv])⟩
      let φe : V ≃ W := Equiv.ofBijective φ ⟨hφinj, hφsurj⟩
      have hφK₀ : ∀ v : V, wlColor H initialH (Fintype.card V - 1) (φe v) =
          wlColor G initialG (Fintype.card V - 1) v := hφK
      have hsymm : ∀ j ≤ Fintype.card V - 1,
          wlColors G initialG j = wlColors H initialH j := by
        intro j hj
        apply wlColors_eq_of_equiv_preserving G H initialG initialH j φe
        intro v
        exact wlColor_eq_of_le H G initialH initialG hj (hφK₀ v)
      rcases eq_or_ne (Fintype.card V) 1 with hV1 | hV1
      · -- single vertex on each side: no edges anywhere
        have hW1 : Fintype.card W = 1 := by omega
        obtain ⟨v₀, hv₀⟩ := Fintype.card_eq_one_iff.mp hV1
        obtain ⟨w₀, hw₀⟩ := Fintype.card_eq_one_iff.mp hW1
        have hnbV : ∀ v : V, G.neighborFinset v = ∅ := by
          intro v
          apply Finset.eq_empty_iff_forall_notMem.mpr
          intro w hw
          rw [SimpleGraph.mem_neighborFinset] at hw
          rw [hv₀ w, hv₀ v] at hw
          exact G.irrefl hw
        have hnbW : ∀ w : W, H.neighborFinset w = ∅ := by
          intro w
          apply Finset.eq_empty_iff_forall_notMem.mpr
          intro x hx
          rw [SimpleGraph.mem_neighborFinset] at hx
          rw [hw₀ x, hw₀ w] at hx
          exact H.irrefl hx
        have hφall : ∀ j v, wlColor H initialH j (φe v) =
            wlColor G initialG j v := by
          intro j
          induction j with
          | zero =>
              intro v
              have h0 := hφK₀ v
              rw [hV1] at h0
              simpa using h0
          | succ j ih =>
              intro v
              have eV := wlColor_succ G initialG j v
              have eW := wlColor_succ H initialH j (φe v)
              have ihv := ih v
              have zH : ((∅ : Finset W).val.map
                  (wlColor H initialH j)) = 0 := by simp
              have zG : ((∅ : Finset V).val.map
                  (wlColor G initialG j)) = 0 := by simp
              rw [eW, eV, ihv, hnbV v, hnbW (φe v), zH, zG]
        exact wlColors_eq_of_equiv_preserving G H initialG initialH k φe
          (hφall k)
      · -- at least two vertices: use the unique colliding pair at round `R`
        have h2 : 2 ≤ Fintype.card V := by omega
        have hK0ne : Fintype.card V - 1 ≠ 0 := by omega
        obtain ⟨R, hR⟩ := Nat.exists_eq_succ_of_ne_zero hK0ne
        rw [Nat.succ_eq_add_one] at hR
        have hRlt : R < Fintype.card V - 1 := by omega
        have hRle : R ≤ Fintype.card V - 1 := le_of_lt hRlt
        have hRR : R + 1 = Fintype.card V - 1 := hR.symm
        have hltR := hlt R hRlt
        rw [hRR] at hltR
        have hgrR := hgrowth R hRle
        have hsymmR := hsymm R hRle
        have himgR := image_eq_of_wlColors_eq G H initialG initialH R hsymmR
        have hUR : ((Finset.univ.image (wlColor G initialG R)) ∪
            (Finset.univ.image (wlColor H initialH R))) =
            Finset.univ.image (wlColor G initialG R) := by
          rw [← himgR, Finset.union_idempotent]
        have hJR : (((Finset.univ.image (wlColor G initialG R)) ∪
            (Finset.univ.image (wlColor H initialH R))).card) =
            Fintype.card V - 1 := by
          have hUc := congrArg Finset.card hUR
          omega
        have himgRcard : (Finset.univ.image (wlColor G initialG R)).card =
            Fintype.card V - 1 := by
          have hUc := congrArg Finset.card hUR
          omega
        obtain ⟨p, q, hpq, _, huniq⟩ := exists_unique_collision_pair
          (wlColor G initialG R) (Fintype.card V) rfl h2 himgRcard
        have hM : ∀ v : V, (G.neighborFinset v).val.map (wlColor G initialG R) =
            (H.neighborFinset (φe v)).val.map (wlColor H initialH R) := by
          intro v
          have hKv := hφK₀ v
          rw [hR] at hKv
          have h2 := congrArg (fun c => c.2) hKv
          rw [wlColor_succ, wlColor_succ] at h2
          exact h2.symm
        have hcR : ∀ v : V, wlColor H initialH R (φe v) =
            wlColor G initialG R v := by
          intro v
          have hKv := hφK₀ v
          rw [hR] at hKv
          exact wlColor_eq_of_le H G initialH initialG (Nat.le_add_right R 1)
            hKv
        have huniqT : ∀ w : V, (∀ y : V, wlColor G initialG R y =
            wlColor G initialG R w → y = w) →
            ∀ y : W, wlColor H initialH R y =
              wlColor H initialH R (φe w) → y = φe w := by
          intro w hw y hy
          have e1 := hcR (φe.symm y)
          rw [Equiv.apply_symm_apply] at e1
          have e2 := hcR w
          have e3 : wlColor G initialG R (φe.symm y) =
              wlColor G initialG R w := by
            rw [← e1, ← e2]
            exact hy
          have e4 := hw _ e3
          have e5 := congrArg ⇑φe e4
          rwa [Equiv.apply_symm_apply] at e5
        have hclass : ∀ w : V, (∀ y : V, wlColor G initialG R y =
            wlColor G initialG R w → y = w) ∨ (w = p ∨ w = q) := by
          intro w
          by_cases hw : w = p ∨ w = q
          · exact Or.inr hw
          · left
            intro y hy
            rcases huniq y w hy with h | ⟨_, h2⟩ | ⟨_, h2⟩
            · exact h
            · exact absurd (Or.inr h2) hw
            · exact absurd (Or.inl h2) hw
        have eGqp : G.Adj q p ↔ wlColor G initialG R p ∈
            (G.neighborFinset q).val.map (wlColor G initialG R) := by
          constructor
          · intro hadj
            have hmem : p ∈ G.neighborFinset q :=
              (SimpleGraph.mem_neighborFinset G q p).mpr hadj
            exact Multiset.mem_map_of_mem _ hmem
          · intro hmem
            obtain ⟨y, hy, hyx⟩ := Multiset.mem_map.mp hmem
            have hyu : y ∈ G.neighborFinset q := Finset.mem_val.mp hy
            rcases huniq y p hyx with h | ⟨_, h2⟩ | ⟨h1, _⟩
            · rw [h] at hyu
              exact (SimpleGraph.mem_neighborFinset G q p).mp hyu
            · exact absurd h2 hpq
            · rw [h1] at hyu
              have hadjqq : G.Adj q q :=
                (SimpleGraph.mem_neighborFinset G q q).mp hyu
              exact absurd hadjqq G.irrefl
        have eHqp : H.Adj (φe q) (φe p) ↔ wlColor H initialH R (φe p) ∈
            (H.neighborFinset (φe q)).val.map (wlColor H initialH R) := by
          constructor
          · intro hadj
            have hmem : φe p ∈ H.neighborFinset (φe q) :=
              (SimpleGraph.mem_neighborFinset H (φe q) (φe p)).mpr hadj
            exact Multiset.mem_map_of_mem _ hmem
          · intro hmem
            obtain ⟨y, hy, hyx⟩ := Multiset.mem_map.mp hmem
            have hyu : y ∈ H.neighborFinset (φe q) := Finset.mem_val.mp hy
            have e1 := hcR (φe.symm y)
            rw [Equiv.apply_symm_apply] at e1
            have e2 : wlColor G initialG R (φe.symm y) =
                wlColor G initialG R p := by
              have ep := hcR p
              rw [← e1, hyx, ep]
            rcases huniq (φe.symm y) p e2 with h | ⟨_, h2⟩ | ⟨h1, _⟩
            · have hey : y = φe p := by
                have hh := congrArg ⇑φe h
                rwa [Equiv.apply_symm_apply] at hh
              subst hey
              exact (SimpleGraph.mem_neighborFinset H (φe q) (φe p)).mp hyu
            · exact absurd h2 hpq
            · have hey : y = φe q := by
                have hh := congrArg ⇑φe h1
                rwa [Equiv.apply_symm_apply] at hh
              subst hey
              have hadjqq : H.Adj (φe q) (φe q) :=
                (SimpleGraph.mem_neighborFinset H (φe q) (φe q)).mp hyu
              exact absurd hadjqq H.irrefl
        have e_qp : G.Adj q p ↔ H.Adj (φe q) (φe p) := by
          have hMqp := hM q
          have hcp := hcR p
          rw [eGqp, eHqp, ← hcp, hMqp]
        have e_pq : G.Adj p q ↔ H.Adj (φe p) (φe q) := by
          rw [show G.Adj p q ↔ G.Adj q p from
              ⟨fun h => h.symm, fun h => h.symm⟩,
            show H.Adj (φe p) (φe q) ↔ H.Adj (φe q) (φe p) from
              ⟨fun h => h.symm, fun h => h.symm⟩]
          exact e_qp
        have hedge : ∀ u₁ u₂ : V, G.Adj u₁ u₂ ↔ H.Adj (φe u₁) (φe u₂) := by
          intro u₁ u₂
          rcases hclass u₂ with h2uniq | h2pair
          · have e1 : G.Adj u₁ u₂ ↔ wlColor G initialG R u₂ ∈
                (G.neighborFinset u₁).val.map (wlColor G initialG R) := by
              constructor
              · intro hadj
                have hmem : u₂ ∈ G.neighborFinset u₁ :=
                  (SimpleGraph.mem_neighborFinset G u₁ u₂).mpr hadj
                exact Multiset.mem_map_of_mem _ hmem
              · intro hmem
                obtain ⟨y, hy, hyx⟩ := Multiset.mem_map.mp hmem
                have hyu : y ∈ G.neighborFinset u₁ := Finset.mem_val.mp hy
                have heq : y = u₂ := h2uniq y hyx
                rw [heq] at hyu
                exact (SimpleGraph.mem_neighborFinset G u₁ u₂).mp hyu
            have e2 : H.Adj (φe u₁) (φe u₂) ↔
                wlColor H initialH R (φe u₂) ∈
                (H.neighborFinset (φe u₁)).val.map (wlColor H initialH R) := by
              constructor
              · intro hadj
                have hmem : φe u₂ ∈ H.neighborFinset (φe u₁) :=
                  (SimpleGraph.mem_neighborFinset H (φe u₁) (φe u₂)).mpr hadj
                exact Multiset.mem_map_of_mem _ hmem
              · intro hmem
                obtain ⟨y, hy, hyx⟩ := Multiset.mem_map.mp hmem
                have hyu : y ∈ H.neighborFinset (φe u₁) := Finset.mem_val.mp hy
                have huniqW := huniqT u₂ h2uniq
                have heq : y = φe u₂ := huniqW y hyx
                subst heq
                exact (SimpleGraph.mem_neighborFinset H (φe u₁) (φe u₂)).mp hyu
            have hM1 := hM u₁
            have hc2 := hcR u₂
            rw [e1, e2, ← hc2, hM1]
          · rcases hclass u₁ with h1uniq | h1pair
            · have e1 : G.Adj u₁ u₂ ↔ wlColor G initialG R u₁ ∈
                  (G.neighborFinset u₂).val.map (wlColor G initialG R) := by
                constructor
                · intro hadj
                  have hadj' := hadj.symm
                  have hmem : u₁ ∈ G.neighborFinset u₂ :=
                    (SimpleGraph.mem_neighborFinset G u₂ u₁).mpr hadj'
                  exact Multiset.mem_map_of_mem _ hmem
                · intro hmem
                  obtain ⟨y, hy, hyx⟩ := Multiset.mem_map.mp hmem
                  have hyu : y ∈ G.neighborFinset u₂ := Finset.mem_val.mp hy
                  have heq : y = u₁ := h1uniq y hyx
                  rw [heq] at hyu
                  have hadj2 : G.Adj u₂ u₁ :=
                    (SimpleGraph.mem_neighborFinset G u₂ u₁).mp hyu
                  exact hadj2.symm
              have e2 : H.Adj (φe u₁) (φe u₂) ↔
                  wlColor H initialH R (φe u₁) ∈
                  (H.neighborFinset (φe u₂)).val.map
                    (wlColor H initialH R) := by
                constructor
                · intro hadj
                  have hadj' := hadj.symm
                  have hmem : φe u₁ ∈ H.neighborFinset (φe u₂) :=
                    (SimpleGraph.mem_neighborFinset H (φe u₂) (φe u₁)).mpr
                      hadj'
                  exact Multiset.mem_map_of_mem _ hmem
                · intro hmem
                  obtain ⟨y, hy, hyx⟩ := Multiset.mem_map.mp hmem
                  have hyu : y ∈ H.neighborFinset (φe u₂) :=
                    Finset.mem_val.mp hy
                  have huniqW := huniqT u₁ h1uniq
                  have heq : y = φe u₁ := huniqW y hyx
                  subst heq
                  have hadj2 : H.Adj (φe u₂) (φe u₁) :=
                    (SimpleGraph.mem_neighborFinset H (φe u₂) (φe u₁)).mp hyu
                  exact hadj2.symm
              have hM2 := hM u₂
              have hc1 := hcR u₁
              rw [e1, e2, ← hc1, hM2]
            · rcases h2pair with h2p | h2q
              · rcases h1pair with h1p | h1q
                · rw [h1p, h2p]
                  exact iff_of_false G.irrefl H.irrefl
                · rw [h1q, h2p]
                  exact e_qp
              · rcases h1pair with h1p | h1q
                · rw [h1p, h2q]
                  exact e_pq
                · rw [h1q, h2q]
                  exact iff_of_false G.irrefl H.irrefl
        have hnbmap : ∀ v : V, H.neighborFinset (φe v) =
            Finset.map φe.toEmbedding (G.neighborFinset v) := by
          intro v
          apply Finset.ext
          intro w
          rw [Finset.mem_map]
          constructor
          · intro hw
            refine ⟨φe.symm w, ?_, ?_⟩
            · rw [SimpleGraph.mem_neighborFinset]
              rw [hedge v (φe.symm w), Equiv.apply_symm_apply]
              exact (SimpleGraph.mem_neighborFinset H (φe v) w).mp hw
            · change φe (φe.symm w) = w
              exact Equiv.apply_symm_apply φe w
          · rintro ⟨u, hu, rfl⟩
            rw [SimpleGraph.mem_neighborFinset]
            change H.Adj (φe v) (φe u)
            rw [← hedge v u]
            exact (SimpleGraph.mem_neighborFinset G v u).mp hu
        have hφup : ∀ d v, wlColor H initialH (Fintype.card V - 1 + d) (φe v) =
            wlColor G initialG (Fintype.card V - 1 + d) v := by
          intro d
          induction d with
          | zero =>
              intro v
              simpa using hφK₀ v
          | succ d ih =>
              intro v
              have eH :=
                wlColor_succ H initialH (Fintype.card V - 1 + d) (φe v)
              have eG :=
                wlColor_succ G initialG (Fintype.card V - 1 + d) v
              have ihv := ih v
              have e : Fintype.card V - 1 + (d + 1) =
                  (Fintype.card V - 1 + d) + 1 := by omega
              have hnb2 : (H.neighborFinset (φe v)).val.map
                    (wlColor H initialH (Fintype.card V - 1 + d)) =
                  (G.neighborFinset v).val.map
                    (wlColor G initialG (Fintype.card V - 1 + d)) := by
                rw [hnbmap v, Finset.map_val, Multiset.map_map]
                apply Multiset.map_congr rfl
                intro u _
                exact ih u
              rw [e, eH, eG, ihv, hnb2]
        rcases le_total k (Fintype.card V - 1) with hk | hk
        · exact hsymm k hk
        · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
          exact wlColors_eq_of_equiv_preserving G H initialG initialH _ φe
            (hφup d)

/-- Equivalence/stabilization corollary: 1-WL distinguishes two finite colored graphs at
some round if and only if it distinguishes them at any round
`K ≥ min (Fintype.card V) (Fintype.card W) - 1` (in particular at `Fintype.card V - 1`,
`Fintype.card V`, or `Fintype.card V + Fintype.card W`). -/
theorem exists_wlDistinguishesAt_iff_of_le {C : Type u}
    (initialG : V → C) (initialH : W → C) {K : ℕ}
    (hK : min (Fintype.card V) (Fintype.card W) - 1 ≤ K) :
    (∃ k, wlDistinguishesAt G H initialG initialH k) ↔
      wlDistinguishesAt G H initialG initialH K := by
  constructor
  · rintro ⟨k, hk⟩
    intro hcon
    have h0 : wlColors G initialG
          (min (Fintype.card V) (Fintype.card W) - 1) =
        wlColors H initialH
          (min (Fintype.card V) (Fintype.card W) - 1) :=
      wlColors_eq_of_le G H initialG initialH hK hcon
    have hk' :=
      wlColors_eq_of_eq_at_min_card_sub_one G H initialG initialH h0 k
    exact hk hk'
  · intro hK
    exact ⟨K, hK⟩

end CSLibExt.MachineLearning.NeuralNetworks.GraphMessagePassing
