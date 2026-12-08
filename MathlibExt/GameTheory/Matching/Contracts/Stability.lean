/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.Matching.Contracts.Basic
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Order.FixedPoints

/-! # Matching with contracts: stability, existence and optimal stable sets

Hatfield and Milgrom, *Matching with Contracts*, AER 95 (2005), §§I.B–II, use a finite set `X`
of contracts. `A` is the doctor menu and `B` the hospital menu. Write `U(B) = X ∖ rejectH B`
and `V(A) = X ∖ rejectD A`. More opportunities for doctors and fewer for hospitals give a
larger pair in `Offers X = Finset X × (Finset X)ᵒᵈ`.

* Theorem 1: at a fixed point the two choices coincide with the stable intersection `A ∩ B`;
  conversely the support menus of any stable set solve the two rejection equations. This uses
  feasibility and irrelevance of rejected contracts, not substitutes.
* **Two round conventions.** In §II.A, equations (8)–(9), the paper updates the doctor menu
  first: `(A,B) ↦ (U(B), V(U(B)))`. Here `step` updates both sides from the old menus:
  `(A,B) ↦ (U(B), V(A))`. The fixed-point equations are identical, not the intermediate menus.
* Theorem 3: if hospital choices satisfy substitutes, the fixed points form a nonempty complete
  lattice. For the simultaneous variant the greatest and least fixed points are attained within
  `2 * |X|` steps from `(X, ∅)` and `(∅, X)`, respectively. This bound counts simultaneous steps.
* Theorem 4: under substitutes, every doctor weakly prefers the greatest fixed point's stable
  allocation and every hospital weakly prefers the least fixed point's stable allocation.
  The opposite side has the reverse weak preference. These comparisons are revealed by choices
  from the union of allocations, without utility functions or monetary transfers.

None of these endpoint guarantees requires the law of aggregate demand.
-/

@[expose] public section

namespace MathlibExt.GameTheory.Matching.Contracts

open Finset OrderDual

/-! ### Finite iteration of a monotone map -/

section Iterate

variable {α : Type*} [PartialOrder α]

/-- Iterating a monotone map from a point below all its fixed points and below its own image, in
an order with a strictly monotone height bounded by `N`, reaches the least fixed point in at most
`N` steps. -/
theorem iterate_isLeast_fixed (f : α → α) (hf : Monotone f) (μ : α → ℕ) (hμ : StrictMono μ)
    (N : ℕ) (hN : ∀ a, μ a ≤ N) (s : α) (hs : s ≤ f s) (hlow : ∀ p, f p = p → s ≤ p) :
    f (f^[N] s) = f^[N] s ∧ ∀ p, f p = p → f^[N] s ≤ p := by
  have hsucc : ∀ n, f^[n + 1] s = f (f^[n] s) := fun n => Function.iterate_succ_apply' f n s
  have hmono : ∀ n, f^[n] s ≤ f^[n + 1] s := by
    intro n
    induction n with
    | zero => exact hs
    | succ n ih =>
      calc f^[n + 1] s = f (f^[n] s) := hsucc n
        _ ≤ f (f^[n + 1] s) := hf ih
        _ = f^[n + 1 + 1] s := (hsucc (n + 1)).symm
  have hstab : ∃ n ≤ N, f^[n + 1] s = f^[n] s := by
    by_contra hcon
    push Not at hcon
    have hgrow : ∀ n ≤ N + 1, n ≤ μ (f^[n] s) := by
      intro n
      induction n with
      | zero => intro _; exact Nat.zero_le _
      | succ n ih =>
        intro hn
        have hlt : f^[n] s < f^[n + 1] s := lt_of_le_of_ne (hmono n) (hcon n (by omega)).symm
        have := hμ hlt
        have := ih (by omega)
        omega
    have := hgrow (N + 1) le_rfl
    have := hN (f^[N + 1] s)
    omega
  obtain ⟨n, hnN, hn⟩ := hstab
  have hconst : ∀ k, f^[n + k] s = f^[n] s := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [← Nat.add_assoc, hsucc, ih, ← hsucc, hn]
  have hNn : f^[N] s = f^[n] s := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnN
    exact hconst k
  refine ⟨by rw [hNn, ← hsucc, hn], fun p hp => ?_⟩
  have hk : ∀ k, f^[k] s ≤ p := by
    intro k
    induction k with
    | zero => exact hlow p hp
    | succ k ih => rw [hsucc, ← hp]; exact hf ih
  exact hk N

end Iterate

namespace Market

variable {D H X : Type*} [DecidableEq X] (m : Market D H X)

/-! ### Theorem 1: fixed points and stable sets -/

variable [Fintype X]

/-- Opportunity sets `(A, B)` of doctors and hospitals; `B` is ordered by reverse inclusion. -/
abbrev Offers (X : Type*) := Finset X × (Finset X)ᵒᵈ

/-- Simultaneous update: `(A,B) ↦ (U(B), V(A))`, where `U` and `V` complement hospital and doctor
rejections. Hatfield–Milgrom (2005), §II.A (8)–(9), instead use `(U(B), V(U(B)))`. -/
def step (p : Offers X) : Offers X :=
  (univ \ m.rejectH (ofDual p.2), toDual (univ \ m.rejectD p.1))

/-- Stability is decidable in a finite market. -/
instance decidableIsStable [Fintype H] (Y : Finset X) : Decidable (m.IsStable Y) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ ∀ _ _, _))

variable {m}

theorem step_eq_self_iff {p : Offers X} :
    m.step p = p ↔ p.1 = univ \ m.rejectH (ofDual p.2) ∧ ofDual p.2 = univ \ m.rejectD p.1 := by
  constructor
  · intro h
    exact ⟨(congrArg Prod.fst h).symm, (congrArg ofDual (congrArg Prod.snd h)).symm⟩
  · rintro ⟨h1, h2⟩
    exact Prod.ext h1.symm (congrArg toDual h2).symm

/-- If `A = X ∖ rejectH B` and `B = X ∖ rejectD A`, the doctors' choice from `A` and the hospitals'
choice from `B` equal `A ∩ B`, and this intersection is stable (Hatfield–Milgrom, Theorem 1). -/
theorem fixed_spec {A B : Finset X} (hA : A = univ \ m.rejectH B)
    (hB : B = univ \ m.rejectD A) :
    m.chooseD A = A ∩ B ∧ m.chooseH B = A ∩ B ∧ m.IsStable (A ∩ B) := by
  have hAB : ∀ x, x ∈ A ∨ x ∈ B := by
    intro x
    by_cases hx : x ∈ A
    · exact Or.inl hx
    · right
      rw [hB, mem_sdiff]
      exact ⟨mem_univ x, fun h => hx (mem_rejectD.1 h).1⟩
  have hCD : m.chooseD A = A ∩ B := by
    ext x
    have hs := @chooseD_subset _ _ _ _ m A x
    rw [hB]
    simp only [mem_inter, mem_sdiff, mem_univ, true_and, rejectD, not_and, not_not]
    tauto
  have hCH : m.chooseH B = A ∩ B := by
    ext x
    have hs := @chooseH_subset _ _ _ _ m B x
    rw [hA]
    simp only [mem_inter, mem_sdiff, mem_univ, true_and, rejectH, not_and, not_not]
    tauto
  have hYB : A ∩ B ⊆ B := inter_subset_right
  refine ⟨hCD, hCH, ?_, ?_, ?_⟩
  · rw [← hCD]
    exact chooseD_eq_of_chooseD_subset subset_rfl (chooseD_subset A)
  · ext x
    rw [mem_chooseH]
    have hsub : m.choose (m.hospital x) B ⊆ A ∩ B := hCH ▸ choose_subset_chooseH _ _
    rw [m.choose_irc _ _ _ hsub hYB]
    refine ⟨fun hx => hsub hx, fun hx => ?_⟩
    rw [← hCH] at hx
    exact mem_chooseH.1 hx
  · intro h Z hZ hZD
    have hZB : Z ⊆ B := by
      intro x hx
      by_contra hxB
      have hxA : x ∈ A := (hAB x).resolve_right hxB
      have hxD : x ∉ m.chooseD A := by
        intro h'
        rw [hCD] at h'
        exact hxB (mem_inter.1 h').2
      have hxc : m.doctorChoice (m.doctor x) (A ∩ B ∪ Z) = some x := mem_chooseD.1 (hZD hx)
      cases hc : m.doctorChoice (m.doctor x) A with
      | none => exact (doctorChoice_eq_none_iff.1 hc) x (doctorChoice_mem_dpref hxc) hxA
      | some y =>
        have hyY : y ∈ A ∩ B := by
          rw [← hCD]
          exact (doctorChoice_eq_some_iff_mem_chooseD.1 hc).1
        have hxy := doctorChoice_unique hxc hc (mem_union_left _ hyY) hxA
        subst hxy
        exact hxD (mem_chooseD.2 hc)
    have hUB : A ∩ B ∪ Z ⊆ B := union_subset hYB hZB
    have hsub : m.choose h B ⊆ A ∩ B := hCH ▸ choose_subset_chooseH h B
    calc Z = m.choose h (A ∩ B ∪ Z) := hZ
      _ = m.choose h B := m.choose_irc h _ _ (hsub.trans subset_union_left) hUB
      _ = m.choose h (A ∩ B) := (m.choose_irc h _ _ hsub hYB).symm

variable (m)

/-- Hospital opportunities supporting `Y`: the contracts each doctor would choose if offered
alongside `Y`. -/
def supportH (Y : Finset X) : Finset X :=
  univ.filter fun x => m.doctorChoice (m.doctor x) (insert x Y) = some x

/-- Doctor opportunities supporting `Y`: `Y` and every contract outside `supportH Y`. -/
def supportD (Y : Finset X) : Finset X := (univ \ m.supportH Y) ∪ Y

variable {m}

theorem mem_supportH {Y : Finset X} {x : X} :
    x ∈ m.supportH Y ↔ m.doctorChoice (m.doctor x) (insert x Y) = some x := by
  simp [supportH]

theorem mem_supportD {Y : Finset X} {x : X} :
    x ∈ m.supportD Y ↔ x ∉ m.supportH Y ∨ x ∈ Y := by
  simp [supportD]

/-- For a stable `Y`, its doctor and hospital support menus solve the two rejection equations,
and their intersection is `Y` (Hatfield–Milgrom, Theorem 1). -/
theorem fixed_of_isStable {Y : Finset X} (hY : m.IsStable Y) :
    m.supportD Y = univ \ m.rejectH (m.supportH Y) ∧
      m.supportH Y = univ \ m.rejectD (m.supportD Y) ∧ m.supportD Y ∩ m.supportH Y = Y := by
  have hYB : Y ⊆ m.supportH Y := by
    intro x hx
    rw [mem_supportH, insert_eq_of_mem hx]
    exact hY.doctorChoice_eq hx
  have hYA : Y ⊆ m.supportD Y := subset_union_right
  have hch : ∀ h, m.choose h (m.supportH Y) = m.choose h Y := by
    intro h
    obtain ⟨Z, hZdef⟩ : ∃ Z, Z = m.choose h (m.supportH Y) := ⟨_, rfl⟩
    rw [← hZdef]
    have hZB : Z ⊆ m.supportH Y := hZdef ▸ m.choose_subset _ _
    have hUB : Y ∪ Z ⊆ m.supportH Y := union_subset hYB hZB
    have hirc : m.choose h (Y ∪ Z) = m.choose h (m.supportH Y) :=
      m.choose_irc h _ _ (hZdef ▸ subset_union_right) hUB
    have h1 : Z = m.choose h (Y ∪ Z) := by rw [hirc, hZdef]
    have h2 : Z ⊆ m.chooseD (Y ∪ Z) := by
      intro x hx
      rw [mem_chooseD, ← mem_supportH.1 (hZB hx)]
      apply doctorChoice_congr
      intro y hy
      have hyd := m.dpref_doctor _ y hy
      simp only [mem_union, mem_insert]
      constructor
      · rintro (hyY | hyZ)
        · exact Or.inr hyY
        · rw [hZdef] at hyZ hx
          exact Or.inl (m.doctor_injOn_choose h _ y hyZ x hx hyd)
      · rintro (rfl | hyY)
        · exact Or.inr hx
        · exact Or.inl hyY
    exact hY.2.2 h Z h1 h2
  have hCH : m.chooseH (m.supportH Y) = Y := by
    ext x
    rw [mem_chooseH, hch, ← mem_chooseH, hY.2.1]
  have hdc : ∀ d, m.doctorChoice d (m.supportD Y) = m.doctorChoice d Y := by
    intro d
    cases hA : m.doctorChoice d (m.supportD Y) with
    | none => exact (doctorChoice_eq_none_of_subset hYA hA).symm
    | some c =>
      have hcA := doctorChoice_mem hA
      by_cases hcY : c ∈ Y
      · exact (doctorChoice_of_subset hYA hA hcY).symm
      · exfalso
        have hcB : c ∉ m.supportH Y := by
          rcases mem_supportD.1 hcA with h | h
          · exact h
          · exact absurd h hcY
        apply hcB
        rw [mem_supportH, doctor_of_doctorChoice hA]
        exact doctorChoice_of_subset (insert_subset hcA hYA) hA (mem_insert_self c Y)
  have hCD : m.chooseD (m.supportD Y) = Y := by
    ext x
    rw [mem_chooseD, hdc, ← mem_chooseD, hY.1]
  refine ⟨?_, ?_, ?_⟩
  · ext x
    simp only [mem_supportD, mem_sdiff, mem_univ, true_and, rejectH, hCH]
    tauto
  · ext x
    have := @hYB x
    simp only [mem_supportD, mem_sdiff, mem_univ, true_and, rejectD, hCD]
    tauto
  · ext x
    have := @hYB x
    simp only [mem_inter, mem_supportD]
    tauto

/-- A set is stable iff it is the intersection of a doctor menu and a hospital menu that solve
the rejection equations (Hatfield–Milgrom, Theorem 1). No substitutes or aggregate demand
assumption is needed. -/
theorem isStable_iff_exists_fixed {Y : Finset X} :
    m.IsStable Y ↔ ∃ A B : Finset X, A = univ \ m.rejectH B ∧ B = univ \ m.rejectD A ∧
      A ∩ B = Y := by
  constructor
  · intro hY
    exact ⟨_, _, fixed_of_isStable hY⟩
  · rintro ⟨A, B, hA, hB, rfl⟩
    exact (fixed_spec hA hB).2.2

/-! ### Theorem 3: monotone operator and its extreme fixed points -/

variable (m) in
/-- With substitutes, `step` is monotone. -/
def stepHom (hs : m.Substitutes) : Offers X →o Offers X where
  toFun := m.step
  monotone' p q hpq := by
    have h1 : p.1 ⊆ q.1 := (Prod.le_def.1 hpq).1
    have h2 : ofDual q.2 ⊆ ofDual p.2 := (Prod.le_def.1 hpq).2
    refine Prod.le_def.2 ⟨?_, ?_⟩
    · exact sdiff_subset_sdiff subset_rfl (rejectH_mono hs h2)
    · exact toDual_le_toDual.2 (sdiff_subset_sdiff subset_rfl (rejectD_mono h1))

/-- Height of the menu pair `(A,B)`: `|A| + (|X| − |B|)` for the finite contract universe `X`. -/
def height (p : Offers X) : ℕ := p.1.card + (Fintype.card X - (ofDual p.2).card)

omit [DecidableEq X] in
theorem height_le (p : Offers X) : height p ≤ 2 * Fintype.card X := by
  have := card_le_univ p.1
  unfold height
  omega

omit [DecidableEq X] in
theorem height_strictMono : StrictMono (height : Offers X → ℕ) := by
  intro p q hpq
  obtain ⟨hle, hne⟩ := lt_iff_le_and_ne.1 hpq
  have h1 : p.1 ⊆ q.1 := (Prod.le_def.1 hle).1
  have h2 : ofDual q.2 ⊆ ofDual p.2 := (Prod.le_def.1 hle).2
  have c1 := card_le_card h1
  have c2 := card_le_card h2
  have cu := card_le_univ (ofDual p.2)
  unfold height
  by_cases e1 : p.1 = q.1
  · have e2 : ofDual q.2 ≠ ofDual p.2 := fun e => hne (Prod.ext e1 (congrArg toDual e).symm)
    have := card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨h2, e2⟩)
    omega
  · have := card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨h1, e1⟩)
    omega

variable (m)

/-- The menu pair after `2 * |X|` simultaneous updates from `(X, ∅)` (doctors offer). -/
def doctorOffers : Offers X := m.step^[2 * Fintype.card X] ⊤

/-- The menu pair after `2 * |X|` simultaneous updates from `(∅, X)` (hospitals offer). -/
def hospitalOffers : Offers X := m.step^[2 * Fintype.card X] ⊥

/-- The intersection of the two menus after `2 * |X|` simultaneous steps from `(X, ∅)`. -/
def doctorOptimal : Finset X := m.doctorOffers.1 ∩ ofDual m.doctorOffers.2

/-- The intersection of the two menus after `2 * |X|` simultaneous steps from `(∅, X)`. -/
def hospitalOptimal : Finset X := m.hospitalOffers.1 ∩ ofDual m.hospitalOffers.2

variable {m}

/-- Under hospital substitutes, `hospitalOffers` is the least fixed point of `step` (HM Thm 3). -/
theorem hospitalOffers_isLeast (hs : m.Substitutes) :
    IsLeast {p | m.step p = p} m.hospitalOffers :=
  iterate_isLeast_fixed m.step (m.stepHom hs).monotone height height_strictMono _ height_le ⊥
    bot_le (fun _ _ => bot_le)

/-- Under hospital substitutes, `doctorOffers` is the greatest fixed point of `step` (HM Thm 3). -/
theorem doctorOffers_isGreatest (hs : m.Substitutes) :
    IsGreatest {p | m.step p = p} m.doctorOffers := by
  have hmono : Monotone (show (Offers X)ᵒᵈ → (Offers X)ᵒᵈ from m.step) :=
    fun a b hab => (m.stepHom hs).monotone hab
  have hμ : StrictMono fun a : (Offers X)ᵒᵈ => 2 * Fintype.card X - height (ofDual a) := by
    intro a b hab
    change 2 * Fintype.card X - height (ofDual a) < 2 * Fintype.card X - height (ofDual b)
    have := height_strictMono (show ofDual b < ofDual a from hab)
    have := height_le (ofDual a)
    omega
  exact iterate_isLeast_fixed (show (Offers X)ᵒᵈ → (Offers X)ᵒᵈ from m.step) hmono _ hμ
    (2 * Fintype.card X) (fun _ => Nat.sub_le _ _) (toDual ⊤)
    (show m.step ⊤ ≤ ⊤ from le_top) (fun p _ => show ofDual p ≤ ⊤ from le_top)

/-- If hospital choices satisfy substitutes, `hospitalOptimal` is stable; LAD is not required. -/
theorem isStable_hospitalOptimal (hs : m.Substitutes) : m.IsStable m.hospitalOptimal :=
  have h := step_eq_self_iff.1 (hospitalOffers_isLeast hs).1
  (fixed_spec h.1 h.2).2.2
/-- If hospital choices satisfy substitutes, `doctorOptimal` is stable; LAD is not required. -/
theorem isStable_doctorOptimal (hs : m.Substitutes) : m.IsStable m.doctorOptimal :=
  have h := step_eq_self_iff.1 (doctorOffers_isGreatest hs).1
  (fixed_spec h.1 h.2).2.2

omit [Fintype X] in
/-- **Existence** of a stable set when hospitals' choices are substitutes. -/
theorem exists_isStable [Finite X] (hs : m.Substitutes) : ∃ Y, m.IsStable Y :=
  have := Fintype.ofFinite X
  ⟨_, isStable_doctorOptimal hs⟩

section Lattice

/-- `Finset X` is a complete lattice because it is finite. -/
noncomputable local instance : CompleteLattice (Finset X) := Fintype.toCompleteLattice _

theorem gfp_stepHom_eq (hs : m.Substitutes) : OrderHom.gfp (m.stepHom hs) = m.doctorOffers :=
  le_antisymm ((doctorOffers_isGreatest hs).2 (OrderHom.isFixedPt_gfp (m.stepHom hs)))
    (OrderHom.le_gfp _ (doctorOffers_isGreatest hs).1.symm.le)

theorem lfp_stepHom_eq (hs : m.Substitutes) : OrderHom.lfp (m.stepHom hs) = m.hospitalOffers :=
  le_antisymm (OrderHom.lfp_le _ (hospitalOffers_isLeast hs).1.le)
    ((hospitalOffers_isLeast hs).2 (OrderHom.isFixedPt_lfp (m.stepHom hs)))

variable (m) in
/-- Under hospital substitutes, the fixed points of `step` form a complete lattice (HM Thm 3). -/
noncomputable abbrev fixedPointsCompleteLattice (hs : m.Substitutes) :
    CompleteLattice (Function.fixedPoints (m.stepHom hs)) :=
  inferInstance

end Lattice

/-! ### Reports with repetitions -/

theorem normalize_step : m.normalize.step = m.step := by
  funext p
  simp only [step, rejectD, normalize_chooseD]
  rfl

/-- Repetitions in doctors' lists do not change either algorithm's outcome. -/
theorem normalize_doctorOptimal : m.normalize.doctorOptimal = m.doctorOptimal := by
  simp only [doctorOptimal, doctorOffers, normalize_step]

theorem normalize_hospitalOptimal : m.normalize.hospitalOptimal = m.hospitalOptimal := by
  simp only [hospitalOptimal, hospitalOffers, normalize_step]

/-! ### Theorem 4: opposed optimal stable sets -/

/-- At any two comparable fixed points, doctors weakly prefer the larger and hospitals the smaller
outcome. HM Theorem 4 applies this comparison to the extreme outcomes under hospital substitutes. -/
theorem optimal_of_le {Am Bm A B : Finset X} (hAm : Am = univ \ m.rejectH Bm)
    (hBm : Bm = univ \ m.rejectD Am) (hA : A = univ \ m.rejectH B)
    (hB : B = univ \ m.rejectD A) (hle₁ : A ⊆ Am) (hle₂ : Bm ⊆ B) :
    (∀ d, m.doctorChoice d (Am ∩ Bm ∪ A ∩ B) = m.doctorChoice d (Am ∩ Bm)) ∧
      ∀ h, m.choose h (Am ∩ Bm ∪ A ∩ B) = m.choose h (A ∩ B) := by
  obtain ⟨hCDm, -, -⟩ := fixed_spec hAm hBm
  obtain ⟨-, hCH, -⟩ := fixed_spec hA hB
  refine ⟨fun d => ?_, fun h => ?_⟩
  · have h1 : Am ∩ Bm ∪ A ∩ B ⊆ Am :=
      union_subset inter_subset_left (inter_subset_left.trans hle₁)
    rw [doctorChoice_eq_of_chooseD_subset (hCDm ▸ subset_union_left) h1, ← hCDm,
      doctorChoice_chooseD]
  · have h1 : Am ∩ Bm ∪ A ∩ B ⊆ B :=
      union_subset (inter_subset_right.trans hle₂) inter_subset_right
    have hsub : m.choose h B ⊆ A ∩ B := hCH ▸ choose_subset_chooseH h B
    rw [m.choose_irc h _ _ (hsub.trans subset_union_right) h1,
      m.choose_irc h _ _ hsub inter_subset_right]

/-- With hospital substitutes, every doctor weakly prefers `doctorOptimal` to any stable `Z`,
and every hospital weakly prefers `Z` to `doctorOptimal` (Hatfield–Milgrom, Theorem 4). -/
theorem doctorOptimal_spec (hs : m.Substitutes) {Z : Finset X} (hZ : m.IsStable Z) :
    (∀ d, m.doctorChoice d (m.doctorOptimal ∪ Z) = m.doctorChoice d m.doctorOptimal) ∧
      ∀ h, m.choose h (m.doctorOptimal ∪ Z) = m.choose h Z := by
  obtain ⟨hA, hB, hZeq⟩ := fixed_of_isStable hZ
  have hfix : m.step (m.supportD Z, toDual (m.supportH Z)) =
      (m.supportD Z, toDual (m.supportH Z)) := step_eq_self_iff.2 ⟨hA, hB⟩
  have hle := (doctorOffers_isGreatest hs).2 hfix
  have hmax := step_eq_self_iff.1 (doctorOffers_isGreatest hs).1
  have h := optimal_of_le hmax.1 hmax.2 hA hB (Prod.le_def.1 hle).1 (Prod.le_def.1 hle).2
  rw [hZeq] at h
  exact h

/-- With hospital substitutes, every hospital weakly prefers `hospitalOptimal` to any stable `Z`,
and every doctor weakly prefers `Z` to `hospitalOptimal` (Hatfield–Milgrom, Theorem 4). -/
theorem hospitalOptimal_spec (hs : m.Substitutes) {Z : Finset X} (hZ : m.IsStable Z) :
    (∀ h, m.choose h (m.hospitalOptimal ∪ Z) = m.choose h m.hospitalOptimal) ∧
      ∀ d, m.doctorChoice d (m.hospitalOptimal ∪ Z) = m.doctorChoice d Z := by
  obtain ⟨hA, hB, hZeq⟩ := fixed_of_isStable hZ
  have hfix : m.step (m.supportD Z, toDual (m.supportH Z)) =
      (m.supportD Z, toDual (m.supportH Z)) := step_eq_self_iff.2 ⟨hA, hB⟩
  have hle := (hospitalOffers_isLeast hs).2 hfix
  have hmin := step_eq_self_iff.1 (hospitalOffers_isLeast hs).1
  have hle₁ : m.hospitalOffers.1 ⊆ m.supportD Z := (Prod.le_def.1 hle).1
  have hle₂ : m.supportH Z ⊆ ofDual m.hospitalOffers.2 := (Prod.le_def.1 hle).2
  obtain ⟨-, hCHm, -⟩ := fixed_spec hmin.1 hmin.2
  obtain ⟨hCD, -, -⟩ := fixed_spec hA hB
  rw [hZeq] at hCD
  unfold hospitalOptimal
  refine ⟨fun h => ?_, fun d => ?_⟩
  · have h1 : m.hospitalOffers.1 ∩ ofDual m.hospitalOffers.2 ∪ Z ⊆ ofDual m.hospitalOffers.2 :=
      union_subset inter_subset_right (by rw [← hZeq]; exact inter_subset_right.trans hle₂)
    have hsub : m.choose h (ofDual m.hospitalOffers.2) ⊆
        m.hospitalOffers.1 ∩ ofDual m.hospitalOffers.2 := hCHm ▸ choose_subset_chooseH _ _
    rw [m.choose_irc h _ _ (hsub.trans subset_union_left) h1,
      m.choose_irc h _ _ hsub inter_subset_right]
  · have h1 : m.hospitalOffers.1 ∩ ofDual m.hospitalOffers.2 ∪ Z ⊆ m.supportD Z :=
      union_subset (inter_subset_left.trans hle₁) (by
        have := @inter_subset_left _ _ (m.supportD Z) (m.supportH Z)
        rwa [hZeq] at this)
    have hsub : m.chooseD (m.supportD Z) ⊆ m.hospitalOffers.1 ∩ ofDual m.hospitalOffers.2 ∪ Z := by
      rw [hCD]; exact subset_union_right
    rw [doctorChoice_eq_of_chooseD_subset hsub h1, ← doctorChoice_chooseD d (m.supportD Z), hCD]

/-! ### Comparison with the published sequential update -/

variable (m) in
/-- A round of Hatfield–Milgrom (2005), §II.A, (8)–(9): set `A' = X ∖ rejectH B`, then use
`A'` to obtain `B' = X ∖ rejectD A'`. In contrast, `step` uses the old `A` to compute `B'`. -/
def hmStep (p : Offers X) : Offers X :=
  let A' := univ \ m.rejectH (ofDual p.2)
  (A', toDual (univ \ m.rejectD A'))

/-- The sequential and simultaneous updates have exactly the same fixed menu pairs. -/
theorem hmStep_fixed_iff {p : Offers X} : m.hmStep p = p ↔ m.step p = p := by
  rcases p with ⟨A, B⟩
  simp only [hmStep, step, Prod.mk.injEq]
  constructor <;> rintro ⟨hA, hB⟩ <;> exact ⟨hA, by simpa only [hA] using hB⟩

/-- Under hospital substitutes, the published sequential rounds from the bottom and top reach
respectively the same least and greatest fixed points as the simultaneous iteration. -/
theorem hmStep_endpoints (hs : m.Substitutes) :
    m.hmStep^[2 * Fintype.card X] ⊥ = m.hospitalOffers ∧
      m.hmStep^[2 * Fintype.card X] ⊤ = m.doctorOffers := by
  have mono : Monotone m.hmStep := by
    intro p q hpq
    have h := (m.stepHom hs).monotone hpq
    exact Prod.le_def.2 ⟨(Prod.le_def.1 h).1, (Prod.le_def.1 ((m.stepHom hs).monotone h)).2⟩
  have lo := iterate_isLeast_fixed m.hmStep mono height height_strictMono _ height_le ⊥
    bot_le (fun _ _ => bot_le)
  have bound : StrictMono fun p : (Offers X)ᵒᵈ => 2 * Fintype.card X - height (ofDual p) := by
    intro a b hab
    change 2 * Fintype.card X - height (ofDual a) < 2 * Fintype.card X - height (ofDual b)
    have := height_strictMono (show ofDual b < ofDual a from hab)
    have := height_le (ofDual a)
    omega
  have hi := iterate_isLeast_fixed (show (Offers X)ᵒᵈ → (Offers X)ᵒᵈ from m.hmStep)
    (fun a b hab => mono (show ofDual b ≤ ofDual a from hab)) _ bound (2 * Fintype.card X)
    (fun _ => Nat.sub_le _ _) (toDual ⊤) (show m.hmStep ⊤ ≤ ⊤ from le_top)
    (fun _ _ => bot_le)
  constructor
  · exact le_antisymm (lo.2 _ (hmStep_fixed_iff.2 (hospitalOffers_isLeast hs).1))
      ((hospitalOffers_isLeast hs).2 (hmStep_fixed_iff.1 lo.1))
  · exact le_antisymm ((doctorOffers_isGreatest hs).2 (hmStep_fixed_iff.1 hi.1))
      (hi.2 _ (hmStep_fixed_iff.2 (doctorOffers_isGreatest hs).1))

end Market

end MathlibExt.GameTheory.Matching.Contracts
