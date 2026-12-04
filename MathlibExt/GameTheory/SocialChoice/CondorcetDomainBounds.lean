/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GameTheory.SocialChoice.CondorcetDomain
public import Mathlib.Data.Set.Card
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases

/-!
# Bounds for Condorcet domains

Three general facts about Condorcet domains (`IsCondorcetDomain`):

* `isCondorcetDomain_pair`: any two strict orders on any type form a Condorcet domain. This is
  elementary: in an odd electorate casting only two ballot types, one type is cast by a strict
  majority (`majorityPrefers_iff_of_majority_ballot`), and strict majority is that order.
* `not_isCondorcetDomain_of_cyclic_triple`: a domain containing three orders whose
  restrictions to three alternatives `a, b, c` are `abc`, `bca` and `cab` is not a Condorcet
  domain, on any type of alternatives: the three-voter profile of those orders has
  `a` beating `b`, `b` beating `c`, and `a` not beating `c`. This is the three-ballot
  Condorcet example (Nisan 2007, §9.2.1); its extension to orders on further alternatives is
  proved here.
* `card_singlePeakedOrders`: there are `2 ^ n` single-peaked strict orders on the axis
  `Fin (n + 1)`. These are the orders in Black's single-peaked domain; Karpov et al. (2026),
  §1, recall its size. With Black's theorem that odd majorities are transitive when every
  ballot is single-peaked on a common axis (`isCondorcetDomain_of_singlePeaked`),
  `exists_isCondorcetDomain_ncard_two_pow` gives a Condorcet domain of size `2 ^ n` on `n + 1`
  alternatives. The count is structural: the alternative ranked last
  by a single-peaked order is an endpoint of the axis (`isRankedLast_zero_or_last`); deleting it
  leaves a single-peaked order on the remaining alternatives (`isSinglePeaked_restrictSuccAbove`),
  and ranking either endpoint last below a single-peaked order of the others gives a
  single-peaked order (`isSinglePeaked_extendLast`). These maps are inverse
  (`singlePeakedLastEquiv`), so the orders on `n + 2` alternatives split into two copies of
  those on `n + 1` (`singlePeakedOrdersEquivSum`).

These are lower-bound and obstruction tools only; nothing here concerns the maximum size of a
Condorcet domain.

Sources: D. Black, *On the Rationale of Group Decision-making* (1948), for single-peaked
preferences on a common axis and their majority property. A. Karpov, K. Markström, S. Riis and
B. Zhou, *Improved lower bounds for the maximum size of Condorcet domains* (2026),
arXiv:2601.07336, §1, recall the size of Black's domain; §2 defines Condorcet domains.
For the three-ballot paradox see N. Nisan, *Introduction to mechanism design (for computer
scientists)*, in *Algorithmic Game Theory* (2007), §9.2.1.
-/

@[expose] public section

namespace MathlibExt.Order

/-- On a finite type there are finitely many strict total orders. -/
instance StrictTotalOrder.finite {α : Type*} [Finite α] : Finite (StrictTotalOrder α) :=
  Finite.of_injective (fun r : StrictTotalOrder α => r.lt) fun _ _ h => StrictTotalOrder.ext h

end MathlibExt.Order

namespace MathlibExt.GameTheory.SocialChoice

open MathlibExt.Order (StrictTotalOrder)
open ArrowWanted (Profile)
open CondorcetCycle (MajorityPrefers supporters)

/-! ## Two orders -/

/-- If a set `T` of voters casting the ballot `t` is a strict majority, then pairwise strict
majority is exactly `t`. -/
theorem majorityPrefers_iff_of_majority_ballot {X V : Type*} [Fintype V] (P : Profile X V)
    (t : StrictTotalOrder X) (T : Finset V) (hT : ∀ i ∈ T, P i = t)
    (hcard : Fintype.card V < 2 * T.card) (a b : X) :
    MajorityPrefers P a b ↔ t.lt a b := by
  classical
  constructor
  · intro h
    by_contra hn
    have hsub : supporters P a b ⊆ Tᶜ := by
      intro i hi
      rw [mem_supporters] at hi
      rw [Finset.mem_compl]
      intro hiT
      rw [hT i hiT] at hi
      exact hn hi
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_compl] at h1
    have h2 := Finset.card_le_univ T
    unfold MajorityPrefers at h
    omega
  · intro h
    have hsub : T ⊆ supporters P a b := fun i hi => by
      rw [mem_supporters, hT i hi]
      exact h
    have h1 := Finset.card_le_card hsub
    unfold MajorityPrefers
    omega

/-- **Two orders form a Condorcet domain.** For any strict orders `r` and `s` on any type, every
odd profile casting only `r` and `s` has a transitive strict majority. -/
theorem isCondorcetDomain_pair {X : Type*} (r s : StrictTotalOrder X) :
    IsCondorcetDomain ({r, s} : Set (StrictTotalOrder X)) := by
  classical
  intro n hn P hP a b c hab hbc
  -- One of the two ballot types has a strict majority and determines every comparison.
  set R : Finset (Fin n) := Finset.univ.filter fun i => P i = r with hRdef
  have hR : ∀ i ∈ R, P i = r := fun i hi => (Finset.mem_filter.mp hi).2
  have hRc : ∀ i ∈ Rᶜ, P i = s := by
    intro i hi
    have hne : P i ≠ r := fun h => (Finset.mem_compl.mp hi) (Finset.mem_filter.mpr ⟨by simp, h⟩)
    rcases hP i with h | h
    · exact absurd h hne
    · exact h
  obtain ⟨k, rfl⟩ := hn
  have hle : R.card ≤ 2 * k + 1 := (Finset.card_le_univ R).trans (Fintype.card_fin _).le
  by_cases hmaj : 2 * k + 1 < 2 * R.card
  · have key := majorityPrefers_iff_of_majority_ballot P r R hR (by rwa [Fintype.card_fin])
    rw [key] at hab hbc ⊢
    exact r.trans hab hbc
  · have hc : 2 * k + 1 < 2 * Rᶜ.card := by
      rw [Finset.card_compl, Fintype.card_fin]
      omega
    have key := majorityPrefers_iff_of_majority_ballot P s Rᶜ hRc (by rwa [Fintype.card_fin])
    rw [key] at hab hbc ⊢
    exact s.trans hab hbc

/-! ## A cyclic triple -/

/-- **A cyclic triple is an obstruction.** If a domain contains orders `r₁`, `r₂`, `r₃` ranking
three alternatives `a, b, c` as `abc`, `bca` and `cab` respectively, it is not a Condorcet
domain, whatever the other alternatives. The three-ballot profile is Condorcet's example
(Nisan 2007, §9.2.1); the extension to orders on further alternatives is proved here. -/
theorem not_isCondorcetDomain_of_cyclic_triple {X : Type*} {D : Set (StrictTotalOrder X)}
    {r₁ r₂ r₃ : StrictTotalOrder X} (h₁ : r₁ ∈ D) (h₂ : r₂ ∈ D) (h₃ : r₃ ∈ D) {a b c : X}
    (h₁ab : r₁.lt a b) (h₁bc : r₁.lt b c) (h₂bc : r₂.lt b c) (h₂ca : r₂.lt c a)
    (h₃ca : r₃.lt c a) (h₃ab : r₃.lt a b) : ¬ IsCondorcetDomain D := by
  classical
  intro hD
  have asymm : ∀ (r : StrictTotalOrder X) {x y : X}, r.lt x y → ¬ r.lt y x :=
    fun r _ _ h h' => r.irrefl _ (r.trans h h')
  let P : Profile X (Fin 3) := ![r₁, r₂, r₃]
  have hP : ∀ i, P i ∈ D := by
    intro i
    fin_cases i
    exacts [h₁, h₂, h₃]
  have sab : supporters P a b = {0, 2} := by
    ext i
    rw [mem_supporters]
    fin_cases i
    · simpa [P] using h₁ab
    · simpa [P] using asymm r₂ (r₂.trans h₂bc h₂ca)
    · simpa [P] using h₃ab
  have sbc : supporters P b c = {0, 1} := by
    ext i
    rw [mem_supporters]
    fin_cases i
    · simpa [P] using h₁bc
    · simpa [P] using h₂bc
    · simpa [P] using asymm r₃ (r₃.trans h₃ca h₃ab)
  have sac : supporters P a c = {0} := by
    ext i
    rw [mem_supporters]
    fin_cases i
    · simpa [P] using r₁.trans h₁ab h₁bc
    · simpa [P] using asymm r₂ h₂ca
    · simpa [P] using asymm r₃ h₃ca
  have hab : MajorityPrefers P a b := by
    unfold MajorityPrefers
    rw [sab]
    decide
  have hbc : MajorityPrefers P b c := by
    unfold MajorityPrefers
    rw [sbc]
    decide
  have hac : ¬ MajorityPrefers P a c := by
    unfold MajorityPrefers
    rw [sac]
    decide
  exact hac (hD 3 (by decide) P hP a b c hab hbc)

/-! ## Counting single-peaked orders -/

/-- Strict orders on the axis `Fin m` that are single-peaked. -/
abbrev SinglePeakedOrders (m : ℕ) :=
  {r : StrictTotalOrder (Fin m) // IsSinglePeaked (fun _ : Unit => r)}

/-- `e` is ranked last by `r`. -/
def IsRankedLast {α : Type*} (r : StrictTotalOrder α) (e : α) : Prop :=
  ∀ x, x ≠ e → r.lt x e

/-- A single ballot on `Fin m` is single-peaked exactly when it has a peak `p` and strictly
prefers the nearer alternative in every pair on the same side of `p`. -/
theorem isSinglePeaked_unit_iff {m : ℕ} (r : StrictTotalOrder (Fin m)) :
    IsSinglePeaked (fun _ : Unit => r) ↔ ∃ p : Fin m,
      (∀ a b, a < b → b ≤ p → r.lt b a) ∧ ∀ a b, p ≤ a → a < b → r.lt a b :=
  ⟨fun h => h (), fun h _ => h⟩

/-- **The last alternative is an endpoint.** A single-peaked order on `Fin (n + 2)` ranks `0`
or `Fin.last` last. -/
theorem isRankedLast_zero_or_last {n : ℕ} (r : StrictTotalOrder (Fin (n + 2)))
    (hr : IsSinglePeaked (fun _ : Unit => r)) :
    IsRankedLast r 0 ∨ IsRankedLast r (Fin.last _) := by
  obtain ⟨q, hl, hrt⟩ := (isSinglePeaked_unit_iff r).mp hr
  have h0l : (0 : Fin (n + 2)) ≠ Fin.last _ := by
    simp [Fin.ext_iff]
  rcases r.total h0l with h | h
  · right
    intro x hx
    have hxl : x < Fin.last _ := lt_of_le_of_ne (Fin.le_last x) hx
    by_cases hqx : q ≤ x
    · exact hrt x _ hqx hxl
    · by_cases hx0 : x = 0
      · exact hx0 ▸ h
      · have h0x : (0 : Fin (n + 2)) < x := Fin.pos_iff_ne_zero.mpr hx0
        exact r.trans (hl 0 x h0x (le_of_lt (not_le.mp hqx))) h
  · left
    intro x hx
    have h0x : (0 : Fin (n + 2)) < x := Fin.pos_iff_ne_zero.mpr hx
    by_cases hxq : x ≤ q
    · exact hl 0 x h0x hxq
    · by_cases hxl : x = Fin.last _
      · exact hxl ▸ h
      · exact r.trans (hrt x _ (le_of_lt (not_le.mp hxq))
          (lt_of_le_of_ne (Fin.le_last x) hxl)) h

/-- The order of the alternatives other than `e`, relabeled by `e.succAbove`. -/
def restrictSuccAbove {n : ℕ} (r : StrictTotalOrder (Fin (n + 2))) (e : Fin (n + 2)) :
    StrictTotalOrder (Fin (n + 1)) where
  lt a b := r.lt (e.succAbove a) (e.succAbove b)
  irrefl _ := r.irrefl _
  trans h₁ h₂ := r.trans h₁ h₂
  total h := r.total fun h' => h (Fin.succAbove_right_injective h')

/-- The order of `Fin (n + 2)` ranking `e` last, and ranking the other alternatives, relabeled
by `e.succAbove`, as `s` does. -/
def extendLast {n : ℕ} (s : StrictTotalOrder (Fin (n + 1))) (e : Fin (n + 2)) :
    StrictTotalOrder (Fin (n + 2)) where
  lt x y := (x ≠ e ∧ y = e) ∨ ∃ a b, e.succAbove a = x ∧ e.succAbove b = y ∧ s.lt a b
  irrefl x := by
    rintro (⟨h₁, h₂⟩ | ⟨a, b, ha, hb, hab⟩)
    · exact h₁ h₂
    · rw [← hb] at ha
      exact s.irrefl a (Fin.succAbove_right_injective ha ▸ hab)
  trans := by
    rintro x y z (⟨hx, rfl⟩ | ⟨a, b, rfl, rfl, hab⟩) (⟨hy, rfl⟩ | ⟨b', c, hb', rfl, hbc⟩)
    · exact absurd rfl hy
    · exact absurd hb' (Fin.succAbove_ne _ _)
    · exact Or.inl ⟨Fin.succAbove_ne _ _, rfl⟩
    · exact Or.inr ⟨a, c, rfl, rfl, s.trans hab (Fin.succAbove_right_injective hb' ▸ hbc)⟩
  total := by
    intro x y hxy
    by_cases hy : y = e
    · exact Or.inl (Or.inl ⟨hy ▸ hxy, hy⟩)
    by_cases hx : x = e
    · exact Or.inr (Or.inl ⟨hy, hx⟩)
    obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq hx
    obtain ⟨b, rfl⟩ := Fin.exists_succAbove_eq hy
    have hab : a ≠ b := fun h => hxy (h ▸ rfl)
    rcases s.total hab with h | h
    · exact Or.inl (Or.inr ⟨a, b, rfl, rfl, h⟩)
    · exact Or.inr (Or.inr ⟨b, a, rfl, rfl, h⟩)

/-- In the extension of `s` by the alternative `e`, every other alternative ranks above `e`. -/
theorem isRankedLast_extendLast {n : ℕ} (s : StrictTotalOrder (Fin (n + 1)))
    (e : Fin (n + 2)) : IsRankedLast (extendLast s e) e :=
  fun _ hx => Or.inl ⟨hx, rfl⟩

/-- Removing the added alternative `e` from `extendLast s e` recovers the order `s`. -/
theorem restrictSuccAbove_extendLast {n : ℕ} (s : StrictTotalOrder (Fin (n + 1)))
    (e : Fin (n + 2)) : restrictSuccAbove (extendLast s e) e = s := by
  ext a b
  change ((e.succAbove a ≠ e ∧ e.succAbove b = e) ∨
    ∃ a' b', e.succAbove a' = e.succAbove a ∧ e.succAbove b' = e.succAbove b ∧ s.lt a' b') ↔ _
  constructor
  · rintro (⟨-, h⟩ | ⟨a', b', ha, hb, h⟩)
    · exact absurd h (Fin.succAbove_ne _ _)
    · rwa [Fin.succAbove_right_injective ha, Fin.succAbove_right_injective hb] at h
  · exact fun h => Or.inr ⟨a, b, rfl, rfl, h⟩

/-- If `e` is ranked last in `r`, deleting it and then adding it back at the bottom recovers `r`. -/
theorem extendLast_restrictSuccAbove {n : ℕ} (r : StrictTotalOrder (Fin (n + 2)))
    (e : Fin (n + 2)) (he : IsRankedLast r e) : extendLast (restrictSuccAbove r e) e = r := by
  ext x y
  change ((x ≠ e ∧ y = e) ∨ ∃ a b, e.succAbove a = x ∧ e.succAbove b = y ∧
    r.lt (e.succAbove a) (e.succAbove b)) ↔ r.lt x y
  by_cases hy : y = e
  · subst hy
    constructor
    · rintro (⟨hx, -⟩ | ⟨a, b, -, hb, -⟩)
      · exact he x hx
      · exact absurd hb (Fin.succAbove_ne _ _)
    · intro h
      exact Or.inl ⟨fun hx => r.irrefl _ (hx ▸ h), rfl⟩
  by_cases hx : x = e
  · subst hx
    constructor
    · rintro (⟨h, -⟩ | ⟨a, b, ha, -, -⟩)
      · exact absurd rfl h
      · exact absurd ha (Fin.succAbove_ne _ _)
    · intro h
      exact absurd (r.trans h (he y hy)) (r.irrefl _)
  obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq hx
  obtain ⟨b, rfl⟩ := Fin.exists_succAbove_eq hy
  constructor
  · rintro (⟨-, h⟩ | ⟨a', b', ha, hb, h⟩)
    · exact absurd h hy
    · rwa [ha, hb] at h
  · exact fun h => Or.inr ⟨a, b, rfl, rfl, h⟩

/-- Deleting an alternative ranked last keeps an order single-peaked. -/
theorem isSinglePeaked_restrictSuccAbove {n : ℕ} (r : StrictTotalOrder (Fin (n + 2)))
    (e : Fin (n + 2)) (hr : IsSinglePeaked (fun _ : Unit => r)) (he : IsRankedLast r e) :
    IsSinglePeaked (fun _ : Unit => restrictSuccAbove r e) := by
  obtain ⟨q, hl, hrt⟩ := (isSinglePeaked_unit_iff r).mp hr
  have hqe : q ≠ e := by
    rintro rfl
    obtain ⟨x, hx⟩ : ∃ x : Fin (n + 2), x ≠ q := by
      by_cases h : q = 0
      · exact ⟨Fin.last _, fun h' => by simp [h, Fin.ext_iff] at h'⟩
      · exact ⟨0, fun h' => h h'.symm⟩
    have hqx : r.lt q x := by
      rcases lt_or_gt_of_ne hx with h | h
      · exact hl x q h le_rfl
      · exact hrt q x le_rfl h
    exact r.irrefl _ (r.trans hqx (he x hx))
  obtain ⟨q', rfl⟩ := Fin.exists_succAbove_eq hqe
  refine (isSinglePeaked_unit_iff _).mpr ⟨q', fun a b hab hb => ?_, fun a b ha hab => ?_⟩
  · exact hl _ _ (Fin.strictMono_succAbove e hab) (Fin.succAbove_le_succAbove_iff.mpr hb)
  · exact hrt _ _ (Fin.succAbove_le_succAbove_iff.mpr ha) (Fin.strictMono_succAbove e hab)

/-- Ranking an endpoint last below a single-peaked order of the other alternatives gives a
single-peaked order. -/
theorem isSinglePeaked_extendLast {n : ℕ} (s : StrictTotalOrder (Fin (n + 1)))
    (e : Fin (n + 2)) (he : e = 0 ∨ e = Fin.last _) (hs : IsSinglePeaked (fun _ : Unit => s)) :
    IsSinglePeaked (fun _ : Unit => extendLast s e) := by
  obtain ⟨q', hl, hrt⟩ := (isSinglePeaked_unit_iff s).mp hs
  have hqe : e.succAbove q' ≠ e := Fin.succAbove_ne _ _
  refine (isSinglePeaked_unit_iff _).mpr ⟨e.succAbove q', fun x y hxy hy => ?_,
    fun x y hx hxy => ?_⟩
  · by_cases hxe : x = e
    · exact Or.inl ⟨fun h => (ne_of_gt hxy) (h.trans hxe.symm), hxe⟩
    by_cases hye : y = e
    · exfalso
      subst hye
      rcases he with h | h
      · exact absurd (h ▸ hxy) (Fin.not_lt_zero x)
      · exact hqe (le_antisymm (h ▸ Fin.le_last _) (h ▸ hy))
    obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq hxe
    obtain ⟨b, rfl⟩ := Fin.exists_succAbove_eq hye
    exact Or.inr ⟨b, a, rfl, rfl, hl a b (Fin.succAbove_lt_succAbove_iff.mp hxy)
      (Fin.succAbove_le_succAbove_iff.mp hy)⟩
  · by_cases hye : y = e
    · exact Or.inl ⟨ne_of_lt (hye ▸ hxy), hye⟩
    by_cases hxe : x = e
    · exfalso
      subst hxe
      rcases he with h | h
      · exact hqe (le_antisymm (h ▸ hx) (h ▸ Fin.zero_le _))
      · exact absurd (h ▸ hxy) (not_lt.mpr (Fin.le_last y))
    obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq hxe
    obtain ⟨b, rfl⟩ := Fin.exists_succAbove_eq hye
    exact Or.inr ⟨a, b, rfl, rfl, hrt a b (Fin.succAbove_le_succAbove_iff.mp hx)
      (Fin.succAbove_lt_succAbove_iff.mp hxy)⟩

/-- **Deleting the last alternative.** For an endpoint `e` of the axis, the single-peaked
orders on `Fin (n + 2)` ranking `e` last correspond one to one with the single-peaked orders on
the other `n + 1` alternatives. -/
def singlePeakedLastEquiv (n : ℕ) (e : Fin (n + 2)) (he : e = 0 ∨ e = Fin.last _) :
    {r : SinglePeakedOrders (n + 2) // IsRankedLast r.1 e} ≃ SinglePeakedOrders (n + 1) where
  toFun r := ⟨restrictSuccAbove r.1.1 e, isSinglePeaked_restrictSuccAbove r.1.1 e r.1.2 r.2⟩
  invFun s := ⟨⟨extendLast s.1 e, isSinglePeaked_extendLast s.1 e he s.2⟩,
    isRankedLast_extendLast s.1 e⟩
  left_inv r := Subtype.ext (Subtype.ext (extendLast_restrictSuccAbove r.1.1 e r.2))
  right_inv s := Subtype.ext (restrictSuccAbove_extendLast s.1 e)

open Classical in
/-- **Two choices per step.** Splitting by whether `0` or `Fin.last` is ranked last, the
single-peaked orders on `n + 2` alternatives are two copies of those on `n + 1`. -/
noncomputable def singlePeakedOrdersEquivSum (n : ℕ) :
    SinglePeakedOrders (n + 2) ≃ SinglePeakedOrders (n + 1) ⊕ SinglePeakedOrders (n + 1) :=
  (Equiv.sumCompl fun r : SinglePeakedOrders (n + 2) => IsRankedLast r.1 0).symm.trans <|
    Equiv.sumCongr (singlePeakedLastEquiv n 0 (Or.inl rfl)) <|
      (Equiv.subtypeEquivRight fun r => by
        constructor
        · intro h
          exact (isRankedLast_zero_or_last r.1 r.2).resolve_left h
        · intro h h0
          have h0l : (0 : Fin (n + 2)) ≠ Fin.last _ := by simp [Fin.ext_iff]
          exact r.1.irrefl _ (r.1.trans (h 0 h0l) (h0 _ h0l.symm))).trans
        (singlePeakedLastEquiv n (Fin.last _) (Or.inr rfl))

/-- There is exactly one single-peaked strict order on a one-alternative axis. -/
theorem card_singlePeakedOrders_one : Nat.card (SinglePeakedOrders 1) = 1 := by
  rw [Nat.card_eq_one_iff_unique]
  refine ⟨⟨fun r s => Subtype.ext (StrictTotalOrder.ext ?_)⟩, ⟨⟨⟨fun _ _ => False,
    fun _ h => h, fun h _ => h.elim, fun {a b} h => absurd (Subsingleton.elim a b) h⟩,
    (isSinglePeaked_unit_iff _).mpr ⟨0,
      fun a b hab _ => absurd hab (by simp [Subsingleton.elim a b]),
      fun a b _ hab => absurd hab (by simp [Subsingleton.elim a b])⟩⟩⟩⟩
  funext a b
  have hab : a = b := Subsingleton.elim a b
  subst hab
  exact propext ⟨fun h => absurd h (r.1.irrefl a), fun h => absurd h (s.1.irrefl a)⟩

/-- **Counting single-peaked orders.** There are `2 ^ n` single-peaked strict orders on the axis
`Fin (n + 1)`, the size of Black's domain as recalled by Karpov et al. (2026), §1. -/
theorem card_singlePeakedOrders (n : ℕ) : Nat.card (SinglePeakedOrders (n + 1)) = 2 ^ n := by
  -- Deleting the bottom-ranked endpoint gives two copies of the shorter-axis orders.
  induction n with
  | zero => exact card_singlePeakedOrders_one
  | succ n ih =>
    rw [Nat.card_congr (singlePeakedOrdersEquivSum n), Nat.card_sum, ih, pow_succ, mul_two]

/-- On `n + 1` alternatives there exists a Condorcet domain of cardinality `2 ^ n`. -/
theorem exists_isCondorcetDomain_ncard_two_pow (n : ℕ) :
    ∃ D : Set (StrictTotalOrder (Fin (n + 1))), IsCondorcetDomain D ∧ D.ncard = 2 ^ n := by
  refine ⟨{r | IsSinglePeaked (fun _ : Unit => r)},
    isCondorcetDomain_of_singlePeaked fun r hr => hr, ?_⟩
  rw [← Nat.card_coe_set_eq]
  exact card_singlePeakedOrders n

end MathlibExt.GameTheory.SocialChoice
