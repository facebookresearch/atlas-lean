/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.FairDivision.PartialEFXAllocation
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Order.PiLex
import Mathlib.Order.Prod.Lex.Hom
import Mathlib.Tactic.Linarith

/-!
# EFX with at most `n - 2` unallocated goods

WORK IN PROGRESS
-/

set_option autoImplicit false

namespace MathlibExt.GameTheory.FairDivision.EFXFewUnallocatedGoods

open Finset

variable {ι γ α : Type*} [Fintype ι] [DecidableEq ι] [Fintype γ] [DecidableEq γ] [LinearOrder α]

section Core

variable (w : ι → Finset γ → α)

-- No agent strongly envies `S` in `X`.
private def Safe (X : ι → Finset γ) (S : Finset γ) : Prop :=
  ∀ a, ∀ x ∈ S, w a (S.erase x) ≤ w a (X a)

private def IsEFX (X : ι → Finset γ) : Prop := ∀ b : ι, Safe w X (X b)

-- Agent `a` envies `P ⊆ S` and nobody strongly envies `P`: `a` is a most envious agent of `S`.
private def Champ (X : ι → Finset γ) (a : ι) (S P : Finset γ) : Prop :=
  P ⊆ S ∧ w a (X a) < w a P ∧ Safe w X P

private def pool (X : ι → Finset γ) : Finset γ := univ \ univ.biUnion X

variable {w}

omit [DecidableEq ι] in
private theorem mem_pool {X : ι → Finset γ} {g : γ} : g ∈ pool X ↔ ∀ i, g ∉ X i := by
  simp [pool]

omit [DecidableEq ι] [Fintype γ] in
-- If some agent envies `S`, some agent is a most envious agent of `S`.
private theorem exists_champ (X : ι → Finset γ) (S : Finset γ) (h : ∃ a, w a (X a) < w a S) :
    ∃ a P, Champ w X a S P := by
  classical
  set E := (univ ×ˢ S.powerset).filter fun p : ι × Finset γ => w p.1 (X p.1) < w p.1 p.2
  obtain ⟨a, ha⟩ := h
  obtain ⟨⟨b, P⟩, hP, hmin⟩ := exists_min_image E (fun p => p.2.card)
    ⟨(a, S), by simp [E, ha]⟩
  simp only [E, mem_filter, mem_product, mem_univ, true_and, mem_powerset] at hP
  refine ⟨b, P, hP.1, hP.2, fun c x hx => ?_⟩
  by_contra hlt
  push Not at hlt
  have := hmin (c, P.erase x) (by
    simp only [E, mem_filter, mem_product, mem_univ, true_and, mem_powerset]
    exact ⟨(erase_subset x P).trans hP.1, hlt⟩)
  have h2 := card_erase_lt_of_mem hx
  simp only at this
  omega

variable (hw : ∀ i, StrictMono (w i))
include hw

omit [Fintype ι] [DecidableEq ι] [Fintype γ] in
-- A reallocation in which every bundle is safe, and every agent is either weakly better off or
-- envies no bundle, is EFX.
private theorem isEFX_of {X Y : ι → Finset γ} (hsafe : ∀ d, Safe w X (Y d))
    (hbetter : ∀ c, w c (X c) ≤ w c (Y c) ∨ ∀ d, w c (Y d) ≤ w c (Y c)) : IsEFX w Y := by
  intro d a x hx
  rcases hbetter a with h | h
  · exact (hsafe d a x hx).trans h
  · exact ((hw a).monotone (erase_subset x _)).trans (h d)

end Core

/-! ### The lexicographic potential -/

section Lex

variable {w : ι → Finset γ → α} (ord : ι ≃ Fin (Fintype.card ι))

private def phi (w : ι → Finset γ → α) (ord : ι ≃ Fin (Fintype.card ι)) (X : ι → Finset γ) :
    Fin (Fintype.card ι) → α :=
  fun k => w (ord.symm k) (X (ord.symm k))

-- If some agent `l` is strictly better off and every agent before `l` in the order is weakly
-- better off, the potential increases.
private theorem phi_lt {X Y : ι → Finset γ} {l : ι} (hl : w l (X l) < w l (Y l))
    (hbefore : ∀ c, ord c ≤ ord l → w c (X c) ≤ w c (Y c)) :
    toLex (phi w ord X) < toLex (phi w ord Y) := by
  classical
  set D := univ.filter fun k => phi w ord X k ≠ phi w ord Y k
  have hlD : ord l ∈ D := by
    refine mem_filter.2 ⟨mem_univ _, ?_⟩
    simp only [phi, Equiv.symm_apply_apply]
    exact hl.ne
  have hD : D.Nonempty := ⟨ord l, hlD⟩
  set k := D.min' hD
  have hk : k ∈ D := min'_mem D hD
  have hkl : k ≤ ord l := min'_le D _ hlD
  refine ⟨k, fun j hj => ?_, ?_⟩
  · by_contra hne
    exact absurd (min'_le D j (by simpa [D] using hne)) (not_le.2 hj)
  · have hne : phi w ord X k ≠ phi w ord Y k := (mem_filter.1 hk).2
    have hle : phi w ord X k ≤ phi w ord Y k :=
      hbefore (ord.symm k) (by simpa using hkl)
    exact lt_of_le_of_ne hle hne

end Lex

/-! ### Moving bundles along a chain of most envious agents -/

section Chain

variable {w : ι → Finset γ → α} (hw : ∀ i, StrictMono (w i))
include hw

private def Disj (X : ι → Finset γ) : Prop := ∀ i j, i ≠ j → Disjoint (X i) (X j)

-- Along a chain `a 0, a 1, …` in which `a (t + 1)` is a most envious agent of `X (a t) ∪ L t` for
-- `t < T`, with disjoint sets `L t` of unallocated goods, a repetition gives a cycle; moving the
-- bundles along it makes every agent of the cycle better off and keeps EFX.
private theorem exists_chain_cycle {X : ι → Finset γ} (hX : Disj X) (hefx : IsEFX w X)
    {a : ℕ → ι} {P L : ℕ → Finset γ} {T : ℕ}
    (hedge : ∀ t < T, Champ w X (a (t + 1)) (X (a t) ∪ L t) (P t))
    (hL : ∀ t < T, L t ⊆ pool X) (hLd : ∀ t < T, ∀ t' < T, t ≠ t' → Disjoint (L t) (L t'))
    (hrep : ∃ t, t ≤ T ∧ ∃ s < t, a s = a t) :
    ∃ Y, Disj Y ∧ IsEFX w Y ∧ (∀ c, w c (X c) ≤ w c (Y c)) ∧
      ∃ s t, s < t ∧ t ≤ T ∧ a t = a s ∧ (∀ r₁ < t, ∀ r₂ < t, a r₁ = a r₂ → r₁ = r₂) ∧
        ∀ r, s ≤ r → r < t → w (a (r + 1)) (X (a (r + 1))) < w (a (r + 1)) (Y (a (r + 1))) := by
  classical
  set t := Nat.find hrep with ht
  obtain ⟨htT, s, hst, has⟩ := Nat.find_spec hrep
  rw [← ht] at htT hst has
  have hinj : ∀ r₁ < t, ∀ r₂ < t, a r₁ = a r₂ → r₁ = r₂ := by
    intro r₁ h₁ r₂ h₂ h
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact Nat.find_min hrep h₂ ⟨by omega, r₁, hlt, h⟩
    · exact Nat.find_min hrep h₁ ⟨by omega, r₂, hlt, h.symm⟩
  -- The receivers `a (r + 1)`, `s ≤ r < t`, are distinct.
  have huniq : ∀ r₁ r₂, s ≤ r₁ → r₁ < t → s ≤ r₂ → r₂ < t → a (r₁ + 1) = a (r₂ + 1) →
      r₁ = r₂ := by
    intro r₁ r₂ h₁ h₁' h₂ h₂' h
    by_cases e₁ : r₁ + 1 = t <;> by_cases e₂ : r₂ + 1 = t
    · omega
    · rw [e₁, ← has] at h
      have := hinj s hst (r₂ + 1) (by omega) h
      omega
    · rw [e₂, ← has] at h
      have := hinj s hst (r₁ + 1) (by omega) h.symm
      omega
    · have := hinj (r₁ + 1) (by omega) (r₂ + 1) (by omega) h
      omega
  -- The receivers are the agents `a r`, `s ≤ r < t`.
  have hrecv : ∀ d, (∃ r, s ≤ r ∧ r < t ∧ a (r + 1) = d) ↔ ∃ r, s ≤ r ∧ r < t ∧ a r = d := by
    intro d
    constructor
    · rintro ⟨r, h₁, h₂, rfl⟩
      by_cases e : r + 1 = t
      · exact ⟨s, le_rfl, hst, by rw [has, ← e]⟩
      · exact ⟨r + 1, by omega, by omega, rfl⟩
    · rintro ⟨r, h₁, h₂, rfl⟩
      by_cases e : r = s
      · subst e
        exact ⟨t - 1, by omega, by omega, by rw [show t - 1 + 1 = t by omega, has]⟩
      · exact ⟨r - 1, by omega, by omega, by rw [show r - 1 + 1 = r by omega]⟩
  let Y : ι → Finset γ := fun d =>
    if h : ∃ r, s ≤ r ∧ r < t ∧ a (r + 1) = d then P (Nat.find h) else X d
  have hYr : ∀ r, s ≤ r → r < t → Y (a (r + 1)) = P r := by
    intro r h₁ h₂
    have h : ∃ r', s ≤ r' ∧ r' < t ∧ a (r' + 1) = a (r + 1) := ⟨r, h₁, h₂, rfl⟩
    simp only [Y, h, ↓reduceDIte]
    obtain ⟨h₁', h₂', h₃'⟩ := Nat.find_spec h
    rw [huniq _ _ h₁' h₂' h₁ h₂ h₃']
  have hYo : ∀ d, (¬ ∃ r, s ≤ r ∧ r < t ∧ a (r + 1) = d) → Y d = X d := by
    intro d h
    simp only [Y, h, ↓reduceDIte]
  have hPsub : ∀ r, r < t → P r ⊆ X (a r) ∪ L r := fun r hr => (hedge r (by omega)).1
  have hpoolX : ∀ r, r < t → ∀ c, Disjoint (L r) (X c) := fun r hr c =>
    Finset.disjoint_left.2 fun g hg hgc => (mem_pool.1 (hL r (by omega) hg)) c hgc
  refine ⟨Y, ?_, ?_, ?_, s, t, hst, htT, has.symm, hinj, fun r h₁ h₂ => ?_⟩
  · -- Disjointness.
    intro d d' hdd
    by_cases hd : ∃ r, s ≤ r ∧ r < t ∧ a (r + 1) = d <;>
      by_cases hd' : ∃ r, s ≤ r ∧ r < t ∧ a (r + 1) = d'
    · obtain ⟨r, h₁, h₂, rfl⟩ := hd
      obtain ⟨r', h₁', h₂', rfl⟩ := hd'
      rw [hYr r h₁ h₂, hYr r' h₁' h₂']
      have hrr : r ≠ r' := fun e => hdd (by rw [e])
      have har : a r ≠ a r' := fun e => hrr (hinj r (by omega) r' (by omega) e)
      refine Finset.disjoint_of_subset_left (hPsub r (by omega))
        (Finset.disjoint_of_subset_right (hPsub r' (by omega)) ?_)
      rw [Finset.disjoint_union_left, Finset.disjoint_union_right, Finset.disjoint_union_right]
      exact ⟨⟨hX _ _ har, (hpoolX r' (by omega) _).symm⟩,
        hpoolX r (by omega) _, hLd r (by omega) r' (by omega) hrr⟩
    · obtain ⟨r, h₁, h₂, rfl⟩ := hd
      rw [hYr r h₁ h₂, hYo d' hd']
      have hd'r : a r ≠ d' := fun e => hd' ((hrecv d').2 ⟨r, h₁, h₂, e⟩)
      refine Finset.disjoint_of_subset_left (hPsub r (by omega)) ?_
      rw [Finset.disjoint_union_left]
      exact ⟨hX _ _ hd'r, hpoolX r (by omega) _⟩
    · obtain ⟨r', h₁', h₂', rfl⟩ := hd'
      rw [hYo d hd, hYr r' h₁' h₂']
      have hdr : d ≠ a r' := fun e => hd ((hrecv d).2 ⟨r', h₁', h₂', e.symm⟩)
      refine Finset.disjoint_of_subset_right (hPsub r' (by omega)) ?_
      rw [Finset.disjoint_union_right]
      exact ⟨hX _ _ hdr, (hpoolX r' (by omega) _).symm⟩
    · rw [hYo d hd, hYo d' hd']
      exact hX _ _ hdd
  · -- EFX.
    refine isEFX_of hw (X := X) (fun d => ?_) (fun c => Or.inl ?_)
    · by_cases hd : ∃ r, s ≤ r ∧ r < t ∧ a (r + 1) = d
      · obtain ⟨r, h₁, h₂, rfl⟩ := hd
        rw [hYr r h₁ h₂]
        exact (hedge r (by omega)).2.2
      · rw [hYo d hd]
        exact hefx d
    · by_cases hc : ∃ r, s ≤ r ∧ r < t ∧ a (r + 1) = c
      · obtain ⟨r, h₁, h₂, rfl⟩ := hc
        rw [hYr r h₁ h₂]
        exact (hedge r (by omega)).2.1.le
      · rw [hYo c hc]
  · intro c
    by_cases hc : ∃ r, s ≤ r ∧ r < t ∧ a (r + 1) = c
    · obtain ⟨r, h₁, h₂, rfl⟩ := hc
      rw [hYr r h₁ h₂]
      exact (hedge r (by omega)).2.1.le
    · rw [hYo c hc]
  · rw [hYr r h₁ h₂]
    exact (hedge r (by omega)).2.1

end Chain

/-! ### Improvements -/

section Improve

variable {w : ι → Finset γ → α} (hw : ∀ i, StrictMono (w i))
include hw

omit [DecidableEq ι] in
-- Every agent has a most envious agent for its bundle and any unallocated good.
private theorem exists_champs (X : ι → Finset γ) :
    ∃ (ch : ι → γ → ι) (CP : ι → γ → Finset γ),
      ∀ c g, g ∈ pool X → Champ w X (ch c g) (X c ∪ {g}) (CP c g) := by
  classical
  have : ∀ c g, ∃ a P, g ∈ pool X → Champ w X a (X c ∪ {g}) P := by
    intro c g
    by_cases hg : g ∈ pool X
    · have hgc : g ∉ X c := mem_pool.1 hg c
      obtain ⟨a, P, h⟩ := exists_champ X (X c ∪ {g}) ⟨c, hw c (Finset.ssubset_iff_subset_ne.2
        ⟨subset_union_left, fun e => hgc (e ▸ mem_union_right _ (mem_singleton_self g))⟩)⟩
      exact ⟨a, P, fun _ => h⟩
    · exact ⟨c, ∅, fun h => absurd h hg⟩
  choose ch CP h using this
  exact ⟨ch, CP, h⟩

omit hw [DecidableEq ι] in
-- Distinct unallocated goods `u 0, u 1, …`.
private theorem exists_enum (X : ι → Finset γ) (hne : (pool X).Nonempty) :
    ∃ u : ℕ → γ, (∀ t, u t ∈ pool X) ∧
      ∀ t₁ < (pool X).card, ∀ t₂ < (pool X).card, u t₁ = u t₂ → t₁ = t₂ := by
  classical
  obtain ⟨g0, hg0⟩ := hne
  let e := (pool X).equivFin.symm
  refine ⟨fun t => if h : t < (pool X).card then (e ⟨t, h⟩ : γ) else g0, fun t => ?_, ?_⟩
  · simp only
    split_ifs
    · exact (e _).2
    · exact hg0
  · intro t₁ h₁ t₂ h₂ h
    simp only [h₁, h₂, ↓reduceDIte] at h
    have := e.injective (Subtype.ext h)
    simpa using congrArg Fin.val this

-- The source's Lemma 12(2): with at least `n - 1` unallocated goods and an agent `j` envying an
-- agent `i`, some agent other than `i` can be made better off without making anyone worse off.
private theorem exists_improve_of_envy (hn : 2 ≤ Fintype.card ι) {X : ι → Finset γ}
    (hX : Disj X) (hefx : IsEFX w X) (hcard : Fintype.card ι - 1 ≤ (pool X).card) {i j : ι}
    (hji : j ≠ i) (henvy : w j (X j) < w j (X i)) :
    ∃ Y, Disj Y ∧ IsEFX w Y ∧ (∀ c, w c (X c) ≤ w c (Y c)) ∧
      ∃ l, l ≠ i ∧ w l (X l) < w l (Y l) := by
  classical
  set n := Fintype.card ι
  obtain ⟨ch, CP, hch⟩ := exists_champs hw X
  obtain ⟨u, hu, huinj⟩ := exists_enum X (card_pos.1 (by omega))
  let a : ℕ → ι := fun t => Nat.rec i (fun t at' => if t = 0 then j else ch at' (u (t - 1))) t
  have ha0 : a 0 = i := rfl
  have ha1 : a 1 = j := rfl
  have haS : ∀ t, a (t + 2) = ch (a (t + 1)) (u t) := fun t => rfl
  let P : ℕ → Finset γ := fun t => if t = 0 then X i else CP (a t) (u (t - 1))
  let L : ℕ → Finset γ := fun t => if t = 0 then ∅ else {u (t - 1)}
  have hedge : ∀ t < n, Champ w X (a (t + 1)) (X (a t) ∪ L t) (P t) := by
    intro t ht
    rcases Nat.eq_zero_or_pos t with rfl | hpos
    · simp only [ha1, ha0, P, L, ↓reduceIte, union_empty]
      exact ⟨subset_rfl, henvy, hefx i⟩
    · obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
      simp only [P, L, add_eq_zero, one_ne_zero, and_false, ↓reduceIte, add_tsub_cancel_right]
      rw [show t' + 1 + 1 = t' + 2 by omega, haS]
      exact hch _ _ (hu t')
  have hL : ∀ t < n, L t ⊆ pool X := by
    intro t _
    simp only [L]
    split_ifs
    · exact empty_subset _
    · exact singleton_subset_iff.2 (hu _)
  have hLd : ∀ t < n, ∀ t' < n, t ≠ t' → Disjoint (L t) (L t') := by
    intro t ht t' ht' htt
    simp only [L]
    split_ifs with h1 h2 h2
    · exact disjoint_empty_left _
    · exact disjoint_empty_left _
    · exact disjoint_empty_right _
    · rw [disjoint_singleton]
      intro e
      have := huinj _ (by omega) _ (by omega) e
      omega
  have hrep : ∃ t, t ≤ n ∧ ∃ s < t, a s = a t := by
    obtain ⟨x, y, hxy, h⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun k : Fin (n + 1) => a k)
      (by simp [n])
    rcases lt_or_gt_of_ne (Fin.val_injective.ne hxy) with hlt | hlt
    · exact ⟨y, by omega, x, hlt, h⟩
    · exact ⟨x, by omega, y, hlt, h.symm⟩
  obtain ⟨Y, hY, hefxY, hle, s, t, hst, htn, hts, hinj, hstrict⟩ :=
    exists_chain_cycle hw hX hefx hedge hL hLd hrep
  refine ⟨Y, hY, hefxY, hle, ?_⟩
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · exact ⟨a 1, by rw [ha1]; exact hji, hstrict 0 le_rfl hst⟩
  · refine ⟨a (t - 1 + 1), ?_, hstrict (t - 1) (by omega) (by omega)⟩
    rw [show t - 1 + 1 = t by omega, hts, ← ha0]
    intro e
    have := hinj s hst 0 (by omega) e
    omega

end Improve

end MathlibExt.GameTheory.FairDivision.EFXFewUnallocatedGoods
