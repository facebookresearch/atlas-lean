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
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Tactic.Linarith

/-!
# EFX with at most `n - 2` unallocated goods

For `n ≥ 2` agents with monotone valuations, some partial EFX allocation leaves at most `n - 2`
goods unallocated, and no agent envies the unallocated goods
(`exists_efx_card_unallocatedPool_le`).

## Main results

* `exists_efx_card_unallocatedPool_le`: EFX with at most `n - 2` unallocated goods.

## Implementation notes

The proof follows Mahara's proof of his Theorem 2, in a form driven by maximality. Ties are broken
by the number of goods, which gives strictly monotone valuations, and an EFX partial allocation
`X` maximizes the values of the agents lexicographically, for a fixed order of the agents.

Call an agent `a` a champion of a set `S` (`Champ`) when it envies some `P ⊆ S` that no agent
envies after the removal of any one good. Mahara's most envious agents of `S` are champions in this
sense, and the proof needs only this property; if some agent envies `S`, a smallest envied subset
of `S`, over all agents, gives a champion (`exists_champ`).
* If some agent envies the unallocated goods, a champion of them takes such a `P`: a Pareto
  improvement (Mahara's Lemma 11).
* If at least `n - 1` goods are unallocated, follow from the last agent `a 0` in the order the
  champions `a (t + 1)` of `X (a t) ∪ {u t}` for distinct unallocated goods `u t`. If an agent
  repeats, moving the bundles along the cycle is a Pareto improvement (Mahara's Lemma 8,
  `exists_chain_cycle`). Otherwise the chain passes through all the agents, and the last agent
  takes the bundle it likes most among the sets `P t` and the bundles `X (a t)`, `t ≥ 1`: either
  the chain shifts up to that bundle (Mahara's Case 1), or, when it is `P 0`, the agent `a 1` now
  envies `a 0` and Mahara's Lemma 12(2) applies (Case 2). In both cases every agent but the last
  one is weakly better off and some agent but the last one strictly, so the potential increases.

## References

* R. Mahara, *Extension of additive valuations to general valuations on the existence of EFX*,
  Mathematics of Operations Research 49(2) (2024); numbering of arXiv:2107.09901v2 (the version
  read): §3, Theorem 2.
* B. Berger, A. Cohen, M. Feldman and A. Fiat, *Almost full EFX exists for four agents*, AAAI 2022;
  numbering of arXiv:2102.10654v2 (the version read): Theorem 4.1.
-/

set_option autoImplicit false

namespace MathlibExt.GameTheory.FairDivision.EFXFewUnallocatedGoods

open Finset

variable {ι γ α : Type*} [Fintype ι] [Fintype γ] [DecidableEq γ] [LinearOrder α]

section Core

variable (w : ι → Finset γ → α)

-- No agent strongly envies `S` in `X`.
private def Safe (X : ι → Finset γ) (S : Finset γ) : Prop :=
  ∀ a, ∀ x ∈ S, w a (S.erase x) ≤ w a (X a)

private def IsEFX (X : ι → Finset γ) : Prop := ∀ b : ι, Safe w X (X b)

-- Agent `a` envies `P ⊆ S` and nobody strongly envies `P`: `a` is a champion of `S`.
private def Champ (X : ι → Finset γ) (a : ι) (S P : Finset γ) : Prop :=
  P ⊆ S ∧ w a (X a) < w a P ∧ Safe w X P

private def pool (X : ι → Finset γ) : Finset γ := univ \ univ.biUnion X

variable {w}

private theorem mem_pool {X : ι → Finset γ} {g : γ} : g ∈ pool X ↔ ∀ i, g ∉ X i := by
  simp [pool]

omit [Fintype ι] [Fintype γ] in
-- If some agent envies `S`, some agent is a champion of `S`.
private theorem exists_champ [Finite ι] (X : ι → Finset γ) (S : Finset γ)
    (h : ∃ a, w a (X a) < w a S) :
    ∃ a P, Champ w X a S P := by
  classical
  have := Fintype.ofFinite ι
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

omit [Fintype ι] [Fintype γ] in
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

omit [Fintype γ] [DecidableEq γ] in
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

/-! ### Moving bundles along a chain of champions -/

section Chain

variable {w : ι → Finset γ → α} (hw : ∀ i, StrictMono (w i))
include hw

private def Disj (X : ι → Finset γ) : Prop := ∀ i j, i ≠ j → Disjoint (X i) (X j)

-- Along a chain `a 0, a 1, …` in which `a (t + 1)` is a champion of `X (a t) ∪ L t` for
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

-- For every agent and every unallocated good, the agent's bundle with the good has a champion.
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

omit hw in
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
  let a : ℕ → ι := fun t =>
    Nat.rec (motive := fun _ => ι) i (fun t at' => if t = 0 then j else ch at' (u (t - 1))) t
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

omit hw in
-- A reallocation in which every bundle comes from one old bundle and some unallocated goods, with
-- distinct old bundles and disjoint unallocated goods, is a partial allocation.
private theorem disj_of_src {X Y : ι → Finset γ} (hX : Disj X) (src : ι → ι) (lab : ι → Finset γ)
    (hsub : ∀ c, Y c ⊆ X (src c) ∪ lab c) (hlab : ∀ c, lab c ⊆ pool X)
    (hsrc : Function.Injective src) (hlabd : ∀ c c', c ≠ c' → Disjoint (lab c) (lab c')) :
    Disj Y := by
  intro c c' hcc
  have hp : ∀ c d, Disjoint (lab c) (X d) := fun c d =>
    Finset.disjoint_left.2 fun g hg hgd => (mem_pool.1 (hlab c hg)) d hgd
  refine Finset.disjoint_of_subset_left (hsub c) (Finset.disjoint_of_subset_right (hsub c') ?_)
  rw [Finset.disjoint_union_left, Finset.disjoint_union_right, Finset.disjoint_union_right]
  exact ⟨⟨hX _ _ (hsrc.ne hcc), (hp c' _).symm⟩, hp c _, hlabd c c' hcc⟩

-- The source's Theorem 2: with at least `n - 1` unallocated goods, the lexicographic potential
-- can be increased.
private theorem exists_lex_gt (hn : 2 ≤ Fintype.card ι) (ord : ι ≃ Fin (Fintype.card ι))
    {X : ι → Finset γ} (hX : Disj X) (hefx : IsEFX w X)
    (hcard : Fintype.card ι - 1 ≤ (pool X).card) :
    ∃ Y, Disj Y ∧ IsEFX w Y ∧ toLex (phi w ord X) < toLex (phi w ord Y) := by
  classical
  let n := Fintype.card ι
  have hn_def : n = Fintype.card ι := rfl
  have hpareto : ∀ Y, (∀ c, w c (X c) ≤ w c (Y c)) → (∃ l, w l (X l) < w l (Y l)) →
      toLex (phi w ord X) < toLex (phi w ord Y) := fun Y hle ⟨l, hl⟩ =>
    phi_lt ord hl fun c _ => hle c
  -- The last agent in the order.
  set z : ι := ord.symm ⟨n - 1, by omega⟩ with hz
  have hlast : ∀ Y, (∀ c, c ≠ z → w c (X c) ≤ w c (Y c)) →
      (∃ l, l ≠ z ∧ w l (X l) < w l (Y l)) → toLex (phi w ord X) < toLex (phi w ord Y) := by
    rintro Y hle ⟨l, hlz, hl⟩
    refine phi_lt ord hl fun c hc => hle c fun hcz => ?_
    have h1 : ord z = ⟨n - 1, by omega⟩ := by simp [hz]
    have h3 : (ord l : ℕ) ≠ n - 1 := fun e => hlz (ord.injective (by rw [h1]; exact Fin.ext e))
    have h4 := (ord l).2
    rw [hcz, h1] at hc
    have : n - 1 ≤ (ord l : ℕ) := hc
    omega
  obtain ⟨ch, CP, hch⟩ := exists_champs hw X
  obtain ⟨u, hu, huinj⟩ := exists_enum X (card_pos.1 (by omega))
  let a : ℕ → ι := fun t => Nat.rec (motive := fun _ => ι) z (fun t at' => ch at' (u t)) t
  have ha0 : a 0 = z := rfl
  have haS : ∀ t, a (t + 1) = ch (a t) (u t) := fun t => rfl
  let P : ℕ → Finset γ := fun t => CP (a t) (u t)
  have hedge : ∀ t < n - 1, Champ w X (a (t + 1)) (X (a t) ∪ {u t}) (P t) := fun t _ => by
    rw [haS]
    exact hch _ _ (hu t)
  by_cases hrep : ∃ t, t ≤ n - 1 ∧ ∃ s < t, a s = a t
  · -- A cycle gives a Pareto improvement.
    obtain ⟨Y, hY, hefxY, hle, s, t, hst, -, -, -, hstrict⟩ :=
      exists_chain_cycle hw hX hefx (L := fun t => {u t}) hedge
        (fun t _ => singleton_subset_iff.2 (hu t))
        (fun t ht t' ht' htt => disjoint_singleton.2 fun e =>
          htt (huinj _ (by omega) _ (by omega) e)) hrep
    exact ⟨Y, hY, hefxY, hpareto Y hle ⟨_, hstrict s le_rfl hst⟩⟩
  push Not at hrep
  -- Otherwise `a 0, …, a (n - 1)` are all the agents.
  have hinj : ∀ t₁ < n, ∀ t₂ < n, a t₁ = a t₂ → t₁ = t₂ := by
    intro t₁ h₁ t₂ h₂ h
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact hrep t₂ (by omega) t₁ hlt h
    · exact hrep t₁ (by omega) t₂ hlt h.symm
  have hsurj : ∀ c, ∃ t < n, a t = c := by
    have hbij : Function.Bijective (fun k : Fin n => a k) := by
      rw [Fintype.bijective_iff_injective_and_card]
      exact ⟨fun x y h => Fin.ext (hinj x x.2 y y.2 h), by simp [n]⟩
    intro c
    obtain ⟨k, hk⟩ := hbij.2 c
    exact ⟨k, k.2, hk⟩
  choose idx hidx hidxa using hsurj
  have hidx_a : ∀ t < n, idx (a t) = t := fun t ht => hinj _ (hidx _) _ ht (hidxa _)
  have ha1z : a 1 ≠ z := fun e => by
    have := hinj 1 (by omega) 0 (by omega) (e.trans ha0.symm)
    omega
  -- The bundle `Z` that the last agent likes most among the candidates.
  set cand : Finset (Finset γ) := (range (n - 1)).image P ∪ (Ico 1 n).image (fun t => X (a t))
    with hcand
  have hPc : ∀ t < n - 1, P t ∈ cand := fun t ht =>
    mem_union_left _ (mem_image.2 ⟨t, mem_range.2 ht, rfl⟩)
  have hXc : ∀ t, 1 ≤ t → t < n → X (a t) ∈ cand := fun t h1 h2 =>
    mem_union_right _ (mem_image.2 ⟨t, mem_Ico.2 ⟨h1, h2⟩, rfl⟩)
  obtain ⟨Z, hZc, hZmax⟩ := exists_max_image cand (w z) ⟨P 0, hPc 0 (by omega)⟩
  -- The source's Case 1: `Z` comes from the bundle of `a i` with `i ≥ 1`.
  have hcase1 : ∀ i E, 1 ≤ i → i < n → Z ⊆ X (a i) ∪ E → E ⊆ pool X → (∀ t < i, u t ∉ E) →
      Safe w X Z → ∃ Y, Disj Y ∧ IsEFX w Y ∧ toLex (phi w ord X) < toLex (phi w ord Y) := by
    intro i E hi1 hi2 hZsub hE hEu hZsafe
    let Y : ι → Finset γ := fun c =>
      if idx c = 0 then Z else if idx c ≤ i then P (idx c - 1) else X c
    let src : ι → ι := fun c =>
      if idx c = 0 then a i else if idx c ≤ i then a (idx c - 1) else c
    let lab : ι → Finset γ := fun c =>
      if idx c = 0 then E else if idx c ≤ i then {u (idx c - 1)} else ∅
    have hY : Disj Y := by
      refine disj_of_src hX src lab (fun c => ?_) (fun c => ?_) (fun c c' h => ?_)
        (fun c c' hcc => ?_)
      · simp only [Y, src, lab]
        split_ifs with h0 h1
        · exact hZsub
        · exact (hedge _ (by omega)).1
        · exact subset_union_left
      · simp only [lab]
        split_ifs
        · exact hE
        · exact singleton_subset_iff.2 (hu _)
        · exact empty_subset _
      · have hc := hidxa c
        have hc' := hidxa c'
        have hk := hidx c
        have hk' := hidx c'
        simp only [src] at h
        rw [← hc, ← hc']
        congr 1
        split_ifs at h with h0 h1 h0' h1' h0' h1'
        all_goals first
          | omega
          | (have := hinj _ (by omega) _ (by omega) h; omega)
          | (have := hinj _ (by omega) _ (by omega) (hc ▸ h); omega)
          | (have := hinj _ (by omega) _ (by omega) (h.trans hc'.symm); omega)
          | (have := hinj _ (by omega) _ (by omega) ((hc.trans h).trans hc'.symm); omega)
      · simp only [lab]
        have hk : idx c ≠ idx c' := fun e => hcc (by rw [← hidxa c, ← hidxa c', e])
        split_ifs with h0 h1 h0' h1' h0' h1'
        all_goals first
          | exact disjoint_empty_left _
          | exact disjoint_empty_right _
          | (exfalso; omega)
          | exact Finset.disjoint_singleton_right.2 (hEu _ (by omega))
          | exact Finset.disjoint_singleton_left.2 (hEu _ (by omega))
          | exact Finset.disjoint_singleton.2 fun e => hk (by
              have := huinj (idx c - 1) (by omega) (idx c' - 1) (by omega) e
              omega)
    have hYz : Y z = Z := by simp [Y, ← ha0, hidx_a 0 (by omega)]
    have hYk : ∀ k, 1 ≤ k → k ≤ i → Y (a k) = P (k - 1) := fun k h1 h2 => by
      have : idx (a k) = k := hidx_a k (by omega)
      have h0 : k ≠ 0 := by omega
      simp only [Y, this, h0, h2, ↓reduceIte]
    have hYo : ∀ c, i < idx c → Y c = X c := fun c h => by
      have h0 : idx c ≠ 0 := by omega
      have h1 : ¬ idx c ≤ i := by omega
      simp only [Y, h0, h1, ↓reduceIte]
    have hefxY : IsEFX w Y := by
      refine isEFX_of hw (X := X) (fun d => ?_) (fun c => ?_)
      · rw [← hidxa d]
        rcases Nat.eq_zero_or_pos (idx d) with h0 | hpos
        · rw [h0, ha0, hYz]
          exact hZsafe
        · by_cases hle : idx d ≤ i
          · rw [hYk _ hpos hle]
            exact (hedge _ (by omega)).2.2
          · rw [hYo _ (by rw [hidx_a _ (hidx d)]; omega)]
            exact hefx _
      · rcases Nat.eq_zero_or_pos (idx c) with h0 | hpos
        · -- The last agent envies no bundle.
          refine Or.inr fun d => ?_
          have hcz : c = z := by rw [← hidxa c, h0, ha0]
          rw [hcz, hYz, ← hidxa d]
          rcases Nat.eq_zero_or_pos (idx d) with h0' | hpos'
          · rw [h0', ha0, hYz]
          · by_cases hle : idx d ≤ i
            · rw [hYk _ hpos' hle]
              exact hZmax _ (hPc _ (by omega))
            · rw [hYo _ (by rw [hidx_a _ (hidx d)]; omega)]
              exact hZmax _ (hXc _ hpos' (hidx d))
        · refine Or.inl ?_
          rw [← hidxa c]
          by_cases hle : idx c ≤ i
          · rw [hYk _ hpos hle]
            have := (hedge (idx c - 1) (by omega)).2.1
            rw [show idx c - 1 + 1 = idx c by omega] at this
            exact this.le
          · rw [hYo _ (by rw [hidx_a _ (hidx c)]; omega)]
    refine ⟨Y, hY, hefxY, hlast Y (fun c hcz => ?_) ⟨a 1, ha1z, ?_⟩⟩
    · have hpos : 0 < idx c := Nat.pos_of_ne_zero fun h0 => hcz (by rw [← hidxa c, h0, ha0])
      rw [← hidxa c]
      by_cases hle : idx c ≤ i
      · rw [hYk _ hpos hle]
        have := (hedge (idx c - 1) (by omega)).2.1
        rw [show idx c - 1 + 1 = idx c by omega] at this
        exact this.le
      · rw [hYo _ (by rw [hidx_a _ (hidx c)]; omega)]
    · rw [hYk 1 le_rfl hi1]
      exact (hedge 0 (by omega)).2.1
  -- The cases of `Z`.
  simp only [cand, mem_union, mem_image, mem_range, mem_Ico] at hZc
  rcases hZc with ⟨i, hi, rfl⟩ | ⟨i, ⟨hi1, hi2⟩, rfl⟩
  · rcases Nat.eq_zero_or_pos i with rfl | hpos
    · -- The source's Case 2: `Z = P 0`. Give it to the last agent.
      have h01 := (hedge 0 (by omega))
      simp only [zero_add] at h01
      rw [ha0] at h01
      obtain ⟨hP0, hP0env, hP0safe⟩ := h01
      let Y' := Function.update X z (P 0)
      have hY'z : Y' z = P 0 := by simp [Y']
      have hY'o : ∀ c, c ≠ z → Y' c = X c := fun c h => by simp [Y', h]
      have hY' : Disj Y' := by
        refine disj_of_src hX id (fun c => if c = z then {u 0} else ∅) (fun c => ?_)
          (fun c => ?_) Function.injective_id (fun c c' hcc => ?_)
        · by_cases hc : c = z
          · rw [hc, hY'z]
            simpa using hP0
          · rw [hY'o c hc]
            simp [hc]
        · split_ifs
          · exact singleton_subset_iff.2 (hu 0)
          · exact empty_subset _
        · split_ifs with h1 h2 h2
          · exact absurd (h1.trans h2.symm) hcc
          · exact disjoint_empty_right _
          · exact disjoint_empty_left _
          · exact disjoint_empty_left _
      have hefxY' : IsEFX w Y' := by
        refine isEFX_of hw (X := X) (fun d => ?_) (fun c => ?_)
        · by_cases hd : d = z
          · rw [hd, hY'z]
            exact hP0safe
          · rw [hY'o d hd]
            exact hefx d
        · by_cases hc : c = z
          · refine Or.inr fun d => ?_
            rw [hc, hY'z]
            by_cases hd : d = z
            · rw [hd, hY'z]
            · rw [hY'o d hd, ← hidxa d]
              have hpos : 0 < idx d := Nat.pos_of_ne_zero fun h0 => hd (by
                rw [← hidxa d, h0, ha0])
              exact hZmax _ (hXc _ hpos (hidx d))
          · exact Or.inl (by rw [hY'o c hc])
      have hval : ∀ c, c ≠ z → w c (X c) ≤ w c (Y' c) := fun c hc => by rw [hY'o c hc]
      by_cases hsub : X z ⊆ P 0
      · by_cases heq : P 0 = X z
        · -- `a 1` envies `z` in `X`: the source's Lemma 12.
          rw [heq] at hP0env
          obtain ⟨Y, hY, hefxY, hle, l, -, hl⟩ :=
            exists_improve_of_envy hw hn hX hefx hcard ha1z hP0env
          exact ⟨Y, hY, hefxY, hpareto Y hle ⟨l, hl⟩⟩
        · -- The last agent is better off: a Pareto improvement.
          have hlt : w z (X z) < w z (P 0) :=
            hw z (Finset.ssubset_iff_subset_ne.2 ⟨hsub, Ne.symm heq⟩)
          refine ⟨Y', hY', hefxY', hpareto Y' (fun c => ?_) ⟨z, by rw [hY'z]; exact hlt⟩⟩
          by_cases hc : c = z
          · rw [hc, hY'z]
            exact hlt.le
          · exact hval c hc
      · -- In `Y'`, at least `n - 1` goods are unallocated and `a 1` envies `z`: Lemma 12.
        obtain ⟨x, hxz, hxP⟩ := Finset.not_subset.1 hsub
        have hcard' : Fintype.card ι - 1 ≤ (pool Y').card := by
          have hsubset : insert x ((pool X).erase (u 0)) ⊆ pool Y' := by
            intro g hg
            rw [mem_pool]
            intro c hgc
            rcases mem_insert.1 hg with rfl | hg'
            · by_cases hc : c = z
              · rw [hc, hY'z] at hgc
                exact hxP hgc
              · rw [hY'o c hc] at hgc
                exact Finset.disjoint_left.1 (hX z c (Ne.symm hc)) hxz hgc
            · obtain ⟨hgu, hgp⟩ := mem_erase.1 hg'
              by_cases hc : c = z
              · rw [hc, hY'z] at hgc
                rcases mem_union.1 (hP0 hgc) with h | h
                · exact mem_pool.1 hgp z h
                · exact hgu (mem_singleton.1 h)
              · rw [hY'o c hc] at hgc
                exact mem_pool.1 hgp c hgc
          have hxnot : x ∉ (pool X).erase (u 0) := fun h =>
            mem_pool.1 (mem_of_mem_erase h) z hxz
          have := card_le_card hsubset
          rw [card_insert_of_notMem hxnot, card_erase_of_mem (hu 0)] at this
          have hpos : 0 < (pool X).card := card_pos.2 ⟨u 0, hu 0⟩
          omega
        have henvy : w (a 1) (Y' (a 1)) < w (a 1) (Y' z) := by
          rw [hY'o _ ha1z, hY'z]
          exact hP0env
        obtain ⟨Y, hY, hefxY, hle, l, hlz, hl⟩ :=
          exists_improve_of_envy hw hn hY' hefxY' hcard' ha1z henvy
        exact ⟨Y, hY, hefxY, hlast Y (fun c hc => (hval c hc).trans (hle c))
          ⟨l, hlz, (hval l hlz).trans_lt hl⟩⟩
    · exact hcase1 i {u i} hpos (by omega) (hedge i hi).1 (singleton_subset_iff.2 (hu i))
        (fun t ht e => by
          have := huinj _ (by omega) _ (by omega) (mem_singleton.1 e)
          omega) (hedge i hi).2.2
  · exact hcase1 i ∅ hi1 hi2 (by rw [union_empty]) (empty_subset _) (fun _ _ h => by simp at h)
      (hefx _)


-- An agent envying the pool takes a smallest subset of it that some agent envies: a Pareto
-- improvement.
private theorem exists_improve_of_envies_pool {X : ι → Finset γ} (hX : Disj X)
    (hefx : IsEFX w X) {i : ι} (hi : w i (X i) < w i (pool X)) :
    ∃ Y, Disj Y ∧ IsEFX w Y ∧ (∀ c, w c (X c) ≤ w c (Y c)) ∧ ∃ l, w l (X l) < w l (Y l) := by
  classical
  obtain ⟨k, P, hPsub, hPenv, hPsafe⟩ := exists_champ X (pool X) ⟨i, hi⟩
  let Y := Function.update X k P
  have hYk : Y k = P := by simp [Y]
  have hYo : ∀ c, c ≠ k → Y c = X c := fun c h => by simp [Y, h]
  have hval : ∀ c, w c (X c) ≤ w c (Y c) := fun c => by
    by_cases hc : c = k
    · rw [hc, hYk]
      exact hPenv.le
    · rw [hYo c hc]
  refine ⟨Y, ?_, ?_, hval, k, by rw [hYk]; exact hPenv⟩
  · refine disj_of_src hX id (fun c => if c = k then P else ∅) (fun c => ?_) (fun c => ?_)
      Function.injective_id (fun c c' hcc => ?_)
    · by_cases hc : c = k
      · rw [hc, hYk]
        simp
      · rw [hYo c hc]
        simp [hc]
    · split_ifs
      · exact hPsub
      · exact empty_subset _
    · split_ifs with h1 h2 h2
      · exact absurd (h1.trans h2.symm) hcc
      · exact disjoint_empty_right _
      · exact disjoint_empty_left _
      · exact disjoint_empty_left _
  · refine isEFX_of hw (X := X) (fun d => ?_) (fun c => Or.inl (hval c))
    by_cases hd : d = k
    · rw [hd, hYk]
      exact hPsafe
    · rw [hYo d hd]
      exact hefx d

end Improve

/-! ### EFX with few unallocated goods -/

open scoped NNReal in
open PartialEFXAllocation in
/-- **EFX with at most `n - 2` unallocated goods.** Let there be $n \ge 2$ agents with monotone
valuations $v_i : 2^M \to \mathbb{R}_{\ge 0}$, $v_i(\emptyset) = 0$, on a finite set $M$ of goods.
Then there is a partial EFX allocation $X$, one of some of the goods, such that
* at most $n - 2$ goods are unallocated, and
* no agent envies the set $P$ of unallocated goods: $v_i(X_i) \ge v_i(P)$ for every agent $i$.

Here valuations are a `ValuationProfile`, allocations are `PartialAllocation`s, the unallocated
goods are `unallocatedPool`, envying them is `EnviesPool` and EFX is `partialEFXPredicate`.

Source's version: Mahara states this for general monotone valuations; Berger, Cohen, Feldman and
Fiat earlier proved it for nice cancelable valuations, which include additive ones.

Source: R. Mahara, *Extension of additive valuations to general valuations on the existence of
EFX*, Mathematics of Operations Research 49(2) (2024), 1263–1277; numbering of arXiv:2107.09901v2
(the version read), <https://arxiv.org/abs/2107.09901>: §2.2–§2.3 and §3, Definition 7,
Lemmas 8, 11 and 12 and Theorem 2 (pp. 7–11). B. Berger, A. Cohen, M. Feldman and A. Fiat,
*Almost full EFX exists for four agents*, Proceedings of the AAAI Conference on Artificial
Intelligence 36(5) (2022), 4826–4833; numbering of arXiv:2102.10654v2 (the version read):
Lemma 2.4, Lemma 3.5 and Theorem 4.1 (pp. 6–13). -/
public theorem exists_efx_card_unallocatedPool_le {ι γ : Type*} [Fintype ι] [Fintype γ]
    [DecidableEq γ] (hn : 2 ≤ Fintype.card ι) (v : ValuationProfile ι γ) :
    ∃ X : PartialAllocation ι γ, (partialEFXPredicate v X).val ∧
      (unallocatedPool X).card ≤ Fintype.card ι - 2 ∧ ∀ i, ¬ EnviesPool v X i := by
  classical
  -- Break ties by the number of goods: a strictly monotone refinement of `v`.
  let w : ι → Finset γ → ℝ≥0 ×ₗ ℕ := fun i S => toLex (v.val i S, S.card)
  have hw : ∀ i, StrictMono (w i) := fun i S T h => by
    refine Prod.Lex.toLex_lt_toLex.2 ?_
    rcases (v.2.1 i h.le).lt_or_eq with hlt | heq
    · exact Or.inl hlt
    · exact Or.inr ⟨heq, card_lt_card h⟩
  have hvw : ∀ i S T, v.val i T < v.val i S → w i T < w i S := fun i S T h =>
    Prod.Lex.toLex_lt_toLex.2 (Or.inl h)
  have hwv : ∀ i S T, w i S ≤ w i T → v.val i S ≤ v.val i T := fun i S T h => by
    by_contra hlt
    push Not at hlt
    exact absurd h (not_le.2 (hvw i S T hlt))
  let ord := Fintype.equivFin ι
  set E := (univ : Finset (ι → Finset γ)).filter fun X => Disj X ∧ IsEFX w X
  have hE0 : (fun _ : ι => (∅ : Finset γ)) ∈ E := by
    simp only [E, mem_filter, mem_univ, true_and]
    exact ⟨fun _ _ _ => disjoint_empty_left _, fun _ _ x hx => absurd hx (notMem_empty x)⟩
  obtain ⟨X, hXE, hmax⟩ := exists_max_image E (fun X => toLex (phi w ord X)) ⟨_, hE0⟩
  simp only [E, mem_filter, mem_univ, true_and] at hXE hmax
  obtain ⟨hX, hefx⟩ := hXE
  have hnoenvy : ∀ i, ¬ w i (X i) < w i (pool X) := by
    intro i hi
    obtain ⟨Y, hY, hefxY, hle, l, hl⟩ := exists_improve_of_envies_pool hw hX hefx hi
    exact absurd (hmax Y ⟨hY, hefxY⟩) (not_le.2 (phi_lt ord hl fun c _ => hle c))
  have hcard : (pool X).card ≤ Fintype.card ι - 2 := by
    by_contra h
    push Not at h
    obtain ⟨Y, hY, hefxY, hlt⟩ := exists_lex_gt hw hn ord hX hefx (by omega)
    exact absurd (hmax Y ⟨hY, hefxY⟩) (not_le.2 hlt)
  refine ⟨⟨X, fun i j h => hX i j h⟩, ?_, hcard, fun i hi => hnoenvy i (hvw i _ _ hi)⟩
  exact (partialEFXPredicate v _).property.2 fun a b x hx => hwv a _ _ (hefx b a x hx)

end MathlibExt.GameTheory.FairDivision.EFXFewUnallocatedGoods
