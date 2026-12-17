/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.Perm
public import Mathlib.Logic.Equiv.Fintype
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Perfect matchings of a finite set, revealed one pair at a time

A perfect matching of a finset `F` of a finite type `α` is represented by a permutation of `α`
that is a fixed-point-free involution on `F` and the identity off `F` (`matchingsOn F`). For
`h ∈ F`, the matchings that pair `h` with a given `h' ∈ F` correspond, by `τ ↦ τ * swap h h'`,
to the matchings of `F` with `h` and `h'` removed; and the number of matchings of a finset
depends only on its cardinality. So under the uniform matching of `F`, the partner of `h` is
uniform on the other points of `F`, and given that partner the rest is a uniform matching of the
remaining points.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.PerfectMatching

open Finset

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- **Perfect matchings of a finite set.** For a finite set `F` in a finite type `α`, the
permutations `τ` of `α` such that, for every `a ∈ F`, `τ a ∈ F`, `τ a ≠ a` and `τ (τ a) = a`, and
`τ a = a` for every `a ∉ F`: the perfect matchings of `F`, as permutations.

Source: introduced here. -/
def matchingsOn (F : Finset α) : Finset (Equiv.Perm α) :=
  univ.filter fun τ => (∀ a ∈ F, τ a ∈ F ∧ τ a ≠ a ∧ τ (τ a) = a) ∧ ∀ a ∉ F, τ a = a

theorem mem_matchingsOn {F : Finset α} {τ : Equiv.Perm α} :
    τ ∈ matchingsOn F ↔ (∀ a ∈ F, τ a ∈ F ∧ τ a ≠ a ∧ τ (τ a) = a) ∧ ∀ a ∉ F, τ a = a := by
  simp [matchingsOn]

/-- **A finite set with two points removed.** For a finite set `F` and points `h, h'`, the set
`F ∖ {h, h'}`.

Source: introduced here. -/
abbrev erase₂ (F : Finset α) (h h' : α) : Finset α := (F.erase h).erase h'

-- Removing a pair: if `τ` matches `F` and pairs `h` with `h'`, then `τ * swap h h'` matches
-- `F` with `h, h'` removed.
theorem mul_swap_mem_matchingsOn_erase₂ {F : Finset α} {τ : Equiv.Perm α} {h h' : α}
    (hτ : τ ∈ matchingsOn F) (hh : h ∈ F) (hτh : τ h = h') :
    τ * Equiv.swap h h' ∈ matchingsOn (erase₂ F h h') := by
  rw [mem_matchingsOn] at hτ ⊢
  obtain ⟨hin, hout⟩ := hτ
  obtain ⟨hh'F, hne, hinv⟩ := hin h hh
  rw [hτh] at hh'F hne hinv
  have hτh' : τ h' = h := hinv
  refine ⟨fun a ha => ?_, fun a ha => ?_⟩
  · simp only [mem_erase] at ha
    obtain ⟨hah', hah, haF⟩ := ha
    obtain ⟨hτaF, hτa, hτinv⟩ := hin a haF
    have h1 : τ a ≠ h := fun e => hah' (by rw [← hτh, ← e, hτinv])
    have h2 : τ a ≠ h' := fun e => hah (by rw [← hτh', ← e, hτinv])
    simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hah hah',
      Equiv.swap_apply_of_ne_of_ne h1 h2]
    exact ⟨by simp [h1, h2, hτaF], hτa, hτinv⟩
  · simp only [mem_erase, not_and_or, not_not] at ha
    simp only [Equiv.Perm.mul_apply]
    by_cases hah' : a = h'
    · subst hah'; rw [Equiv.swap_apply_right, hτh]
    · by_cases hah : a = h
      · subst hah; rw [Equiv.swap_apply_left, hτh']
      · have haF : a ∉ F := by tauto
        rw [Equiv.swap_apply_of_ne_of_ne hah hah', hout a haF]

-- Adding a pair: if `τ'` matches `F` with `h, h'` removed, `h ≠ h'` both in `F`, then
-- `τ' * swap h h'` matches `F` and pairs `h` with `h'`.
theorem mul_swap_mem_matchingsOn_of_erase₂ {F : Finset α} {τ' : Equiv.Perm α} {h h' : α}
    (hτ' : τ' ∈ matchingsOn (erase₂ F h h')) (hh : h ∈ F) (hh' : h' ∈ F) (hne : h' ≠ h) :
    τ' * Equiv.swap h h' ∈ matchingsOn F ∧ (τ' * Equiv.swap h h') h = h' := by
  rw [mem_matchingsOn] at hτ' ⊢
  obtain ⟨hin, hout⟩ := hτ'
  have hfh : τ' h = h := hout h (by simp)
  have hfh' : τ' h' = h' := hout h' (by simp)
  have hval : (τ' * Equiv.swap h h') h = h' := by
    simp [Equiv.Perm.mul_apply, hfh']
  refine ⟨⟨fun a ha => ?_, fun a ha => ?_⟩, hval⟩
  · by_cases hah : a = h
    · subst hah
      refine ⟨by rw [hval]; exact hh', by rw [hval]; exact hne, ?_⟩
      rw [hval]; simp [Equiv.Perm.mul_apply, hfh]
    · by_cases hah' : a = h'
      · subst hah'
        have hv : (τ' * Equiv.swap h a) a = h := by simp [Equiv.Perm.mul_apply, hfh]
        exact ⟨by rw [hv]; exact hh, by rw [hv]; exact Ne.symm hne, by rw [hv, hval]⟩
      · have haF : a ∈ erase₂ F h h' := by simp [hah, hah', ha]
        obtain ⟨hτaF, hτa, hτinv⟩ := hin a haF
        simp only [mem_erase] at hτaF
        obtain ⟨h2, h1, hτF⟩ := hτaF
        simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hah hah',
          Equiv.swap_apply_of_ne_of_ne h1 h2]
        exact ⟨hτF, hτa, hτinv⟩
  · have hah : a ≠ h := fun e => ha (e ▸ hh)
    have hah' : a ≠ h' := fun e => ha (e ▸ hh')
    simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hah hah']
    exact hout a (by simp [ha])

/-- The number of matchings of a finset depends only on its cardinality. -/
private theorem card_matchingsOn_congr {F G : Finset α} (hFG : F.card = G.card) :
    (matchingsOn F).card = (matchingsOn G).card := by
  have e0 : {x // x ∈ F} ≃ {x // x ∈ G} :=
    Fintype.equivOfCardEq (by simpa using hFG)
  set e : Equiv.Perm α := Equiv.extendSubtype e0 with he
  have hmapF : ∀ a, a ∈ F → e a ∈ G := fun a ha => Equiv.extendSubtype_mem e0 a ha
  have hmapFc : ∀ a, a ∉ F → e a ∉ G := fun a ha => Equiv.extendSubtype_not_mem e0 a ha
  have hiff : ∀ a, e a ∈ G ↔ a ∈ F := fun a =>
    ⟨fun h => by by_contra h'; exact hmapFc a h' h, hmapF a⟩
  have hiff' : ∀ b, e.symm b ∈ F ↔ b ∈ G := fun b => by
    rw [← hiff, Equiv.apply_symm_apply]
  have key : ∀ {F G : Finset α} (e : Equiv.Perm α), (∀ b, e.symm b ∈ F ↔ b ∈ G) →
      ∀ τ ∈ matchingsOn F, e * τ * e⁻¹ ∈ matchingsOn G := by
    intro F G e he τ hτ
    rw [mem_matchingsOn] at hτ ⊢
    obtain ⟨hin, hout⟩ := hτ
    refine ⟨fun b hb => ?_, fun b hb => ?_⟩
    · have hb' := (he b).mpr hb
      obtain ⟨h1, h2, h3⟩ := hin _ hb'
      simp only [Equiv.Perm.mul_apply, Equiv.Perm.inv_def, Equiv.symm_apply_apply]
      refine ⟨?_, fun hc => h2 ?_, ?_⟩
      · rw [← he, Equiv.symm_apply_apply]; exact h1
      · have := congrArg e.symm hc
        rwa [Equiv.symm_apply_apply] at this
      · rw [h3, Equiv.apply_symm_apply]
    · have hb' : e.symm b ∉ F := fun h => hb ((he b).mp h)
      simp only [Equiv.Perm.mul_apply, Equiv.Perm.inv_def]
      rw [hout _ hb', Equiv.apply_symm_apply]
  refine card_nbij' (fun τ => e * τ * e⁻¹) (fun τ => e⁻¹ * τ * e)
    (fun τ hτ => key e hiff' τ hτ) (fun τ hτ => ?_) (fun τ _ => by simp [mul_assoc])
    (fun τ _ => by simp [mul_assoc])
  have := key e⁻¹ (fun b => by simpa [Equiv.Perm.inv_def] using (hiff b)) τ hτ
  simpa using this

/-- **Revealing one pair of a perfect matching.** Let $\alpha$ be a finite type and
$F \subseteq \alpha$. Call a permutation $\tau$ of $\alpha$ a perfect matching of $F$ when, for
every $a \in F$, $\tau(a) \in F$, $\tau(a) \ne a$ and $\tau(\tau(a)) = a$, and $\tau$ fixes every
point outside $F$ (`matchingsOn`). Let $h \in F$ and let $g$ map the permutations of $\alpha$ to an
additive commutative monoid. Then
$\sum_\tau g(\tau) = \sum_{h'} \sum_{\tau'} g(\tau' \circ (h\ h'))$, where $\tau$ runs over the
perfect matchings of $F$, $h'$ over $F \setminus \{h\}$, $\tau'$ over the perfect matchings of
$F \setminus \{h, h'\}$, and $(h\ h')$ is the transposition of $h$ and $h'$.

Source: derived here: a perfect matching of $F$ is given by the partner $h'$ of $h$ and a perfect
matching of the other points. -/
theorem sum_matchingsOn_eq {β : Type*} [AddCommMonoid β] {F : Finset α} {h : α} (hh : h ∈ F)
    (g : Equiv.Perm α → β) :
    ∑ τ ∈ matchingsOn F, g τ =
      ∑ h' ∈ F.erase h, ∑ τ' ∈ matchingsOn (erase₂ F h h'), g (τ' * Equiv.swap h h') := by
  rw [← sum_fiberwise_of_maps_to (g := fun τ : Equiv.Perm α => τ h) (t := F.erase h)]
  · refine sum_congr rfl fun h' hh' => ?_
    have hne : h' ≠ h := ne_of_mem_erase hh'
    have hh'F : h' ∈ F := mem_of_mem_erase hh'
    refine sum_nbij' (fun τ => τ * Equiv.swap h h') (fun τ' => τ' * Equiv.swap h h')
      (fun τ hτ => ?_) (fun τ' hτ' => ?_) (fun τ _ => by simp [mul_assoc])
      (fun τ' _ => by simp [mul_assoc]) (fun τ _ => by simp [mul_assoc])
    · rw [mem_filter] at hτ
      exact mul_swap_mem_matchingsOn_erase₂ hτ.1 hh hτ.2
    · obtain ⟨h1, h2⟩ := mul_swap_mem_matchingsOn_of_erase₂ hτ' hh hh'F hne
      exact mem_filter.mpr ⟨h1, h2⟩
  · intro τ hτ
    obtain ⟨h1, h2, -⟩ := (mem_matchingsOn.mp hτ).1 h hh
    exact mem_erase.mpr ⟨h2, h1⟩

/-- **Counting perfect matchings by the partner of a point.** For a finite set `F` in a finite type
and two distinct points `h, h' ∈ F`, the number of perfect matchings of `F` (`matchingsOn F`) is
`|F| - 1` times the number of perfect matchings of `F ∖ {h, h'}`.

Source: derived here, from `sum_matchingsOn_eq`. -/
theorem card_matchingsOn_eq_mul {F : Finset α} {h h' : α} (hh : h ∈ F) (hh' : h' ∈ F)
    (hne : h' ≠ h) :
    (matchingsOn F).card = (F.card - 1) * (matchingsOn (erase₂ F h h')).card := by
  have hsum := sum_matchingsOn_eq (β := ℕ) hh fun _ => 1
  rw [← card_eq_sum_ones] at hsum
  have hcard : ∀ h'' ∈ F.erase h, ∑ τ' ∈ matchingsOn (erase₂ F h h''),
      (fun _ : Equiv.Perm α => (1 : ℕ)) (τ' * Equiv.swap h h'') =
        (matchingsOn (erase₂ F h h')).card := by
    intro h'' hh''
    rw [← card_eq_sum_ones]
    refine card_matchingsOn_congr ?_
    rw [card_erase_of_mem (mem_erase.mpr ⟨ne_of_mem_erase hh'', mem_of_mem_erase hh''⟩),
      card_erase_of_mem (mem_erase.mpr ⟨hne, hh'⟩)]
  rw [hsum, sum_const_nat hcard, card_erase_of_mem hh]

end MathlibExt.Combinatorics.PerfectMatching
