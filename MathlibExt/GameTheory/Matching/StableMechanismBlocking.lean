/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.Matching.StableMechanism
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.Order.Preorder.Finite

/-!
# Blocking lemma for proposer-optimal stable matching

This file treats only finite one-to-one markets with complete, strict preference lists and
perfect matchings; finiteness is the `[Finite M]` hypothesis on the theorems below.
A matching that improves the partner of some proposer over the proposer-optimal stable
matching is blocked by a proposer who does not improve and a receiver assigned to an improving
proposer in the proposed matching.
-/

public section

namespace MathlibExt.GameTheory.Matching.StableMechanism

open MathlibExt.Combinatorics.Matching.GaleShapley

/-- A self-map of a nonempty finite set acts as a permutation on a nonempty set of
periodic points. Extend that permutation by the identity. -/
private theorem exists_cycle_perm {α : Type*} [Finite α] [Nonempty α] (f : α → α) :
    ∃ σ : Equiv.Perm α, (∀ x, σ x = x ∨ σ x = f x) ∧ ∃ x, σ x = f x := by
  classical
  let a : α := Classical.arbitrary α
  obtain ⟨i, j, hij, heq⟩ := Set.finite_univ.exists_lt_map_eq_of_forall_mem
    (f := fun n : ℕ => f^[n] a) (fun _ => Set.mem_univ _)
  let s := Function.ptsOfPeriod f (j - i)
  have hi : f^[i] a ∈ s := by
    change f^[j - i] (f^[i] a) = f^[i] a
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hij.le]
    exact heq.symm
  have hbij := Function.bijOn_ptsOfPeriod f (Nat.sub_pos_of_lt hij)
  let e : Equiv.Perm s := Equiv.ofBijective _ hbij.bijective
  let σ : Equiv.Perm α := Equiv.Perm.ofSubtype e
  have hσ (x : α) (hx : x ∈ s) : σ x = f x :=
    Equiv.Perm.ofSubtype_apply_of_mem e hx
  refine ⟨σ, fun x => ?_, _, hσ _ hi⟩
  by_cases hx : x ∈ s
  · exact Or.inr (hσ x hx)
  · exact Or.inl (Equiv.Perm.ofSubtype_apply_of_not_mem e hx)

/-- In a nonempty set of men, suppose each man's partner has a favorite among all men who
prefer her to their current partners, and that favorite belongs to the set. Rotating a cycle
of these choices gives a stable improvement, contradicting man-optimality. -/
private theorem not_closed_under_favorite_suitors {M W : Type*} [Finite M]
    {mp : MPrefs M W} {wp : WPrefs M W} {μ : PerfectMatching M W}
    (hμ : IsManOptimalStable mp wp μ) (s : Set M) (hs : s.Nonempty)
    (hbest : ∀ k : s, ∃ b : s, (mp b).lt (μ k) (μ b) ∧
      ∀ j, (mp j).lt (μ k) (μ j) → ¬ (wp (μ k)).lt j b) : False := by
  classical
  have : Nonempty s := hs.to_subtype
  choose b hb hfavorite using hbest
  obtain ⟨τ, hτ, i, hi⟩ := exists_cycle_perm b
  let σ := Equiv.Perm.ofSubtype τ
  have hσ (k : M) : σ k = k ∨ ((mp (σ k)).lt (μ k) (μ (σ k)) ∧
      ∀ j, (mp j).lt (μ k) (μ j) → ¬ (wp (μ k)).lt j (σ k)) := by
    by_cases hk : k ∈ s
    · rw [show σ k = ↑(τ ⟨k, hk⟩) from Equiv.Perm.ofSubtype_apply_of_mem τ hk]
      rcases hτ ⟨k, hk⟩ with e | e
      · exact Or.inl (congrArg Subtype.val e)
      · exact Or.inr (e ▸ ⟨hb ⟨k, hk⟩, hfavorite ⟨k, hk⟩⟩)
    · exact Or.inl (Equiv.Perm.ofSubtype_apply_of_not_mem τ hk)
  -- Give the old partner of k to σ k.
  let ρ : PerfectMatching M W := σ.symm.trans μ
  have partner (m : M) : ρ (σ m) = μ m := by simp [ρ]
  have improves (m : M) : ρ m = μ m ∨ (mp m).lt (ρ m) (μ m) := by
    obtain ⟨k, rfl⟩ := σ.surjective m
    rw [partner]
    rcases hσ k with hk | hk
    · exact Or.inl (by rw [hk])
    · exact Or.inr hk.1
  -- Any man who could block after reassignment was already a suitor of that woman.
  -- A woman who changed partners chose her favorite among precisely those men.
  have stable : IsStable mp wp ρ := by
    intro m w block
    obtain ⟨hm, hw⟩ := block
    have hm' : (mp m).lt w (μ m) := by
      rcases improves m with he | hlt
      · rwa [he] at hm
      · exact (mp m).trans hm hlt
    obtain ⟨k, rfl⟩ := μ.surjective w
    have hk : ρ.symm (μ k) = σ k := ρ.symm_apply_eq.mpr (partner k).symm
    rw [hk] at hw
    rcases hσ k with he | he
    · exact hμ.1 m (μ k) ⟨hm', by simpa [he] using hw⟩
    · exact he.2 m hm' hw
  apply hμ.2 ρ stable (σ i)
  have hmove : σ i = ↑(b i) := (Equiv.Perm.ofSubtype_apply_coe τ i).trans (congrArg Subtype.val hi)
  rw [partner, hmove]
  exact hb i

/-- The complete-list form of the Key Lemma in Gale and Sotomayor, *Discrete Appl. Math.* 11
(1985), §6, in a finite one-to-one market with complete strict preferences and perfect
matchings (finiteness is the `[Finite M]` hypothesis). If some proposers strictly improve
in `ν` relative to the proposer-optimal stable matching `μ`, a proposer who does not
improve blocks `ν` with a receiver assigned by `ν` to
an improving proposer. -/
theorem exists_blockingPair_of_improvement_mem_image {M W : Type*} [Finite M]
    {mp : MPrefs M W} {wp : WPrefs M W} {μ : PerfectMatching M W}
    (hμ : IsManOptimalStable mp wp μ) (ν : PerfectMatching M W)
    (gain : ∃ i, (mp i).lt (ν i) (μ i)) :
    ∃ j w, ¬ (mp j).lt (ν j) (μ j) ∧
      w ∈ ν '' {i | (mp i).lt (ν i) (μ i)} ∧ IsBlockingPair mp wp ν j w := by
  classical
  let s : Set M := {j | (mp j).lt (ν j) (μ j)}
  by_contra noBlock
  -- If w prefers j to her new partner, j ranks w at least as high as his old partner,
  -- and w is newly assigned to a gainer, then j must have gained,
  -- or he and w would block ν.
  have mem_of_prefers {j : M} {w : W} (hwmem : w ∈ ν '' s)
      (hj : ¬ (mp j).lt (μ j) w)
      (hw : (wp w).lt j (ν.symm w)) : j ∈ s := by
    by_contra hout
    apply noBlock ⟨j, w, hout, hwmem, ?_, hw⟩
    have hne : w ≠ ν j := by
      rintro rfl
      exact (wp _).irrefl _ (by simpa using hw)
    apply ((mp j).total hne).resolve_right
    intro hlt
    rcases eq_or_ne w (μ j) with rfl | he
    · exact hout hlt
    · exact hout ((mp j).trans hlt (((mp j).total he).resolve_right hj))
  -- The women newly assigned to gainers were also assigned to gainers in μ.
  let e := ν.trans μ.symm
  have hmap : Set.MapsTo e s s := by
    intro k hk
    change (mp k).lt (ν k) (μ k) at hk
    have hne : e k ≠ k := fun he => (mp k).irrefl (μ k) (μ.symm_apply_eq.mp he ▸ hk)
    apply mem_of_prefers (w := ν k)
    · exact ⟨k, hk, rfl⟩
    · simpa [e] using (mp (e k)).irrefl (ν k)
    · rw [Equiv.symm_apply_apply]
      exact ((wp _).total hne).resolve_right fun hw => hμ.1 k (ν k) ⟨hk, hw⟩
  have hsurj := ((s.toFinite.injOn_iff_bijOn_of_mapsTo hmap).mp e.injective.injOn).surjOn
  apply not_closed_under_favorite_suitors hμ s gain
  intro k
  obtain ⟨i, his, hik⟩ := hsurj k.property
  have hwi : ν i = μ k := μ.symm_apply_eq.mp hik
  let suitors : Set M := {j | (mp j).lt (μ k) (μ j)}
  have hi : (mp i).lt (μ k) (μ i) := by rw [← hwi]; exact his
  obtain ⟨b, hb, hbest⟩ :=
    (Finite.wellFounded_of_trans_of_irrefl (wp (μ k)).lt).has_min suitors ⟨i, hi⟩
  refine ⟨⟨b, ?_⟩, hb, hbest⟩
  rcases eq_or_ne b i with rfl | hne
  · exact his
  · apply mem_of_prefers (w := μ k)
    · exact ⟨i, his, hwi⟩
    · exact fun h => (mp b).irrefl _ ((mp b).trans hb h)
    · rw [← ν.eq_symm_apply.mpr hwi]
      exact ((wp _).total hne).resolve_right (hbest i hi)

/-- In a finite one-to-one market with complete strict preferences and perfect matchings
(finiteness is the `[Finite M]` hypothesis), if some proposers strictly improve in `ν`
relative to the proposer-optimal stable matching `μ`, a proposer who does not improve
forms a blocking pair
for `ν`. -/
theorem exists_blockingPair_of_improvement {M W : Type*} [Finite M]
    {mp : MPrefs M W} {wp : WPrefs M W} {μ : PerfectMatching M W}
    (hμ : IsManOptimalStable mp wp μ) (ν : PerfectMatching M W)
    (gain : ∃ i, (mp i).lt (ν i) (μ i)) :
    ∃ j w, ¬ (mp j).lt (ν j) (μ j) ∧ IsBlockingPair mp wp ν j w := by
  obtain ⟨j, w, hj, _, hb⟩ := exists_blockingPair_of_improvement_mem_image hμ ν gain
  exact ⟨j, w, hj, hb⟩

end MathlibExt.GameTheory.Matching.StableMechanism
