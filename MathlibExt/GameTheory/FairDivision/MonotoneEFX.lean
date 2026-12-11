/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.FairDivision.Indivisible
public import Mathlib.Order.Prod.Lex.Basic
import MathlibExt.GameTheory.FairDivision.TwoAgentEFX
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi

/-!
# EFX allocations for two agents with monotone valuations

Agents value bundles of indivisible goods by monotone valuations `Finset γ → ℝ`, which need not
be additive. A complete allocation `A : γ → ι` is EFX when no agent values another agent's bundle,
with any one of its goods removed, above its own bundle. Plaut and Roughgarden show that EFX
allocations exist when all agents share one monotone valuation, and, by cut and choose, for two
agents with arbitrary monotone valuations.

## Main results

* `MonotoneEFX.exists_efx_of_monotone`: a complete EFX allocation exists for two agents with
  monotone valuations, and for any nonempty finite set of agents sharing one monotone valuation.

## Implementation notes

For a shared valuation `v`, the key of an agent under `A` is the pair of its bundle's value and
its bundle's size, ordered lexicographically. `B` improves on `A` (`Improves`) when, at the least
key that the two allocations give to different numbers of agents, `A` gives it to more agents: the
sorted list of keys of `B` is lexicographically larger. Moving a good `g` from `j`'s bundle to an
agent `i` with `v(A_i) < v(A_j \ {g})` lowers the number of agents with `i`'s key and gives the
other changed keys larger values, so it improves the allocation (`improves_update`). On the finite
set of allocations a maximal one exists, and it is EFX. This is the leximin++ argument of the
source, with ties among agents of equal value ordered by bundle size instead of by a fixed order
of the agents.

For two agents, agent `0` cuts the goods into the two bundles of such an allocation for two copies
of her valuation, agent `1` takes a bundle she values most, and agent `0` the other
(`main`'s `Indivisible.cutChooseAlloc`).

Public helpers: `key`, `keyCount`, `Improves`, `improves_irrefl`, `Improves.trans`,
`bundle_update_self`, `bundle_update_of_ne`, `improves_update`, `exists_efx_of_identical` and
`exists_efx_fin_two`.

## References

* B. Plaut and T. Roughgarden, *Almost envy-freeness with general valuations*, SIAM Journal on
  Discrete Mathematics 34 (2020), 1039–1068; arXiv:1707.04769v3 (the version read).
-/

@[expose] public section

namespace MathlibExt.GameTheory.FairDivision.MonotoneEFX

open Finset MathlibExt.GameTheory.FairDivision.Indivisible

variable {ι γ : Type*} [Fintype γ] [DecidableEq ι]

/-! ### The improvement order for a shared valuation -/

-- The key of agent `k` under the allocation `A` for the valuation `v`: the value of its bundle,
-- then the size of its bundle, ordered lexicographically.
noncomputable def key (v : Finset γ → ℝ) (A : γ → ι) (k : ι) : ℝ ×ₗ ℕ :=
  toLex (v (bundle A k), (bundle A k).card)

-- The number of agents whose key under `A` is `q`.
noncomputable def keyCount [Fintype ι] (v : Finset γ → ℝ) (A : γ → ι) (q : ℝ ×ₗ ℕ) : ℕ := by
  classical exact (univ.filter fun k => key v A k = q).card

-- `B` improves on `A`: at the least key that `A` and `B` give to different numbers of agents,
-- `A` gives it to more agents.
def Improves [Fintype ι] (v : Finset γ → ℝ) (A B : γ → ι) : Prop :=
  ∃ q, (∀ q' < q, keyCount v A q' = keyCount v B q') ∧ keyCount v B q < keyCount v A q

section Order

variable [Fintype ι] {v : Finset γ → ℝ}

-- No allocation improves on itself.
theorem improves_irrefl (A : γ → ι) : ¬ Improves v A A := fun ⟨_, _, h⟩ => lt_irrefl _ h

-- Improvement is transitive.
theorem Improves.trans {A B C : γ → ι} (hAB : Improves v A B) (hBC : Improves v B C) :
    Improves v A C := by
  obtain ⟨q₁, heq₁, hlt₁⟩ := hAB
  obtain ⟨q₂, heq₂, hlt₂⟩ := hBC
  rcases lt_trichotomy q₁ q₂ with h | rfl | h
  · refine ⟨q₁, fun q' hq' => (heq₁ q' hq').trans (heq₂ q' (hq'.trans h)), ?_⟩
    rw [← heq₂ q₁ h]
    exact hlt₁
  · exact ⟨q₁, fun q' hq' => (heq₁ q' hq').trans (heq₂ q' hq'), hlt₂.trans hlt₁⟩
  · refine ⟨q₂, fun q' hq' => (heq₁ q' (hq'.trans h)).trans (heq₂ q' hq'), ?_⟩
    rw [heq₁ q₂ h]
    exact hlt₂

end Order

/-! ### Moving one good -/

variable [DecidableEq γ]

-- Moving the good `g` to agent `i` adds it to `i`'s bundle.
theorem bundle_update_self (A : γ → ι) (g : γ) (i : ι) :
    bundle (Function.update A g i) i = insert g (bundle A i) := by
  ext x
  by_cases hx : x = g
  · subst hx
    simp [bundle]
  · simp [bundle, hx]

-- Moving the good `g`, which agent `j ≠ i` holds, to agent `i` removes it from `j`'s bundle and
-- leaves the bundles of the other agents unchanged.
theorem bundle_update_of_ne (A : γ → ι) {g : γ} {i k : ι} (hk : k ≠ i) :
    bundle (Function.update A g i) k = (bundle A k).erase g := by
  ext x
  by_cases hx : x = g
  · subst hx
    simp [bundle, Ne.symm hk]
  · simp [bundle, hx]

-- Moving a good `g` from `j`'s bundle to an agent `i` who values `j`'s bundle without `g` above
-- her own improves the allocation.
theorem improves_update [Fintype ι] {v : Finset γ → ℝ} (hv : Monotone v) {A : γ → ι}
    {i j : ι} {g : γ} (hg : g ∈ bundle A j) (h : v (bundle A i) < v ((bundle A j).erase g)) :
    Improves v A (Function.update A g i) := by
  classical
  set B := Function.update A g i with hB
  have hAg : A g = j := (mem_filter.1 hg).2
  have hij : i ≠ j := by
    rintro rfl
    exact absurd (hv (erase_subset g (bundle A i))) (not_le.2 h)
  have hgi : g ∉ bundle A i := fun hgi => hij ((mem_filter.1 hgi).2.symm.trans hAg)
  -- The changed bundles and the unchanged ones.
  have hBi : bundle B i = insert g (bundle A i) := bundle_update_self A g i
  have hBj : bundle B j = (bundle A j).erase g := bundle_update_of_ne A (Ne.symm hij)
  have hBk : ∀ k, k ≠ i → k ≠ j → bundle B k = bundle A k := by
    intro k hki hkj
    rw [bundle_update_of_ne A hki]
    refine erase_eq_of_notMem fun hgk => hkj ?_
    exact (mem_filter.1 hgk).2.symm.trans hAg
  -- Every changed key is larger than `i`'s key under `A`.
  set q := key v A i with hq
  have hBi_gt : q < key v B i := by
    rw [hq, key, key, hBi, Prod.Lex.toLex_lt_toLex']
    refine ⟨hv (subset_insert g _), fun _ => ?_⟩
    rw [card_insert_of_notMem hgi]
    exact Nat.lt_succ_self _
  have hAj_gt : q < key v A j := by
    rw [hq, key, key, Prod.Lex.toLex_lt_toLex]
    exact Or.inl (h.trans_le (hv (erase_subset g _)))
  have hBj_gt : q < key v B j := by
    rw [hq, key, key, hBj, Prod.Lex.toLex_lt_toLex]
    exact Or.inl h
  have hkey : ∀ k, k ≠ i → k ≠ j → key v B k = key v A k := by
    intro k hki hkj
    rw [key, key, hBk k hki hkj]
  refine ⟨q, fun q' hq' => ?_, ?_⟩
  · -- Below `i`'s key, the two allocations give each key to the same agents.
    unfold keyCount
    congr 1
    ext k
    simp only [mem_filter, mem_univ, true_and]
    by_cases hki : k = i
    · subst hki
      exact ⟨fun h' => absurd (h' ▸ hq') (lt_irrefl _), fun h' => absurd (h' ▸ hq'.trans hBi_gt)
        (lt_irrefl _)⟩
    by_cases hkj : k = j
    · subst hkj
      exact ⟨fun h' => absurd (h' ▸ hq'.trans hAj_gt) (lt_irrefl _),
        fun h' => absurd (h' ▸ hq'.trans hBj_gt) (lt_irrefl _)⟩
    rw [hkey k hki hkj]
  · -- At `i`'s key, `B` gives it to fewer agents: `i` leaves it.
    unfold keyCount
    refine card_lt_card ⟨fun k hk => ?_, fun hsub => ?_⟩
    · simp only [mem_filter, mem_univ, true_and] at hk ⊢
      by_cases hki : k = i
      · subst hki
        exact absurd (hk ▸ hBi_gt) (lt_irrefl _)
      by_cases hkj : k = j
      · subst hkj
        exact absurd (hk ▸ hBj_gt) (lt_irrefl _)
      rw [← hkey k hki hkj]
      exact hk
    · have hi : i ∈ univ.filter fun k => key v A k = q := by simp [hq]
      have := hsub hi
      simp only [mem_filter, mem_univ, true_and] at this
      exact absurd (this ▸ hBi_gt) (lt_irrefl _)

/-! ### Existence -/

-- For a nonempty finite set of agents sharing a monotone valuation, a complete EFX allocation
-- exists: one that no allocation improves on.
theorem exists_efx_of_identical [Finite ι] [Nonempty ι] (v : Finset γ → ℝ) (hv : Monotone v) :
    ∃ A : γ → ι, ∀ i j, ∀ g ∈ bundle A j, v ((bundle A j).erase g) ≤ v (bundle A i) := by
  have := Fintype.ofFinite ι
  let r : (γ → ι) → (γ → ι) → Prop := fun A B => Improves v B A
  have : IsTrans (γ → ι) r := ⟨fun _ _ _ hab hbc => Improves.trans hbc hab⟩
  have : Std.Irrefl r := ⟨improves_irrefl⟩
  obtain ⟨A, -, hA⟩ := (Finite.wellFounded_of_trans_of_irrefl r).has_min Set.univ
    ⟨fun _ => Classical.arbitrary ι, Set.mem_univ _⟩
  refine ⟨A, fun i j g hg => ?_⟩
  by_contra hlt
  exact hA _ (Set.mem_univ _) (improves_update hv hg (not_le.1 hlt))

-- For two agents with monotone valuations, a complete EFX allocation exists: agent `0` cuts the
-- goods into an EFX allocation for two copies of her valuation, agent `1` takes a bundle she
-- values most, and agent `0` the other.
theorem exists_efx_fin_two (v : Fin 2 → Finset γ → ℝ) (hv : ∀ i, Monotone (v i)) :
    ∃ A : γ → Fin 2, ∀ i j, ∀ g ∈ bundle A j, v i ((bundle A j).erase g) ≤ v i (bundle A i) := by
  obtain ⟨side, hside⟩ := exists_efx_of_identical (ι := Fin 2) (v 0) (hv 0)
  let c : Fin 2 := if v 1 (bundle side 1) ≤ v 1 (bundle side 0) then 0 else 1
  have hc : ∀ b, v 1 (bundle side b) ≤ v 1 (bundle side c) := by
    by_cases h0 : v 1 (bundle side 1) ≤ v 1 (bundle side 0)
    · simp only [c, h0, ↓reduceIte]
      intro b
      fin_cases b
      · exact le_rfl
      · exact h0
    · simp only [c, h0, ↓reduceIte]
      intro b
      fin_cases b
      · exact (lt_of_not_ge h0).le
      · exact le_rfl
  have hb : ∀ c j : Fin 2,
      bundle (cutChooseAlloc side c) j = bundle side (if j = 1 then c else 1 - c) := by
    intro c j
    ext g
    rcases Fin.exists_fin_two.mp ⟨side g, rfl⟩ with hx | hx <;>
      fin_cases j <;> fin_cases c <;> simp [bundle, cutChooseAlloc, hx]
  refine ⟨cutChooseAlloc side c, fun i j g hg => ?_⟩
  rw [hb c j] at hg ⊢
  rw [hb c i]
  rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
  · exact hside _ _ g hg
  · exact (hv 1 (erase_subset g _)).trans (hc _)

universe u

/-- **EFX exists for two agents with monotone valuations.** Let `γ` be a finite type of goods,
and call a map `w : Finset γ → ℝ`, valuing each bundle of goods, monotone if `S ⊆ T` implies
`w S ≤ w T`. A complete allocation `A : γ → κ` to a type `κ` of agents gives agent `k` the bundle
`bundle A k` of the goods `g` with `A g = k`.

1. For two agents `0` and `1` with monotone valuations `v 0` and `v 1`, some complete allocation
   `A : γ → Fin 2` is EFX: `v i ((bundle A j).erase g) ≤ v i (bundle A i)` for all agents `i` and
   `j` and every good `g ∈ bundle A j`.
2. For any nonempty finite type `κ` of agents sharing one monotone valuation `v`, some complete
   allocation `A : γ → κ` is EFX: `v ((bundle A j).erase g) ≤ v (bundle A i)` for all agents `i`
   and `j` and every good `g ∈ bundle A j`.

Source: B. Plaut and T. Roughgarden, "Almost envy-freeness with general valuations", *SIAM Journal
on Discrete Mathematics* 34 (2020), 1039–1068 (the published version); numbering of
arXiv:1707.04769v3, the version read: Section 4, Theorem 4.3 (statement 1) and Theorem 4.2
(statement 2), stated there for valuations `2^M → ℝ≥0` with value `0` at `∅`. -/
theorem exists_efx_of_monotone :
    (∀ v : Fin 2 → Finset γ → ℝ, (∀ i, Monotone (v i)) →
      ∃ A : γ → Fin 2, ∀ i j, ∀ g ∈ bundle A j, v i ((bundle A j).erase g) ≤ v i (bundle A i)) ∧
    ∀ (κ : Type u) [Finite κ] [DecidableEq κ] [Nonempty κ] (v : Finset γ → ℝ), Monotone v →
      ∃ A : γ → κ, ∀ i j, ∀ g ∈ bundle A j, v ((bundle A j).erase g) ≤ v (bundle A i) :=
  ⟨exists_efx_fin_two, fun _ _ _ _ v hv => exists_efx_of_identical v hv⟩

end MathlibExt.GameTheory.FairDivision.MonotoneEFX
