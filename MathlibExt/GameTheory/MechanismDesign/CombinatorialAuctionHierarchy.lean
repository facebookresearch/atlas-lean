/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.CombinatorialAuctionDemand
public import MathlibExt.GameTheory.MechanismDesign.CombinatorialAuctionHierarchyXOS
import Mathlib.Tactic.Linarith

/-!
# Gross substitutes valuations have diminishing marginal values

* `IsGrossSubstitutes.diminishing_marginal`: a monotone gross-substitutes valuation over a
  finite set of goods has diminishing marginal values,
  `v (insert j T) - v T ≤ v (insert j S) - v S` whenever `S ⊆ T` and `j ∉ T`.
* `IsGrossSubstitutes.isXOS`: hence, if it is also normalized, it is XOS
  (`isXOS_of_diminishing_marginal`), and so subadditive.

## References

* Liad Blumrosen and Noam Nisan, "Combinatorial Auctions", Chapter 11 of *Algorithmic Game
  Theory*, Cambridge University Press, 2007: Definition 11.28 and Exercise 11.6.
* Benny Lehmann, Daniel Lehmann and Noam Nisan, "Combinatorial auctions with decreasing
  marginal utilities", arXiv:cs/0202015v2, 2002: Theorem 6.
-/

@[expose] public section

namespace MathlibExt.GameTheory.MechanismDesign.CombinatorialAuction

open Finset

variable {M : Type*}

/-- For a monotone valuation `v`, a bundle containing a good priced at `v univ - v ∅ + c + 1`
has net surplus below `v ∅` when all prices are nonnegative and `0 ≤ c`. -/
private theorem surplus_lt_of_prohibitive [Fintype M] {v : Finset M → ℝ} (hmono : Monotone v)
    {p : M → ℝ} (hp : ∀ k, 0 ≤ p k) {c : ℝ} (hc : 0 ≤ c) {X : Finset M} {k : M} (hk : k ∈ X)
    (hpk : p k = v univ - v ∅ + c + 1) : v X - ∑ i ∈ X, p i < v ∅ := by
  have hsum : p k ≤ ∑ i ∈ X, p i := single_le_sum (fun i _ => hp i) hk
  have hX : v X ≤ v univ := hmono (subset_univ X)
  linarith

section GrossSubstitutes

variable [DecidableEq M]

/-- The price of a bundle whose goods other than `j` are free is the price of `j` if the
bundle contains `j`, and zero otherwise. -/
private theorem sum_eq_ite_of_free {p : M → ℝ} {X : Finset M} {j : M} {c : ℝ}
    (h : ∀ k ∈ X, p k = if k = j then c else 0) :
    ∑ k ∈ X, p k = if j ∈ X then c else 0 := by
  rw [sum_congr rfl h, sum_ite_eq']

/-- **Gross substitutes imply diminishing marginal values.** For a monotone gross-substitutes
valuation on a finite set of goods, the marginal value of a good `j` does not increase when
the bundle it is added to grows from `S` to `T ⊇ S`, with `j ∉ T`.

If the marginal value of `j` at `T` exceeded that at `S`, price `j` strictly between them,
make the goods of `T` free and the remaining goods prohibitive, so that `insert j T` is
demanded. Raising the prices of `T \ S` to the prohibitive level leaves the prices of
`insert j S` unchanged, so gross substitutes give a new demanded bundle containing
`insert j S` and no prohibitive good, namely `insert j S` itself; but at the price of `j`,
the bundle `S` is strictly better.
Source: Blumrosen and Nisan (2007), Exercise 11.6; Lehmann, Lehmann and Nisan,
arXiv:cs/0202015v2, Theorem 6, part 2. -/
theorem IsGrossSubstitutes.diminishing_marginal [Finite M] {v : Finset M → ℝ}
    (hgs : IsGrossSubstitutes v) (hmono : Monotone v) {S T : Finset M} {j : M}
    (hST : S ⊆ T) (hjT : j ∉ T) :
    v (insert j T) - v T ≤ v (insert j S) - v S := by
  let _ := Fintype.ofFinite M
  by_contra hlt
  rw [not_le] at hlt
  have hjS : j ∉ S := fun h => hjT (hST h)
  have ha : 0 ≤ v (insert j S) - v S := sub_nonneg.2 (hmono (subset_insert j S))
  set c := ((v (insert j S) - v S) + (v (insert j T) - v T)) / 2 with hc_def
  have hc0 : 0 ≤ c := by rw [hc_def]; linarith
  have hca : v (insert j S) - v S < c := by rw [hc_def]; linarith
  have hcb : c < v (insert j T) - v T := by rw [hc_def]; linarith
  set H := v univ - v ∅ + c + 1 with hH_def
  have hH : 0 < H := by
    have : v ∅ ≤ v univ := hmono (empty_subset _)
    rw [hH_def]; linarith
  let p : M → ℝ := fun k => if k = j then c else if k ∈ T then 0 else H
  let q : M → ℝ := fun k => if k = j then c else if k ∈ S then 0 else H
  have hp0 : ∀ k, 0 ≤ p k := by
    intro k; simp only [p]; split_ifs <;> linarith
  have hq0 : ∀ k, 0 ≤ q k := by
    intro k; simp only [q]; split_ifs <;> linarith
  have hpq : p ≤ q := by
    intro k
    simp only [p, q]
    by_cases hkj : k = j
    · simp [hkj]
    · by_cases hkT : k ∈ T
      · simp only [hkj, hkT, ↓reduceIte]; split_ifs <;> linarith
      · have hkS : k ∉ S := fun h => hkT (hST h)
        simp [hkj, hkT, hkS]
  have hvT : v ∅ ≤ v T := hmono (empty_subset _)
  -- The bundle `insert j T` is demanded at `p`.
  have hsumT : ∑ k ∈ insert j T, p k = c := by
    rw [sum_eq_ite_of_free (j := j) (c := c)]
    · simp
    intro k hk
    simp only [p]
    split_ifs with h1 h2
    · rfl
    · rfl
    · exact absurd (by simpa [h1] using hk) h2
  have hdem : insert j T ∈ demand v p := by
    intro X
    rw [hsumT]
    by_cases hX : X ⊆ insert j T
    · rw [sum_eq_ite_of_free (j := j) (c := c)]
      · have hle : v X ≤ v (insert j T) := hmono hX
        split_ifs with hjX
        · linarith
        · have hXT : X ⊆ T := fun k hk => by
            rcases mem_insert.1 (hX hk) with h | h
            · exact absurd (h ▸ hk) hjX
            · exact h
          have := hmono hXT
          linarith
      · intro k hk
        simp only [p]
        split_ifs with h1 h2
        · rfl
        · rfl
        · rcases mem_insert.1 (hX hk) with h | h
          · exact absurd h h1
          · exact absurd h h2
    · obtain ⟨k, hkX, hk⟩ := not_subset.1 hX
      have hkj : k ≠ j := fun h => hk (h ▸ mem_insert_self j T)
      have hkT : k ∉ T := fun h => hk (mem_insert_of_mem h)
      have := surplus_lt_of_prohibitive hmono hp0 hc0 hkX (by simp [p, hkj, hkT, hH_def])
      linarith
  -- Gross substitutes give a demanded bundle at `q` containing `insert j S`.
  obtain ⟨U, hU, hUsub⟩ := hgs p q hp0 hpq _ hdem
  have hSU : insert j S ⊆ U := by
    intro k hk
    refine hUsub k (insert_subset_insert j hST hk) ?_
    rcases mem_insert.1 hk with h | h
    · simp [p, q, h]
    · have hkj : k ≠ j := fun e => hjS (e ▸ h)
      simp [p, q, hkj, h, hST h]
  have hUS : U ⊆ insert j S := by
    intro k hkU
    by_contra hk
    have hkj : k ≠ j := fun h => hk (h ▸ mem_insert_self j S)
    have hkS : k ∉ S := fun h => hk (mem_insert_of_mem h)
    have hlt := surplus_lt_of_prohibitive hmono hq0 hc0 hkU (by simp [q, hkj, hkS, hH_def])
    have hge := hU ∅
    simp only [sum_empty, sub_zero] at hge
    linarith
  have hUeq : U = insert j S := Subset.antisymm hUS hSU
  have hsumS : ∑ k ∈ insert j S, q k = c := by
    rw [sum_eq_ite_of_free (j := j) (c := c)]
    · simp
    intro k hk
    simp only [q]
    split_ifs with h1 h2
    · rfl
    · rfl
    · exact absurd (by simpa [h1] using hk) h2
  have hsum0 : ∑ k ∈ S, q k = 0 := by
    rw [sum_eq_ite_of_free (j := j) (c := c)]
    · simp [hjS]
    intro k hk
    have hkj : k ≠ j := fun e => hjS (e ▸ hk)
    simp [q, hkj, hk]
  have hfinal := hU S
  rw [hUeq, hsumS, hsum0] at hfinal
  linarith

end GrossSubstitutes

/-- A normalized monotone gross-substitutes valuation over a finite set of goods is XOS.
Source: Lehmann, Lehmann and Nisan, arXiv:cs/0202015v2, Theorem 6, parts 2 and 3. -/
theorem IsGrossSubstitutes.isXOS [Finite M] {v : Finset M → ℝ}
    (hgs : IsGrossSubstitutes v) (hv0 : v ∅ = 0) (hmono : Monotone v) : IsXOS v := by
  classical
  exact isXOS_of_diminishing_marginal hv0 hmono fun _ _ _ hST hjT =>
    hgs.diminishing_marginal hmono hST hjT

end MathlibExt.GameTheory.MechanismDesign.CombinatorialAuction
