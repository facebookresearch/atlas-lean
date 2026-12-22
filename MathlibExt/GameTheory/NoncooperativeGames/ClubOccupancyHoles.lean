/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-! # Gaps in the participation spectrum of an equal-share club -/

@[expose] public section
namespace MathlibExt.GameTheory.ClubOccupancyHoles
open Finset

/-- **Strict stability of a finite enrollment roster.** A club must finance a fixed
bill of two. Agent $i$ values enrollment at $4/d_i$ with positive odd $d_i$. In a
roster of size $k$ its members strictly prefer staying if $d_i<2k$; an outsider
strictly prefers not joining if $2(k+1)<d_i$. These integer tests compare the actual
per-member bill with value without division at an empty roster.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Remark 8.2.1, p. 157, discusses sharing a
facility cost. The voluntary membership test and choice of valuations are defined here. -/
def stable (d : ℕ → ℕ) (S : Finset ℕ) :=
  (∀ i ∈ S, d i<2 * S.card) ∧ ∀ i ∉ S, 2 * (S.card + 1)<d i

/-- **Any pattern of positive odd enrollment sizes can survive, with no positive even ones.**
Prescribe independently for each $j$ whether $2j+1$ people should join. One fixed list
of weakly decreasing positive values realizes all these choices simultaneously. At a
positive strict equilibrium the enrolled agents are exactly the initial segment of
that size. The empty club is stable exactly when one-member enrollment is not. Only
finite deviations by one agent (joining or leaving) are tested, not group entry.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Remark 8.2.1, p. 157, uses equal shares of a
common bill. The inverse construction of the equilibrium roster sizes is proved here. -/
theorem prescribe (allow : ℕ → Bool) : ∃ d : ℕ → ℕ, (∀ i, 0<d i) ∧ Monotone d ∧
    ∀ S : Finset ℕ, stable d S ↔ (S=∅ ∧ allow 0=false) ∨
      ∃ j, allow j=true ∧ S=range (2 * j + 1) := by
  let d := fun i => if i % 2=0 ∧ allow (i / 2)=true then 2 * i + 1 else 2 * i + 3
  have low i : 2 * i + 1≤d i := by dsimp [d]; split_ifs <;> omega
  have high i : d i≤2 * i + 3 := by dsimp [d]; split_ifs <;> omega
  refine ⟨d, fun i => by have h := low i; omega, monotone_nat_of_le_succ (fun i => ?_), ?_⟩
  · have a := high i; have b := low (i + 1); omega
  · intro S; constructor
    · rintro ⟨stay, out⟩; have sub : S ⊆ range S.card := by
        intro i h; apply mem_range.mpr; have v := stay i h; have l := low i; omega
      have same := eq_of_subset_of_card_le sub (by simp)
      cases size : S.card with
      | zero => left; have empty := card_eq_zero.mp size; subst S; refine ⟨rfl, ?_⟩
                have q := out 0 (by simp); cases z : allow 0 <;> simp [d, z] at q ⊢
      | succ k =>
        have hit : k ∈ S := by rw [same, size]; exact mem_range.mpr (Nat.lt_succ_self k)
        have v := stay k hit; rw [size] at v; dsimp [d] at v; split_ifs at v with a
        · exact Or.inr ⟨k / 2, a.2, by rw [same, size]; congr 1; omega⟩
        · omega
    · rintro (⟨rfl, z⟩|⟨j, z, rfl⟩)
      · refine ⟨by simp, ?_⟩; intro i _; simp only [card_empty]; cases i with
        | zero => simp [d, z]
        | succ i => have l := low (i + 1); omega
      · constructor
        · intro i h; have l := mem_range.mp h; rw [card_range]; by_cases eq : i=2 * j
          · subst i; simp [d, z]; omega
          · have v := high i; omega
        · intro i h; rw [card_range]; simp only [mem_range, not_lt] at h; by_cases eq : i=2 * j + 1
          · subst i; dsimp [d]; split_ifs <;> omega
          · have l := low i; omega

end MathlibExt.GameTheory.ClubOccupancyHoles
