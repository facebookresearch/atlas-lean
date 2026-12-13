/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fin.Basic
public import Mathlib.Logic.Equiv.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-! # Indifferent turnout can realize arbitrary median-grade ranking paths -/

@[expose] public section
namespace MathlibExt.GameTheory.NeutralMedianGradePath
open Finset

/-- **Pairwise ballot margin between two grades.** A higher grade casts one vote in
favor, a lower grade one against, and equal grades do not enter the margin. Voters can
thus be neutral between every pair while still submitting grades to the median rule.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 13.2.1, p. 218, treats voting
profiles. The comparison with candidatewise median grades is formulated here. -/
def vote (u v : ℕ) : ℤ := if u<v then -1 else if v<u then 1 else 0

/-- **Every strict ranking path can occur with zero pairwise margins throughout.**
Fix $L>0$ desired permutations of the ranks of $m$ candidates. There is one initial
list of $2L$ ballots; subsequent voters all give every candidate the same top grade.
After $2j+1$ such voters enter, for $0≤j<L$, the median grades have exactly the $j$th
prescribed ranking. For each candidate the ballot list is already sorted in increasing
grade, so its middle entry is the median. Every pair has equal support at every stage,
and the entering voters never express a strict preference between any two candidates.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 13.2.1, p. 218, concerns profile
aggregation. The neutral ballot construction and median-ranking path are proved here. -/
theorem path (L m : ℕ) (rank : ℕ → Equiv.Perm (Fin m)) :
    ∃ g : ℕ → Fin m → ℕ, (∀ i, Monotone fun t => g t i) ∧
      (∀ t, 2 * L≤t → ∀ i, g t i=2 * L * m) ∧ ∀ j<L,
        let turnout := 2 * L + 2 * j + 1
        (∀ i k, (∑ t ∈ range turnout, vote (g t i) (g t k))=0) ∧
          ∀ i k, g (turnout / 2) i<g (turnout / 2) k ↔ rank j i<rank j k := by
  let code := fun (t : ℕ) (i : Fin m) => if t<L then m - 1 - (rank t i).val else
    if t<2 * L then (rank (t - L) i).val else 0
  let g := fun t i => min t (2 * L) * m + code t i
  have limit t (i : Fin m) : code t i<m := by dsimp [code]; split_ifs <;>
      have a := (rank t i).isLt <;> have b := (rank (t - L) i).isLt <;> omega
  have top t (lt : 2 * L≤t) i : g t i=2 * L * m := by
    dsimp [g, code]; rw [min_eq_right lt]; split_ifs <;> omega
  refine ⟨g, ?_, top, ?_⟩
  · intro i; apply monotone_nat_of_le_succ; intro t; by_cases h : t<2 * L
    · dsimp only [g]; rw [min_eq_left h.le, min_eq_left (show t + 1≤2 * L by omega), Nat.succ_mul]
      have z := limit t i; omega
    · rw [top _ (by omega), top _ (by omega)]
  · intro j jl turnout; have mid : turnout / 2=L + j := by dsimp [turnout]; omega
    have hi j (v : j<L) i : g (L + j) i=(L + j) * m + (rank j i).val := by
      dsimp [g, code]; rw [min_eq_left (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
      simp
    constructor
    · intro i k
      have cancel t (v : t<L) : vote (g t i) (g t k) + vote (g (L + t) i) (g (L + t) k)=0 := by
        rw [hi _ v, hi _ v]; have low a : g t a=t * m + (m - 1 - (rank t a).val) := by
          dsimp [g, code]; rw [min_eq_left (by omega), ite_eq_left v]
        rw [low, low]; dsimp [vote]; split_ifs <;> have a := (rank t i).isLt <;>
          have b := (rank t k).isLt <;> omega
      have split : turnout=(L + L) + (2 * j + 1) := by dsimp [turnout]; omega
      rw [split, sum_range_add, sum_range_add]; have z :
          (∑ t ∈ range (2 * j + 1), vote (g (L + L + t) i) (g (L + L + t) k))=0 := by
        apply sum_eq_zero; intro t _; rw [top _ (by omega), top _ (by omega)]; simp [vote]
      rw [z, add_zero,← sum_add_distrib]; exact sum_eq_zero fun t h => cancel t (mem_range.mp h)
    · intro i k; rw [mid, hi _ jl, hi _ jl, Nat.add_lt_add_iff_left]; rfl

end MathlibExt.GameTheory.NeutralMedianGradePath
