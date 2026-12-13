/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Tactic

/-! # Cost in upward revisions of defeating a Coombs winner -/

@[expose] public section
namespace MathlibExt.GameTheory.CoombsPromotionMargin

/-- **First and last totals after promoting alternative zero.** Start with $5k$ rankings
$012$, $k$ rankings $120$, $4k$ rankings $201$ and $2k$ rankings $210$ (best first).
Change $j$ of the last group to $201$. Nobody changes their first choice or the relative
order of one and two. The function returns the first-place, last-place and head-to-head
counts for the resulting profile. For its intended interpretation $k>0$ and $0≤j≤2k$.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 13.3, p. 231, asks about successive
elimination. The promotion family and its ballot counts are defined here. -/
def tallies (k j : ℤ) :=
  let ballots : List (ℤ × List (Fin 3)) := [(5 * k,[0, 1, 2]), (k,[1, 2, 0]),
    (4 * k + j,[2, 0, 1]), (2 * k - j,[2, 1, 0])]
  let sum := fun (p : List (Fin 3) → Bool) => (ballots.map fun z => if p z.2 then z.1 else 0).sum
  ((fun i : Fin 3 => sum fun b => b.head? == some i),
   (fun i : Fin 3 => sum fun b => b.getLast? == some i),
   (fun i j : Fin 3 => sum fun b => b.idxOf i < b.idxOf j))

/-- **Promoting a winner without giving it any first places can make it lose.** The
rule stops at a strict first-choice majority; otherwise it excludes a candidate having
the most last places and takes a majority over the surviving pair. In this family no
first-round majority occurs. For $j<k$ the unique excluded candidate is two and zero
wins. For $j>k$ it is one and two wins. At $j=k$ both exclusions are possible, with
opposite final winners. Thus $k+1$ edits are necessary and sufficient to force defeat
independently of the elimination tie rule. Throughout, zero's margin against one
strictly improves with each edit and its comparison against two does not change.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 13.3, p. 231, treats elimination
from rankings. The precise upward-edit defeat budget for this rule is derived here. -/
theorem defeat (k : ℤ) (live : 0 < k) :
    let loses := fun j (i : Fin 3) => ∀ a : Fin 3, (tallies k j).2.1 a ≤ (tallies k j).2.1 i
    let forced := fun j => 0 ≤ j ∧ j ≤ 2 * k ∧ ∀ i : Fin 3, loses j i → i=1
    (∀ j, 0 ≤ j → j ≤ 2 * k → (∀ i : Fin 3, (tallies k j).1 i ≤ 6 * k) ∧
      ¬loses j 0 ∧ (loses j 1 ↔ k ≤ j) ∧ (loses j 2 ↔ j ≤ k) ∧
      (tallies k j).2.2 0 1=9 * k + j ∧ (tallies k j).2.2 0 2=5 * k ∧
      6 * k < (tallies k j).2.2 0 1 ∧ 6 * k < (tallies k j).2.2 2 0) ∧
      IsLeast {j | forced j} (k + 1) := by
  intro loses forced
  have facts j (lo : 0 ≤ j) (hi : j ≤ 2 * k) :
      (∀ i : Fin 3, (tallies k j).1 i ≤ 6 * k) ∧ ¬loses j 0 ∧
      (loses j 1 ↔ k ≤ j) ∧ (loses j 2 ↔ j ≤ k) ∧
      (tallies k j).2.2 0 1=9 * k + j ∧ (tallies k j).2.2 0 2=5 * k ∧
      6 * k < (tallies k j).2.2 0 1 ∧ 6 * k < (tallies k j).2.2 2 0 := by
    simp [loses, tallies, Fin.forall_fin_succ]; omega
  refine ⟨facts,⟨?_, ?_⟩⟩
  · refine ⟨by omega, by omega, ?_⟩; intro i elim
    have h := facts (k + 1) (by omega) (by omega); fin_cases i
    · exact (h.2.1 elim).elim
    · rfl
    · have bad := h.2.2.2.1.mp elim; omega
  · rintro j ⟨lo, hi, only⟩; by_contra! lt
    have g := (facts j lo hi).2.2.2.1.mpr (show j ≤ k by omega)
    have bad := only 2 g; norm_num at bad

end MathlibExt.GameTheory.CoombsPromotionMargin
