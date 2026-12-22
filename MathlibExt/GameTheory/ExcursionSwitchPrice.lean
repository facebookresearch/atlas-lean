/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic

/-! # Switch fees that protect a fixed hindsight comparator -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.ExcursionSwitchPrice

open Finset

/-- **Fee-bearing boundaries of an excursion.** In rounds $0,\ldots,n-1$ take one expert
as the baseline. An excursion follows the other expert on $[l,r)$, with $l<r≤n$. Switching
in or out costs one fee per interior endpoint. Starting with the other expert or ending
with it incurs no fee at that outer endpoint. A complete binary schedule is specified by
its maximal runs on the other expert; distinct runs have at least one baseline round
between them.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 18.3.4, p. 317, compares losses with
a fixed action. The fee convention for hindsight excursions is defined here. -/
def boundaries (n l r : ℕ) : ℝ := (if l=0 then 0 else 1) + (if r=n then 0 else 1)

/-- **Sharp inverse price of switching.** Write $G(r)-G(l)$ for the cumulative loss saved
before fees by using the other expert on rounds $[l,r)$. Staying with the baseline beats
or ties every switching schedule at a nonnegative fee precisely when the other expert is
not better over the full horizon and the fee covers every positive-length excursion's gain
per paid boundary. The least such fee, when it exists, is the maximum of zero and these
ratios. The full-horizon excursion has no paid boundary and is tested separately. At any
qualifying fee a schedule ties the baseline exactly when every one of its excursions breaks
even. This includes empty schedules and the horizon of length zero.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 18.3.4, p. 317, defines external
regret. The inverse fee threshold and all-tie certificate are proved here. -/
theorem threshold (G : ℕ → ℝ) (n : ℕ) (c : ℝ) (nc : 0 ≤ c) :
    let ratio := fun z : Fin (n + 1) × Fin (n + 1) =>
      if z.1.val < z.2.val ∧ 0 < boundaries n z.1 z.2 then
        (G z.2 - G z.1) / boundaries n z.1 z.2 else 0
    let R := max 0 (univ.sup' univ_nonempty ratio)
    let run := fun z : ℕ × ℕ => G z.2 - G z.1 - c * boundaries n z.1 z.2
    let valid := fun S : Finset (ℕ × ℕ) => (∀ z ∈ S, z.1 < z.2 ∧ z.2 ≤ n) ∧
      ∀ i ∈ S, ∀ j ∈ S, i ≠ j → i.2 < j.1 ∨ j.2 < i.1
    let ok := ∀ S, valid S → (∑ z ∈ S, run z) ≤ 0
    (ok ↔ G n ≤ G 0 ∧ R ≤ c) ∧ (ok → ∀ S, valid S →
      ((∑ z ∈ S, run z)=0 ↔ ∀ z ∈ S, G z.2 - G z.1=c * boundaries n z.1 z.2)) := by
  classical
  intro ratio R run valid ok
  have singleton (l r : ℕ) (lt : l < r) (cap : r ≤ n) : valid {(l, r)} := by simp [valid, lt, cap]
  have one (good : ok) (l r : ℕ) (lt : l < r) (cap : r ≤ n) : run (l, r) ≤ 0 := by
    simpa only [sum_singleton] using good _ (singleton l r lt cap)
  constructor
  · constructor
    · intro good; constructor
      · by_cases zero : n=0
        · simp [zero]
        · have e := one good 0 n (Nat.pos_of_ne_zero zero) le_rfl
          simpa [run, boundaries] using e
      · apply max_le nc; apply sup'_le; rintro ⟨i, j⟩ _; dsimp [ratio]; split_ifs with hit
        · have e := one good i.val j.val hit.1 (by omega)
          apply (div_le_iff₀ hit.2).2; dsimp [run] at e; linarith
        · exact nc
    · rintro ⟨whole, th⟩ S validS; apply sum_nonpos; rintro ⟨l, r⟩ mem
      obtain ⟨lt, cap⟩ := validS.1 _ mem
      by_cases both : l=0 ∧ r=n
      · obtain ⟨rfl, rfl⟩ := both; simpa [run, boundaries] using whole
      · have pos : 0 < boundaries n l r := by dsimp [boundaries]; split_ifs <;> grind
        let a : Fin (n + 1) := ⟨l, by omega⟩; let b : Fin (n + 1) := ⟨r, by omega⟩
        have lb := (le_sup' ratio (mem_univ (a, b))).trans ((le_max_right 0 _).trans th)
        change (if l < r ∧ 0 < boundaries n l r then
          (G r - G l) / boundaries n l r else 0) ≤ c at lb
        rw [ite_eq_left ⟨lt, pos⟩] at lb
        have e := (div_le_iff₀ pos).1 lb; dsimp [run]; linarith
  · intro good S okS
    have term (z) (hz : z ∈ S) : run z ≤ 0 := one good z.1 z.2 (okS.1 _ hz).1 (okS.1 _ hz).2
    rw [sum_eq_zero_iff_of_nonpos term]; simp [run, sub_eq_zero]

end MathlibExt.GameTheory.ExcursionSwitchPrice
