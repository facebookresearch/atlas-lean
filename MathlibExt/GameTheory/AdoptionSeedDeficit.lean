/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Card
import Mathlib.Tactic

/-! # Sharp rank deficit for an irreversible adoption cascade -/

@[expose] public section
namespace MathlibExt.GameTheory.AdoptionSeedDeficit
open Finset

/-- **An order completing adoption from a given seed count.** There are $n$ individuals
with integer thresholds in nondecreasing order, indexed from zero. A seed is active at
once. An unseeded individual can join irreversibly once at least its threshold number are
active. A successful order lists all nonseeds without repetition; all unlisted individuals
are the seeds. At its zero-based position $j$ the joining individual sees $s+j$ active.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 4.1.2, p. 75, illustrates coordination
incentives. This integer-threshold adoption rule is defined here. -/
def Full (n : ℕ) (r : ℕ → ℕ) (s : ℕ) := s ≤ n ∧ ∃ order : Fin (n - s) → Fin n,
  Function.Injective order ∧ ∀ j, r (order j).val ≤ s + j.val

/-- **Minimum seed count for universal adoption.** Write $r_i$ for the ordered thresholds
and let $D$ be the greatest of $\min(n-i,\max(0,r_i-i))$ over $0≤i<n$, or zero for an
empty population. A seed count $s$ permits full adoption exactly when $D≤s≤n$. Whenever
this holds, the $s$ highest-indexed people may be seeded and the rest can join in increasing
index order. Thresholds may exceed the population size and equal thresholds need not be
ordered specially. This minimizes the number of seeds, not the time until adoption.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 4.1.2, p. 75, concerns a benefit from
coordination. The complete cascade test and sharp seed deficit are proved here. -/
theorem minimum (n : ℕ) (r : ℕ → ℕ) (sorted : Monotone r) :
    let D := (range n).sup (fun i => min (n - i) (r i - i))
    IsLeast {s | Full n r s} D ∧ ∀ s, (Full n r s ↔ s ∈ Set.Icc D n) ∧
      (s ∈ Set.Icc D n → ∀ i < n - s, r i ≤ s + i) := by
  intro D
  have dn : D ≤ n := Finset.sup_le fun i _ => (min_le_left ..).trans (Nat.sub_le ..)
  have lower s (ok : Full n r s) : D ≤ s := by
    obtain ⟨sn, f, inj, step⟩ := ok; apply Finset.sup_le; intro i _
    by_contra! bad
    have endpt : i < n - s := by omega
    have large : ∃ j : Fin (i + 1), i ≤ (f ⟨j.val, by omega⟩).val := by
      by_contra! small
      let g := fun j : Fin (i + 1) => (⟨(f ⟨j.val, by omega⟩).val, small j⟩ : Fin i)
      have gi : Function.Injective g := by
        intro a b eq; apply Fin.ext; have z := congrArg Fin.val eq
        exact congrArg (fun t : Fin (n - s) => t.val) (inj (Fin.ext z))
      have contra := Fintype.card_le_of_injective g gi; simp at contra
    obtain ⟨j, hj⟩ := large
    have up := (sorted hj).trans (step ⟨j.val, by omega⟩)
    change r i ≤ s + j.val at up; omega
  have early s (h : D ≤ s) i (small : i < n - s) : r i ≤ s + i := by
    have idx : i ∈ range n := mem_range.mpr (by omega)
    have di : min (n - i) (r i - i) ≤ D :=
      Finset.le_sup (f := fun j => min (n - j) (r j - j)) idx
    omega
  have exactBand s : Full n r s ↔ s ∈ Set.Icc D n := by
    constructor
    · intro ok; exact ⟨lower s ok, ok.1⟩
    · rintro ⟨ds, sn⟩
      exact ⟨sn, fun j => ⟨j.val, by omega⟩,
        fun _ _ e => Fin.ext (congrArg (fun u : Fin n => u.val) e),
        fun j => early s ds j.val j.isLt⟩
  exact ⟨⟨(exactBand D).2 ⟨le_rfl, dn⟩, fun _ h => lower _ h⟩,
    fun s => ⟨exactBand s, fun h => early s h.1⟩⟩

end MathlibExt.GameTheory.AdoptionSeedDeficit
