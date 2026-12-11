/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Basic.Real.Basic

/-!
# The extreme-clade update on pairwise tree coordinates

Only off-diagonal entries represent pair distances. An extreme-clade generator is finite
(with value zero) on pairs not wholly in its clade, and minus infinity on the other pairs.
Taking the complement of a single leaf suffices to compute the maximum in the projection
formula. The resulting update satisfies the three-point condition. Its range need not include
every ultrametric: two disjoint cherries on four leaves give a counterexample.
-/

@[expose] public section

namespace Phylogenetics.TropicalPCA

variable {X : Type*} [Fintype X] [DecidableEq X] [Nontrivial X]

/-- For a finite set of at least two leaves, the height of leaf `i` in a real dissimilarity
array is the minimum of its off-diagonal entries `d i j` over all `j ≠ i`.
Sources: derived from R. Yoshida, *Mathematics* 13 (2025), 1776, Definitions 12–13. -/
noncomputable def leafMinimum (d : X → X → ℝ) (i : X) : ℝ :=
    (Finset.univ.erase i).inf' (by
      obtain ⟨j, hj⟩ := exists_ne i
      exact ⟨j, Finset.mem_erase.mpr ⟨hj, Finset.mem_univ _⟩⟩) (d i)

/-- For a finite set of at least two leaves, `t` bounds the off-diagonal row minimum at `i`
from below exactly when it bounds each `d i j` with `j ≠ i` from below.
Sources: derived from Yoshida, *Mathematics* 13 (2025), 1776, Definition 13. -/
theorem le_leafMinimum_iff (d : X → X → ℝ) (i : X) (t : ℝ) :
    t ≤ leafMinimum d i ↔ ∀ j, j ≠ i → t ≤ d i j := by
  constructor
  · intro h j hj
    exact h.trans (Finset.inf'_le (d i) (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ _⟩))
  · intro h
    exact (Finset.le_inf'_iff ..).mpr fun j hj => h j (Finset.mem_erase.mp hj).1

/-- For a finite set of at least two leaves and a real dissimilarity array, assign to the pair
`i,j` the larger of their two off-diagonal row minima. Only `i ≠ j` is a tree coordinate.
For symmetric arrays on at least three leaves this evaluates the extreme-clade max-min formula.
Sources: Yoshida, *Mathematics* 13 (2025), 1776, Definitions 12–13; simplification derived here. -/
noncomputable def cladeProjection (d : X → X → ℝ) (i j : X) : ℝ :=
  max (leafMinimum d i) (leafMinimum d j)

/-- For a symmetric real array on at least three finite leaves, the extreme-clade projection at
`i,j` is at least `t` exactly when some proper clade with at least two leaves excludes an
endpoint and all distinct pairs not wholly inside that clade have value at least `t`.
This is the threshold characterization of the maximum over clades of their support minima.
Sources: Yoshida, *Mathematics* 13 (2025), 1776, Definitions 12 and 13; equivalence derived here. -/
theorem le_cladeProjection_iff (d : X → X → ℝ) (hs : ∀ a b, d a b = d b a)
    (hm : 3 ≤ Fintype.card X) (i j : X) (t : ℝ) :
    t ≤ cladeProjection d i j ↔ ∃ s : Finset X, 2 ≤ s.card ∧ s ≠ Finset.univ ∧
      (i ∉ s ∨ j ∉ s) ∧ ∀ a b, a ≠ b → (a ∉ s ∨ b ∉ s) → t ≤ d a b := by
  change t ≤ max _ _ ↔ _
  rw [le_max_iff]
  constructor
  · intro h
    obtain ⟨k, hk, ht⟩ : ∃ k, (i = k ∨ j = k) ∧ t ≤ leafMinimum d k :=
      h.elim (fun hi => ⟨i, Or.inl rfl, hi⟩) (fun hj => ⟨j, Or.inr rfl, hj⟩)
    refine ⟨Finset.univ.erase k, ?_, ?_, ?_, ?_⟩
    · rw [Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ]
      omega
    · intro he
      have hn := Finset.notMem_erase k (Finset.univ : Finset X)
      rw [he] at hn
      exact hn (Finset.mem_univ _)
    · simpa using hk
    · intro a b hab hout
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, not_not] at hout
      rcases hout with rfl | rfl
      · exact (le_leafMinimum_iff ..).mp ht b hab.symm
      · rw [hs a b]
        exact (le_leafMinimum_iff ..).mp ht a hab
  · rintro ⟨s, -, -, hout, hall⟩
    rcases hout with hi | hj
    · exact Or.inl ((le_leafMinimum_iff ..).mpr fun b hb => hall i b hb.symm (Or.inl hi))
    · exact Or.inr ((le_leafMinimum_iff ..).mpr fun b hb => hall j b hb.symm (Or.inl hj))

/-- On a finite set with at least two leaves, for any real array and any three leaves, the
extreme-clade output obeys the ultrametric three-point inequality on their pair coordinates.
Sources: derived from Yoshida, *Mathematics* 13 (2025), 1776, Definitions 12–13. -/
theorem cladeProjection_threePoint (d : X → X → ℝ) (i j k : X) :
    cladeProjection d i j ≤ max (cladeProjection d i k) (cladeProjection d k j) := by
  exact max_le ((le_max_left ..).trans (le_max_left ..))
    ((le_max_right ..).trans (le_max_right ..))

/-- For real pair coordinates on a finite set with at least two leaves, raw directions `g` and
step sizes `α` (both time-dependent), start at `d` and apply the extreme-clade formula after
subtracting `α n * g n` coordinatewise at each step. No gradient or descent claim is assumed.
Sources: Yoshida, *Mathematics* 13 (2025), 1776, Theorem 3, projected update in §4. -/
noncomputable def projectedIterate (d : X → X → ℝ) (g : ℕ → X → X → ℝ) (α : ℕ → ℝ) :
    ℕ → X → X → ℝ
  | 0 => d
  | n + 1 => cladeProjection (fun i j => projectedIterate d g α n i j - α n * g n i j)

/-- For finite nontrivial leaves, every iterate from initial real pair coordinates satisfying
the three-point inequality on distinct triples still satisfies it, for any directions and steps.
Sources: derived from the projected update of Yoshida, *Mathematics* 13 (2025), 1776, §4. -/
theorem projectedIterate_threePoint (d : X → X → ℝ) (g : ℕ → X → X → ℝ) (α : ℕ → ℝ)
    (hd : ∀ i j k, i ≠ j → j ≠ k → i ≠ k → d i j ≤ max (d i k) (d k j))
    (n : ℕ) (i j k : X) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    projectedIterate d g α n i j ≤ max (projectedIterate d g α n i k)
      (projectedIterate d g α n k j) := by
  cases n with
  | zero => exact hd i j k hij hjk hik
  | succ n => exact cladeProjection_threePoint _ i j k

end Phylogenetics.TropicalPCA
