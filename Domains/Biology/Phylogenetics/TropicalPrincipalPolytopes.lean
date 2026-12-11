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
public import Mathlib.Data.Fintype.Prod
public import MathlibExt.Geometry.Tropical.PolytopeProjection
import Mathlib.Tactic.Linarith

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

/-- For a type of leaves `X`, off-diagonal pair coordinates are indexed by ordered pairs of
unequal leaves. Symmetric arrays give the same value on the two orders.
Sources: Yoshida, *Mathematics* 13 (2025), 1776, §3; ordered indexing used here. -/
abbrev DistinctPair (X : Type*) := {e : X × X // e.1 ≠ e.2}

/-- A nontrivial leaf type has an off-diagonal pair.
Sources: derived from the pair indexing in Yoshida, *Mathematics* 13 (2025), 1776, §3. -/
instance : Nonempty (DistinctPair X) := by
  let a : X := Classical.ofNonempty
  obtain ⟨b, hb⟩ := exists_ne a
  exact ⟨⟨(b, a), hb⟩⟩

/-- Restrict a real pairwise dissimilarity array to the off-diagonal leaf pairs.
Sources: Yoshida, *Mathematics* 13 (2025), 1776, §3. -/
abbrev coordinates (d : X → X → ℝ) (e : DistinctPair X) := d e.val.1 e.val.2

/-- For two real arrays on a finite nontrivial set of leaves, take the tropical distance over
all ordered off-diagonal pairs. For symmetric arrays this repeats every unordered coordinate
twice, with no change to either extremum. The diagonal is ignored.
Sources: Yoshida, *Mathematics* 13 (2025), 1776, Definition 3 and §3. -/
noncomputable def pairDistance (d e : X → X → ℝ) : ℝ :=
  TropicalPolytope.distance (coordinates d) (coordinates e)

private theorem projectionBound (d e : X → X → ℝ) (c : ℝ)
    (h : ∀ p : DistinctPair X, coordinates d p ≤ coordinates e p + c) (i j : X) :
    cladeProjection d i j ≤ cladeProjection e i j + c := by
  have hrow (a : X) : leafMinimum d a ≤ leafMinimum e a + c := by
    apply sub_le_iff_le_add.mp
    apply (le_leafMinimum_iff ..).mpr
    intro b hb
    have h₁ := (le_leafMinimum_iff d a _).mp le_rfl b hb
    have h₂ : d a b ≤ e a b + c := h ⟨(a, b), hb.symm⟩
    linarith
  apply max_le
  · have h₁ : leafMinimum e i ≤ cladeProjection e i j := le_max_left ..
    linarith [hrow i]
  · have h₁ : leafMinimum e j ≤ cladeProjection e i j := le_max_right ..
    linarith [hrow j]

/-- On any finite set of at least two leaves, applying the extreme-clade row-minimum formula
to both real arrays cannot increase their tropical distance over off-diagonal pairs.
Sources: Yoshida, *Mathematics* 13 (2025), 1776, Proposition 3; direct proof for Definition 13. -/
theorem cladeProjection_nonexpansive (d e : X → X → ℝ) :
    pairDistance (cladeProjection d) (cladeProjection e) ≤ pairDistance d e :=
  TropicalPolytope.distance_le_of_shift_bounds (coordinates d) (coordinates e)
    (coordinates (cladeProjection d)) (coordinates (cladeProjection e))
    (fun c h p => projectionBound d e c h p.val.1 p.val.2)
    (fun c h p => projectionBound e d c h p.val.1 p.val.2)

/-- A real array represents a point of projective ultrametric tree space if it is symmetric
and satisfies the three-point inequality on all distinct triples. Diagonal entries are ignored;
a common additive shift on off-diagonal entries does not change the represented point.
Sources: Yoshida, *Mathematics* 13 (2025), 1776, §3, Theorem 2. -/
def IsTreeRepresentative (d : X → X → ℝ) : Prop :=
  (∀ i j, d i j = d j i) ∧
    ∀ i j k, i ≠ j → j ≠ k → i ≠ k → d i j ≤ max (d i k) (d k j)

/-- Given finitely many observations and a finite nonempty indexed vertex family on at least
two finite leaves, the family is principal if all observations and vertices represent trees
and its total tropical distance to the generated hull is minimal among tree vertex families
with the same index set. With `s` indices this is the order-`s-1` objective.
Sources: Yoshida, *Mathematics* 13 (2025), 1776, Definition 14 and Problem 1. -/
def IsPrincipalFamily {K : Type*} [Fintype K] [Nonempty K] (sample : List (X → X → ℝ))
    (V : K → X → X → ℝ) : Prop :=
  (∀ u ∈ sample, IsTreeRepresentative u) ∧ (∀ k, IsTreeRepresentative (V k)) ∧
    ∀ W : K → X → X → ℝ, (∀ k, IsTreeRepresentative (W k)) →
      TropicalPolytope.fittingLoss (sample.map coordinates) (fun k => coordinates (V k)) ≤
        TropicalPolytope.fittingLoss (sample.map coordinates) (fun k => coordinates (W k))

/-- Starting at any symmetric tree representative on finite nontrivial leaves, the projected
iterates remain symmetric tree representatives for every sequence of raw directions and steps.
Sources: derived from Yoshida, *Mathematics* 13 (2025), 1776, §4 and Definitions 12–13. -/
theorem projectedIterate_isTreeRepresentative {d : X → X → ℝ} (hd : IsTreeRepresentative d)
    (g : ℕ → X → X → ℝ) (α : ℕ → ℝ) (n : ℕ) : IsTreeRepresentative (projectedIterate d g α n) := by
  refine ⟨?_, projectedIterate_threePoint d g α hd.2 n⟩
  cases n with
  | zero => exact hd.1
  | succ n => exact fun _ _ => max_comm ..

end Phylogenetics.TropicalPCA
