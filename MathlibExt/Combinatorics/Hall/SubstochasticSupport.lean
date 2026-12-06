/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.Hall.Basic

/-!
# Injective support selections in substochastic matrices

Let `w : U → V → ℝ` be nonnegative with every row summing to `1` and every column summing to at
most `1` (a row-stochastic, column-substochastic matrix). Then there is an injective `f : U → V`
with `w u (f u) ≠ 0` for every `u`: for any set `s` of rows, `|s| = ∑_{u ∈ s} ∑_v w u v` is at most
the number of columns meeting the support of `s`, so Hall's marriage theorem applies.
-/

@[expose] public section

namespace Matrix

/-- A nonnegative matrix with row sums `1` and column sums at most `1` has an injective choice of a
nonzero entry in each row. -/
theorem exists_injective_apply_ne_zero_of_sum_eq_one_of_sum_le_one
    {U V : Type*} [Fintype U] [Fintype V]
    (w : U → V → ℝ)
    (hw : ∀ u v, 0 ≤ w u v)
    (hrow : ∀ u, ∑ v, w u v = 1)
    (hcol : ∀ v, ∑ u, w u v ≤ 1) :
    ∃ f : U → V, Function.Injective f ∧ ∀ u, w u (f u) ≠ 0 := by
  classical
  let A : U → Finset V :=
    fun u => Finset.univ.filter (fun v => w u v ≠ 0)
  have hpartial (s : Finset U) (v : V) :
      ∑ u ∈ s, w u v ≤ 1 := by
    calc
      ∑ u ∈ s, w u v ≤ ∑ u : U, w u v := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s)
        intro u hu hnot
        exact hw u v
      _ ≤ 1 := hcol v
  have hcard (s : Finset U) :
      (s.card : ℝ) ≤ ((s.biUnion A).card : ℝ) := by
    calc
      (s.card : ℝ) = ∑ u ∈ s, (1 : ℝ) := by simp
      _ = ∑ u ∈ s, ∑ v : V, w u v := by
        apply Finset.sum_congr rfl
        intro u hu
        rw [hrow u]
      _ = ∑ v : V, ∑ u ∈ s, w u v := by
        rw [Finset.sum_comm]
      _ = ∑ v ∈ s.biUnion A, ∑ u ∈ s, w u v := by
        symm
        apply Finset.sum_subset (Finset.subset_univ _)
        intro v hv hvN
        apply Finset.sum_eq_zero
        intro u hu
        have hvnot : v ∉ A u := by
          intro hvA
          exact hvN (Finset.mem_biUnion.mpr ⟨u, hu, hvA⟩)
        simpa [A] using hvnot
      _ ≤ ∑ v ∈ s.biUnion A, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro v hv
        exact hpartial s v
      _ = ((s.biUnion A).card : ℝ) := by simp
  have hhall : ∀ s : Finset U, s.card ≤ (s.biUnion A).card := by
    intro s
    exact_mod_cast hcard s
  have hex :
      ∃ f : U → V, Function.Injective f ∧ ∀ u, f u ∈ A u := by
    exact (Finset.all_card_le_biUnion_card_iff_exists_injective A).1 hhall
  simpa [A] using hex

end Matrix
