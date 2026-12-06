/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Max
import Mathlib.Order.BooleanAlgebra.Basic

/-!
# Sums of the largest terms

For a function `f` on a type `ι` with values in a linearly ordered cancellative additive
commutative monoid, call a finite set `s ⊆ ι` a set of largest terms if `f j ≤ f i` for all
`i ∈ s` and `j ∉ s`; ties are allowed. Such sets of every size `m ≤ |ι|` exist when `ι` is
finite, and they are exactly the sets of their size with the largest sum, or, for finite `ι`, with
the smallest sum over their complement. For real-valued `c`, the complement sum of the squares `c_i²` is smallest exactly when
`s` holds the largest `|c_i|`.

## Main results

* `Finset.exists_card_eq_forall_le`: sets of largest terms of every size `m ≤ |ι|` exist.
* `Finset.sum_le_sum_of_forall_le_of_card_eq`: a set of largest terms has the largest sum.
* `Finset.forall_sum_le_iff_forall_le`: the sets with the largest sum among the sets of their size
  are the sets of largest terms.
* `Finset.forall_sum_compl_le_iff_forall_le`: the sets whose complement has the smallest sum are
  the sets of largest terms.
* `Finset.forall_sum_compl_sq_le_iff_forall_abs_le`: the sets whose complement has the smallest
  sum of squares are those holding the largest absolute values.
-/

@[expose] public section

namespace Finset

variable {ι M : Type*} [AddCommMonoid M] [LinearOrder M] [IsOrderedCancelAddMonoid M]

/-- **Sets of largest terms exist.** For a function `f` from a finite type `ι` to a linear order
and a natural number `m ≤ |ι|`, there is a set `s ⊆ ι` of `m` elements such that `f j ≤ f i` for
all `i ∈ s` and `j ∉ s`.

Source: derived here: by induction on `m`, adding to a set of `m` largest terms an element outside
it at which `f` is largest. -/
theorem exists_card_eq_forall_le [Fintype ι] {α : Type*} [LinearOrder α] (f : ι → α) {m : ℕ}
    (hm : m ≤ Fintype.card ι) : ∃ s : Finset ι, #s = m ∧ ∀ i ∈ s, ∀ j ∉ s, f j ≤ f i := by
  classical
  induction m with
  | zero => exact ⟨∅, rfl, by simp⟩
  | succ m ih =>
    obtain ⟨s, hs, hf⟩ := ih (Nat.le_of_succ_le hm)
    obtain ⟨b, hb, hmax⟩ := sᶜ.exists_max_image f (by rw [← card_pos, card_compl, hs]; omega)
    refine ⟨insert b s, by rw [card_insert_of_notMem (mem_compl.1 hb), hs], fun i hi j hj => ?_⟩
    rw [mem_insert, not_or] at hj
    rcases mem_insert.1 hi with rfl | hi
    · exact hmax j (mem_compl.2 hj.2)
    · exact hf i hi j hj.2

/-- **A set of largest terms has the largest sum.** Let `f` be a function from `ι` to a linearly
ordered cancellative additive commutative monoid and `s` a finite set. If `f j ≤ f i` for all
`i ∈ s` and `j ∉ s`, then `∑_{i ∈ t} f i ≤ ∑_{i ∈ s} f i` for every finite set `t` with as many
elements as `s`.

Source: derived here: `t \ s` and `s \ t` have equally many elements, and every term on `t \ s` is
at most the smallest term on `s \ t`. -/
theorem sum_le_sum_of_forall_le_of_card_eq {s t : Finset ι} {f : ι → M}
    (hf : ∀ i ∈ s, ∀ j ∉ s, f j ≤ f i) (hts : #t = #s) : ∑ i ∈ t, f i ≤ ∑ i ∈ s, f i := by
  classical
  rw [← sum_sdiff_le_sum_sdiff]
  have hcard : #(t \ s) = #(s \ t) := card_sdiff_comm hts
  rcases (s \ t).eq_empty_or_nonempty with h | h
  · rw [h, card_empty, card_eq_zero] at hcard
    rw [h, hcard]
  · obtain ⟨i₀, hi₀, hmin⟩ := (s \ t).exists_min_image f h
    calc ∑ j ∈ t \ s, f j ≤ #(t \ s) • f i₀ :=
          sum_le_card_nsmul _ _ _ fun j hj => hf i₀ (mem_sdiff.1 hi₀).1 j (mem_sdiff.1 hj).2
      _ = #(s \ t) • f i₀ := by rw [hcard]
      _ ≤ ∑ i ∈ s \ t, f i := card_nsmul_le_sum _ _ _ hmin

/-- **Largest sums come from sets of largest terms.** For a function `f` from `ι` to a linearly
ordered cancellative additive commutative monoid and a finite set `s`,
`∑_{i ∈ t} f i ≤ ∑_{i ∈ s} f i` for every finite set `t` with as many elements as `s` if and only
if `f j ≤ f i` for all `i ∈ s` and `j ∉ s`.

Source: derived here: one direction is `sum_le_sum_of_forall_le_of_card_eq`; for the other,
exchanging some `i ∈ s` for some `j ∉ s` with `f i < f j` would give a larger sum. -/
theorem forall_sum_le_iff_forall_le {s : Finset ι} {f : ι → M} :
    (∀ t : Finset ι, #t = #s → ∑ i ∈ t, f i ≤ ∑ i ∈ s, f i) ↔ ∀ i ∈ s, ∀ j ∉ s, f j ≤ f i := by
  classical
  refine ⟨fun h i hi j hj => ?_, fun h t ht => sum_le_sum_of_forall_le_of_card_eq h ht⟩
  have hj' : j ∉ s.erase i := fun h' => hj (mem_of_mem_erase h')
  have hle := h (insert j (s.erase i)) (by
    rw [card_insert_of_notMem hj', card_erase_of_mem hi]
    have := card_pos.2 ⟨i, hi⟩
    omega)
  rw [sum_insert hj', ← add_sum_erase s f hi] at hle
  exact le_of_add_le_add_right hle

/-- **Smallest remainders come from discarding the smallest terms.** For a finite type `ι`, a
function `f` from `ι` to a linearly ordered cancellative additive commutative monoid and a set
`s ⊆ ι`, `∑_{i ∉ s} f i ≤ ∑_{i ∉ t} f i` for every set `t ⊆ ι` with as many elements as `s` if
and only if `f j ≤ f i` for all `i ∈ s` and `j ∉ s`.

Source: derived here: comparing the sums over `sᶜ` and `tᶜ` is comparing those over `t \ s` and
`s \ t`, as for the sums over `t` and `s` in `forall_sum_le_iff_forall_le`. -/
theorem forall_sum_compl_le_iff_forall_le [Fintype ι] [DecidableEq ι] {s : Finset ι}
    {f : ι → M} :
    (∀ t : Finset ι, #t = #s → ∑ i ∈ sᶜ, f i ≤ ∑ i ∈ tᶜ, f i) ↔ ∀ i ∈ s, ∀ j ∉ s, f j ≤ f i := by
  rw [← forall_sum_le_iff_forall_le]
  refine forall_congr' fun t => imp_congr_right fun _ => ?_
  rw [← sum_sdiff_le_sum_sdiff (s := sᶜ) (t := tᶜ), compl_sdiff_compl, compl_sdiff_compl,
    sum_sdiff_le_sum_sdiff]

/-- **Smallest remainders of squares.** For a finite type `ι`, a function `c` from `ι` to a
linearly ordered commutative ring and a set `s ⊆ ι`, `∑_{i ∉ s} c_i² ≤ ∑_{i ∉ t} c_i²` for every
set `t ⊆ ι` with as many elements as `s` if and only if `|c_j| ≤ |c_i|` for all `i ∈ s` and
`j ∉ s`.

Source: derived here: `forall_sum_compl_le_iff_forall_le` for the squares, since `c_j² ≤ c_i²` if
and only if `|c_j| ≤ |c_i|`. -/
theorem forall_sum_compl_sq_le_iff_forall_abs_le {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] [Fintype ι] [DecidableEq ι] {s : Finset ι} {c : ι → R} :
    (∀ t : Finset ι, #t = #s → ∑ i ∈ sᶜ, c i ^ 2 ≤ ∑ i ∈ tᶜ, c i ^ 2) ↔
      ∀ i ∈ s, ∀ j ∉ s, |c j| ≤ |c i| := by
  rw [forall_sum_compl_le_iff_forall_le]
  simp only [sq_le_sq]

end Finset
