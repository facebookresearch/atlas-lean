/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Additive.BoundedSubsetSums
public import Mathlib.Data.Finset.Prod

/-!
# Computing bounded subset sums with a small upper cutoff

When only subsets of size one or two are allowed, the sumset is the union of the input set
and the sums of distinct pairs. In the mixed-sign bound, under `1 ≤ α < n + p - β < n ≤ p`,
the upper cutoff `n + p - β` is smaller than both sign counts, and the bound subtracts a
triangular correction for each sign.

## References

* Raj Kumar Mistri, *Subset and Subsequence Sums with Bounded Numbers of Terms*, INTEGERS 24
  (2024), Article A116, pp. 1–35, Theorem 7, Case I (the two cutoff corrections).
-/

set_option autoImplicit false

namespace MetaMathlibExt

open Finset

/-- **Bounded sums of one or two elements.** For a finite set in an additive commutative monoid,
if subtracting `β` from the cardinality leaves `2`, the subset sums with lower bound `1` are
exactly the elements of the set and the sums of two distinct elements. -/
public theorem boundedSubsetSums_one_eq_union_offDiag {G : Type*} [AddCommMonoid G]
    [DecidableEq G] (A : Finset G) (β : ℕ) (h : A.card - β = 2) :
    boundedSubsetSums 1 β A = A ∪ A.offDiag.image (fun ab => ab.1 + ab.2) := by
  ext x
  simp only [boundedSubsetSums, h, mem_biUnion, mem_Icc, restrictedSumset, mem_image,
    mem_powersetCard, mem_union, mem_offDiag]
  constructor
  · rintro ⟨m, hm, B, ⟨hBA, hcard⟩, rfl⟩
    rcases (show m = 1 ∨ m = 2 by omega) with rfl | rfl
    · obtain ⟨a, rfl⟩ := card_eq_one.mp hcard
      exact Or.inl (by simpa using hBA (mem_singleton_self a))
    · obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp hcard
      exact Or.inr ⟨(a, b), ⟨hBA (by simp), hBA (by simp), hab⟩, by simp [hab]⟩
  · rintro (hx | ⟨⟨a, b⟩, ⟨ha, hb, hab⟩, rfl⟩)
    · exact ⟨1, by decide, {x}, ⟨by simpa using hx, by simp⟩, by simp⟩
    · exact ⟨2, by decide, {a, b}, ⟨by simp [insert_subset, ha, hb],
        card_eq_two.mpr ⟨a, b, hab, rfl⟩⟩, by simp [hab]⟩

/-- **Mixed-sign bound with two upper-cutoff corrections.** For natural numbers satisfying
`1 ≤ α < n + p - β < n ≤ p`, the mixed-sign bound is `T(p) + T(n) + 1` minus the two
penalties `T(β - n)` and `T(β - p)`, where `T(x) = x(x+1)/2` over the integers. -/
public theorem mixedSignSubsetSumBound_eq_of_cutoff_lt (n p α β : ℕ) (hα : 1 ≤ α)
    (hαh : α < n + p - β) (hhn : n + p - β < n) (hnp : n ≤ p) :
    let T (x : ℤ) := x * (x + 1) / 2
    mixedSignSubsetSumBound n p α β = T p + T n + 1 - T ((β : ℤ) - n) - T ((β : ℤ) - p) := by
  have h : (1 : ℤ) ≤ α ∧ (α : ℤ) < (n : ℤ) + p - β ∧ (n : ℤ) + p - β < n ∧
      (n : ℤ) ≤ p := by
    omega
  simp [mixedSignSubsetSumBound, h]

end MetaMathlibExt
