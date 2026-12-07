/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.LocallyIntegerPolynomialLipIUnionIff

/-!
# Tests for locally integer polynomial functions on a union

Two proper cofinite sets cover the integers and satisfy the progression-intersection hypothesis,
including its diagonal cases. The union equivalence implies that the triangular-number function
fails to be locally integer polynomial on at least one of these sets.

## References

* Alexander Borisov, *Locally Integer Polynomial Functions*, INTEGERS 25 (2025),
  Article A41, Theorem 9 (`integers-2025-A41-thm-9`) and Example 2.
-/

namespace MathlibExtTest.Algebra.LocallyIntegerPolynomialLipIUnionIff

open MetaMathlibExt

private def cofinite (i : Bool) : Set ℤ := {x | x ≠ if i then 0 else 1}

private theorem cofinite_proper (i : Bool) : cofinite i ≠ Set.univ := by
  intro h
  have hm : (if i then 0 else 1 : ℤ) ∈ cofinite i := h.symm ▸ Set.mem_univ _
  exact hm rfl

private theorem cofinite_union : (⋃ i, cofinite i) = Set.univ := by
  apply Set.eq_univ_of_forall
  intro x
  by_cases hx : x = 0
  · exact Set.mem_iUnion.mpr ⟨false, by simp [cofinite, hx]⟩
  · exact Set.mem_iUnion.mpr ⟨true, hx⟩

private theorem cofinite_intersections (i j : Bool) (a : ℤ) (_ha : a ∈ cofinite i)
    (b : ℤ) (_hb : b ∈ cofinite j) (hab : a ≠ b) :
    (cofinite i ∩ cofinite j ∩ {x | ∃ n : ℤ, x = a + (b - a) * n}).Infinite := by
  have hinj : Function.Injective (fun n : ℤ => a + (b - a) * n) := by
    intro m n h
    exact mul_left_cancel₀ (sub_ne_zero.mpr hab.symm) (add_left_cancel h)
  have h := (Set.infinite_range_of_injective hinj).sdiff
    (Set.toFinite ({if i then 0 else 1, if j then 0 else 1} : Set ℤ))
  apply h.mono
  intro x hx
  obtain ⟨⟨n, rfl⟩, hne⟩ := hx
  refine ⟨⟨?_, ?_⟩, ⟨n, rfl⟩⟩
  · intro hi
    exact hne (Or.inl hi)
  · intro hj
    exact hne (Or.inr (Set.mem_singleton_iff.mpr hj))

example (f : ℤ → ℤ) :
    Set.univ.domRestrict f ∈ lipSubring Set.univ ↔
      ∀ i : Bool, (cofinite i).domRestrict f ∈ lipSubring (cofinite i) := by
  have h := lip_iUnion_iff cofinite f cofinite_intersections
  rw [cofinite_union] at h
  exact h

example : ∃ i : Bool,
    (cofinite i).domRestrict (fun x : ℤ => x * (x + 1) / 2) ∉ lipSubring (cofinite i) := by
  by_contra h
  push Not at h
  have hu := (lip_iUnion_iff cofinite (fun x : ℤ => x * (x + 1) / 2)
    cofinite_intersections).mpr h
  rw [cofinite_union] at hu
  exact triangular_not_mem_lipSubring_univ hu

example : ∀ i : Bool, cofinite i ≠ Set.univ := cofinite_proper

end MathlibExtTest.Algebra.LocallyIntegerPolynomialLipIUnionIff
