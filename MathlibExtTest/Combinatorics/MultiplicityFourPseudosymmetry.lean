/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.MultiplicityFourPseudosymmetry

namespace MetaMathlibExt

private theorem mem_four_pair_iff {a n : ℕ} :
    n ∈ AddSubmonoid.closure ({4, a} : Set ℕ) ↔ ∃ i j : ℕ, 4 * i + a * j = n := by
  simpa [smul_eq_mul, Nat.mul_comm] using AddSubmonoid.mem_closure_pair 4 a n

private theorem mem_four_triple_iff {a b n : ℕ} :
    n ∈ AddSubmonoid.closure ({4, a, b} : Set ℕ) ↔
      ∃ i j k : ℕ, 4 * i + (a * j + b * k) = n := by
  rw [Set.insert_eq, AddSubmonoid.closure_union, AddSubmonoid.mem_sup]
  constructor
  · rintro ⟨u, hu, v, hv, rfl⟩
    obtain ⟨i, rfl⟩ := AddSubmonoid.mem_closure_singleton.mp hu
    obtain ⟨j, k, rfl⟩ := (AddSubmonoid.mem_closure_pair a b v).mp hv
    exact ⟨i, j, k, by simp [smul_eq_mul, Nat.mul_comm]⟩
  · rintro ⟨i, j, k, rfl⟩
    refine ⟨4 * i, ?_, a * j + b * k, ?_, rfl⟩
    · exact AddSubmonoid.mem_closure_singleton.mpr ⟨i, by simp [smul_eq_mul, Nat.mul_comm]⟩
    · exact (AddSubmonoid.mem_closure_pair a b _).mpr
        ⟨j, k, by simp [smul_eq_mul, Nat.mul_comm]⟩

-- One member in each residue certifies that every number above the proposed last gap belongs.
private theorem mem_above {S : AddSubmonoid ℕ} {F : ℕ} (h4 : 4 ∈ S)
    (h1 : F + 1 ∈ S) (h2 : F + 2 ∈ S) (h3 : F + 3 ∈ S) (h4' : F + 4 ∈ S)
    (n : ℕ) (hn : F < n) : n ∈ S := by
  have step (k : ℕ) (hk : k ∈ S) (hkn : k ≤ n) (hr : k % 4 = n % 4) : n ∈ S := by
    have heq : (n / 4 - k / 4) * 4 + k = n := by omega
    rw [← heq, ← smul_eq_mul]
    exact add_mem (nsmul_mem h4 _) hk
  by_cases e1 : (F + 1) % 4 = n % 4
  · exact step (F + 1) h1 (by omega) e1
  by_cases e2 : (F + 2) % 4 = n % 4
  · exact step (F + 2) h2 (by omega) e2
  by_cases e3 : (F + 3) % 4 = n % 4
  · exact step (F + 3) h3 (by omega) e3
  exact step (F + 4) h4' (by omega) (by omega)

private theorem not_mem_four {n : ℕ} (h : n % 4 ≠ 0) :
    n ∉ AddSubmonoid.closure ({4} : Set ℕ) := by
  intro hn
  obtain ⟨i, hi⟩ := AddSubmonoid.mem_closure_singleton.mp hn
  simp only [smul_eq_mul] at hi
  omega

-- The even generator can occur either after or before the odd generator.
example : ¬ (Even (7 : ℕ) ∧ ∀ x ≤ 7, x ≠ 7 / 2 →
    (x ∈ AddSubmonoid.closure ({4, 5, 6} : Set ℕ) ↔
      7 - x ∉ AddSubmonoid.closure ({4, 5, 6} : Set ℕ))) := by
  have hb : 6 ∉ AddSubmonoid.closure ({4, 5} : Set ℕ) := by
    rw [mem_four_pair_iff]
    rintro ⟨i, j, h⟩
    omega
  have hF : 7 ∉ AddSubmonoid.closure ({4, 5, 6} : Set ℕ) := by
    rw [mem_four_triple_iff]
    rintro ⟨i, j, k, h⟩
    omega
  have hmax : ∀ n, 7 < n → n ∈ AddSubmonoid.closure ({4, 5, 6} : Set ℕ) := by
    apply mem_above (AddSubmonoid.subset_closure (by simp))
    · exact mem_four_triple_iff.mpr ⟨2, 0, 0, rfl⟩
    · exact mem_four_triple_iff.mpr ⟨1, 1, 0, rfl⟩
    · exact mem_four_triple_iff.mpr ⟨1, 0, 1, rfl⟩
    · exact mem_four_triple_iff.mpr ⟨0, 1, 1, rfl⟩
  intro h
  have h' := (numericalSemigroup_four_pseudoSymmetric_iff (by decide) (by decide)
    (not_mem_four (by decide)) hb hF hmax).mp h
  omega

example : ¬ (Even (9 : ℕ) ∧ ∀ x ≤ 9, x ≠ 9 / 2 →
    (x ∈ AddSubmonoid.closure ({4, 6, 7} : Set ℕ) ↔
      9 - x ∉ AddSubmonoid.closure ({4, 6, 7} : Set ℕ))) := by
  have hb : 7 ∉ AddSubmonoid.closure ({4, 6} : Set ℕ) := by
    rw [mem_four_pair_iff]
    rintro ⟨i, j, h⟩
    omega
  have hF : 9 ∉ AddSubmonoid.closure ({4, 6, 7} : Set ℕ) := by
    rw [mem_four_triple_iff]
    rintro ⟨i, j, k, h⟩
    omega
  have hmax : ∀ n, 9 < n → n ∈ AddSubmonoid.closure ({4, 6, 7} : Set ℕ) := by
    apply mem_above (AddSubmonoid.subset_closure (by simp))
    · exact mem_four_triple_iff.mpr ⟨1, 1, 0, rfl⟩
    · exact mem_four_triple_iff.mpr ⟨1, 0, 1, rfl⟩
    · exact mem_four_triple_iff.mpr ⟨3, 0, 0, rfl⟩
    · exact mem_four_triple_iff.mpr ⟨0, 1, 1, rfl⟩
  intro h
  have h' := (numericalSemigroup_four_pseudoSymmetric_iff (by decide) (by decide)
    (not_mem_four (by decide)) hb hF hmax).mp h
  omega

-- The midpoint is a gap; the reflected condition would fail there without the exception.
example : (Even (6 : ℕ) ∧ ∀ x ≤ 6, x ≠ 6 / 2 →
    (x ∈ AddSubmonoid.closure ({4, 5, 7} : Set ℕ) ↔
      6 - x ∉ AddSubmonoid.closure ({4, 5, 7} : Set ℕ))) ∧
    6 / 2 ∉ AddSubmonoid.closure ({4, 5, 7} : Set ℕ) := by
  have hb : 7 ∉ AddSubmonoid.closure ({4, 5} : Set ℕ) := by
    rw [mem_four_pair_iff]
    rintro ⟨i, j, h⟩
    omega
  have hF : 6 ∉ AddSubmonoid.closure ({4, 5, 7} : Set ℕ) := by
    rw [mem_four_triple_iff]
    rintro ⟨i, j, k, h⟩
    have hk : k = 0 := by omega
    by_cases hj : j = 0 <;> omega
  have hmax : ∀ n, 6 < n → n ∈ AddSubmonoid.closure ({4, 5, 7} : Set ℕ) := by
    apply mem_above (AddSubmonoid.subset_closure (by simp))
    · exact mem_four_triple_iff.mpr ⟨0, 0, 1, rfl⟩
    · exact mem_four_triple_iff.mpr ⟨2, 0, 0, rfl⟩
    · exact mem_four_triple_iff.mpr ⟨1, 1, 0, rfl⟩
    · exact mem_four_triple_iff.mpr ⟨0, 2, 0, rfl⟩
  refine ⟨(numericalSemigroup_four_pseudoSymmetric_iff (by decide) (by decide)
    (not_mem_four (by decide)) hb hF hmax).mpr (by decide), ?_⟩
  rw [mem_four_triple_iff]
  rintro ⟨i, j, k, h⟩
  change 4 * i + (5 * j + 7 * k) = 3 at h
  have hi : i = 0 := by omega
  have hj : j = 0 := by omega
  omega

end MetaMathlibExt
