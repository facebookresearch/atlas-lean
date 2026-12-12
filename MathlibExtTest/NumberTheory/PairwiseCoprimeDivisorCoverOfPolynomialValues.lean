/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PairwiseCoprimeDivisorCoverOfPolynomialValues

open MetaMathlibExt

example (f : Polynomial ℤ) (h : ∀ n : ℤ, 6 ∣ f.eval n ∨ 35 ∣ f.eval n) :
    (∀ n : ℤ, 6 ∣ f.eval n) ∨ (∀ n : ℤ, 35 ∣ f.eval n) := by
  have hn : ∀ m ∈ ({6,35} : Finset ℤ), m ≠ 0 := by simp
  have co : (({6,35} : Finset ℤ) : Set ℤ).Pairwise (fun a b ↦ a.natAbs.Coprime b.natAbs) := by
    intro a A b B ne; simp only [Finset.mem_coe,Finset.mem_insert,Finset.mem_singleton] at A B
    rcases A with rfl|rfl <;> rcases B with rfl|rfl <;> first | contradiction | decide
  obtain ⟨m,M,H⟩ := pairwise_coprime_divisor_cover_of_polynomial_values f {6,35} hn co (by
    intro n; rcases h n with H|H
    · exact ⟨6,by simp,H⟩
    · exact ⟨35,by simp,H⟩)
  simp only [Finset.mem_insert,Finset.mem_singleton] at M; rcases M with rfl|rfl
  · exact Or.inl H
  · exact Or.inr H
