/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Data.Multiset.SumEncoding
import Mathlib.Tactic.NormNum.Basic

/-! # Checks for universal sum encodings of bounded multisets -/

@[expose] public section

namespace MathlibExtTest.Data.Multiset.SumEncodingTests

open _root_.Multiset

-- Rational encoding separates two singletons and is injective.
example : ∃ f : Fin 2 → ℚ, Function.Injective f ∧
    (({0} : Multiset (Fin 2)).map f).sum ≠
      (({1} : Multiset (Fin 2)).map f).sum := by
  obtain ⟨f, hfinj, hinj⟩ :=
    exists_rat_sum_injOn_bounded_multiset (X := Fin 2) (N := 2)
  refine ⟨f, hfinj, fun heq => ?_⟩
  have h1 : ({0} : Multiset (Fin 2)) ∈ {M | M.card < 2} := by decide
  have h2 : ({1} : Multiset (Fin 2)) ∈ {M | M.card < 2} := by decide
  have heq2 : (fun M : Multiset (Fin 2) => (M.map f).sum) {0} =
      (fun M : Multiset (Fin 2) => (M.map f).sum) {1} := by
    simp only
    exact heq
  have hEq : ({0} : Multiset (Fin 2)) = ({1} : Multiset (Fin 2)) :=
    hinj h1 h2 heq2
  have hne : ({0} : Multiset (Fin 2)) ≠ ({1} : Multiset (Fin 2)) := by
    decide
  exact hne hEq

-- Scalar sums separate two two-element multisets below three.
example : ∃ f : Fin 3 → ℝ,
    (({0, 1} : Multiset (Fin 3)).map f).sum ≠
      (({0, 2} : Multiset (Fin 3)).map f).sum := by
  obtain ⟨f, hinj, _⟩ :=
    exists_sum_universal_bounded_multiset.{0, 0} (X := Fin 3) (N := 3)
  refine ⟨f, fun heq => ?_⟩
  have h1 : ({0, 1} : Multiset (Fin 3)) ∈ {M | M.card < 3} := by decide
  have h2 : ({0, 2} : Multiset (Fin 3)) ∈ {M | M.card < 3} := by decide
  have heq2 : (fun M : Multiset (Fin 3) => (M.map f).sum) {0, 1} =
      (fun M : Multiset (Fin 3) => (M.map f).sum) {0, 2} := by
    simp only
    exact heq
  have hEq : ({0, 1} : Multiset (Fin 3)) = ({0, 2} : Multiset (Fin 3)) :=
    hinj h1 h2 heq2
  have hne : ({0, 1} : Multiset (Fin 3)) ≠
      ({0, 2} : Multiset (Fin 3)) := by
    decide
  exact hne hEq

-- Scalar universality recovers the cardinality map below three.
example : ∃ f : Fin 3 → ℝ, ∃ φ : ℝ → ℕ,
    ∀ M : Multiset (Fin 3), M.card < 3 → M.card = φ (M.map f).sum := by
  obtain ⟨f, _, huniv⟩ :=
    exists_sum_universal_bounded_multiset.{0, 0} (X := Fin 3) (N := 3)
  obtain ⟨φ, hφ⟩ := huniv (fun M : Multiset (Fin 3) => M.card)
  exact ⟨f, φ, fun M hm => hφ M hm⟩

-- Vector sums separate two singletons below two.
example : ∃ f : Fin 2 → Fin 2 → ℝ,
    (({0} : Multiset (Fin 2)).map f).sum ≠
      (({1} : Multiset (Fin 2)).map f).sum := by
  obtain ⟨f, hinj, _⟩ :=
    exists_vec_sum_universal_bounded_multiset.{0, 0} (X := Fin 2)
      (N := 2) (n := 2)
  refine ⟨f, fun heq => ?_⟩
  have h1 : ({0} : Multiset (Fin 2)) ∈ {M | M.card < 2} := by decide
  have h2 : ({1} : Multiset (Fin 2)) ∈ {M | M.card < 2} := by decide
  have heq2 : (fun M : Multiset (Fin 2) => (M.map f).sum) {0} =
      (fun M : Multiset (Fin 2) => (M.map f).sum) {1} := by
    simp only
    exact heq
  have hEq : ({0} : Multiset (Fin 2)) = ({1} : Multiset (Fin 2)) :=
    hinj h1 h2 heq2
  have hne : ({0} : Multiset (Fin 2)) ≠ ({1} : Multiset (Fin 2)) := by
    decide
  exact hne hEq

-- Vector universality recovers the cardinality map below two.
example : ∃ f : Fin 2 → Fin 2 → ℝ, ∃ φ : (Fin 2 → ℝ) → ℕ,
    ∀ M : Multiset (Fin 2), M.card < 2 → M.card = φ (M.map f).sum := by
  obtain ⟨f, _, huniv⟩ :=
    exists_vec_sum_universal_bounded_multiset.{0, 0} (X := Fin 2)
      (N := 2) (n := 2)
  obtain ⟨φ, hφ⟩ := huniv (fun M : Multiset (Fin 2) => M.card)
  exact ⟨f, φ, fun M hm => hφ M hm⟩

-- Base-three powers collide once three copies are allowed.
private def sharpEnc : ℕ → ℚ := fun k => ((3 ^ k : ℕ) : ℚ)

example : Multiset.replicate 3 (0 : ℕ) ≠ ({1} : Multiset ℕ) := by decide

example : ((Multiset.replicate 3 0).map sharpEnc).sum =
    (({1} : Multiset ℕ).map sharpEnc).sum := by
  simp [sharpEnc]
  norm_num

#print axioms exists_rat_sum_injOn_bounded_multiset
#print axioms exists_sum_universal_bounded_multiset
#print axioms exists_vec_sum_universal_bounded_multiset

end MathlibExtTest.Data.Multiset.SumEncodingTests
