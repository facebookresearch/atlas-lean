/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.NeuralNetworks.GraphMessagePassingGIN

/-! # Checks for universal sum encodings of bounded multisets -/

set_option autoImplicit false

namespace CSLibExt.MachineLearning.NeuralNetworks.GraphMessagePassingGINTests

open CSLibExt.MachineLearning.NeuralNetworks.GraphMessagePassing

-- Countable colours at one refinement round over a two-point base.
example : Countable (WLColor (Fin 2) 1) := countable_wlColor 1

-- Countable range of the cardinality map on multisets below two.
example : Set.Countable
    ((fun M : Multiset (Fin 2) => M.card) ''
      {M : Multiset (Fin 2) | M.card < 2}) :=
  countable_range_of_bounded_multiset 2 _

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

-- GIN scalar updates separate swapped centre pairs below two.
example : ∃ f : Fin 2 → ℝ,
    (1 + √2) * f 0 + (({1} : Multiset (Fin 2)).map f).sum ≠
      (1 + √2) * f 1 + (({0} : Multiset (Fin 2)).map f).sum := by
  obtain ⟨f, hall⟩ :=
    exists_gin_sum_universal_bounded_multiset.{0, 0} (X := Fin 2) (N := 2)
  obtain ⟨hinj, _⟩ := hall (√2) irrational_sqrt_two
  refine ⟨f, fun heq => ?_⟩
  have h1 : ((0 : Fin 2), ({1} : Multiset (Fin 2))) ∈
      {p | p.2.card < 2} := by decide
  have h2 : ((1 : Fin 2), ({0} : Multiset (Fin 2))) ∈
      {p | p.2.card < 2} := by decide
  have heq2 : (fun p : Fin 2 × Multiset (Fin 2) =>
      (1 + √2) * f p.1 + ((p.2.map f).sum)) (0, {1}) =
      (fun p : Fin 2 × Multiset (Fin 2) =>
      (1 + √2) * f p.1 + ((p.2.map f).sum)) (1, {0}) := by
    simp only
    exact heq
  have hEq : ((0 : Fin 2), ({1} : Multiset (Fin 2))) =
      ((1 : Fin 2), ({0} : Multiset (Fin 2))) :=
    hinj h1 h2 heq2
  have hne : ((0 : Fin 2), ({1} : Multiset (Fin 2))) ≠
      ((1 : Fin 2), ({0} : Multiset (Fin 2))) := by decide
  exact hne hEq

-- GIN scalar universality recovers the centre below two.
example : ∃ f : Fin 2 → ℝ, ∃ φ : ℝ → Fin 2,
    ∀ c : Fin 2, ∀ M : Multiset (Fin 2), M.card < 2 →
      c = φ ((1 + √2) * f c + ((M.map f).sum)) := by
  obtain ⟨f, hall⟩ :=
    exists_gin_sum_universal_bounded_multiset.{0, 0} (X := Fin 2) (N := 2)
  obtain ⟨_, huniv⟩ := hall (√2) irrational_sqrt_two
  obtain ⟨φ, hφ⟩ :=
    huniv (fun (c : Fin 2) (_ : Multiset (Fin 2)) => c)
  exact ⟨f, φ, fun c M hm => hφ c M hm⟩

-- GIN vector updates separate swapped centre pairs below two.
example : ∃ f : Fin 2 → Fin 2 → ℝ,
    (1 + √2) • f 0 + (({1} : Multiset (Fin 2)).map f).sum ≠
      (1 + √2) • f 1 + (({0} : Multiset (Fin 2)).map f).sum := by
  obtain ⟨f, hall⟩ :=
    exists_gin_vec_sum_universal_bounded_multiset.{0, 0} (X := Fin 2)
      (N := 2) (n := 2)
  obtain ⟨hinj, _⟩ := hall (√2) irrational_sqrt_two
  refine ⟨f, fun heq => ?_⟩
  have h1 : ((0 : Fin 2), ({1} : Multiset (Fin 2))) ∈
      {p | p.2.card < 2} := by decide
  have h2 : ((1 : Fin 2), ({0} : Multiset (Fin 2))) ∈
      {p | p.2.card < 2} := by decide
  have heq2 : (fun p : Fin 2 × Multiset (Fin 2) =>
      (1 + √2) • f p.1 + ((p.2.map f).sum)) (0, {1}) =
      (fun p : Fin 2 × Multiset (Fin 2) =>
      (1 + √2) • f p.1 + ((p.2.map f).sum)) (1, {0}) := by
    simp only
    exact heq
  have hEq : ((0 : Fin 2), ({1} : Multiset (Fin 2))) =
      ((1 : Fin 2), ({0} : Multiset (Fin 2))) :=
    hinj h1 h2 heq2
  have hne : ((0 : Fin 2), ({1} : Multiset (Fin 2))) ≠
      ((1 : Fin 2), ({0} : Multiset (Fin 2))) := by decide
  exact hne hEq

-- GIN vector universality recovers the centre below two.
example : ∃ f : Fin 2 → Fin 2 → ℝ, ∃ φ : (Fin 2 → ℝ) → Fin 2,
    ∀ c : Fin 2, ∀ M : Multiset (Fin 2), M.card < 2 →
      c = φ ((1 + √2) • f c + ((M.map f).sum)) := by
  obtain ⟨f, hall⟩ :=
    exists_gin_vec_sum_universal_bounded_multiset.{0, 0} (X := Fin 2)
      (N := 2) (n := 2)
  obtain ⟨_, huniv⟩ := hall (√2) irrational_sqrt_two
  obtain ⟨φ, hφ⟩ :=
    huniv (fun (c : Fin 2) (_ : Multiset (Fin 2)) => c)
  exact ⟨f, φ, fun c M hm => hφ c M hm⟩

-- Base-three powers collide once three copies are allowed.
private def sharpEnc : ℕ → ℚ := fun k => ((3 ^ k : ℕ) : ℚ)

example : Multiset.replicate 3 (0 : ℕ) ≠ ({1} : Multiset ℕ) := by decide

example : ((Multiset.replicate 3 0).map sharpEnc).sum =
    (({1} : Multiset ℕ).map sharpEnc).sum := by
  simp [sharpEnc]
  norm_num

-- The identity encoding collides for epsilon zero on swapped pairs.
private def idEnc : ℕ → ℝ := fun k => (k : ℝ)

example : ¬ Irrational (0 : ℝ) := by
  intro h
  exact h.ne_zero rfl

example : (1 + (0 : ℝ)) * idEnc 0 + (({1} : Multiset ℕ).map idEnc).sum =
    (1 + (0 : ℝ)) * idEnc 1 + (({0} : Multiset ℕ).map idEnc).sum := by
  simp [idEnc]

-- The identity encoding collides for rational epsilon one.
example : ¬ Irrational (1 : ℝ) := by
  intro h
  exact h.ne_one rfl

example : (1 + (1 : ℝ)) * idEnc 0 +
      ((Multiset.replicate 2 1).map idEnc).sum =
    (1 + (1 : ℝ)) * idEnc 1 +
      ((Multiset.replicate 2 0).map idEnc).sum := by
  simp [idEnc]

-- Two nested GIN layers recover the centre's neighbour-occurrence count.
example : ∃ f₁ : Fin 2 → ℝ, ∃ f₂ : Fin 2 → ℝ, ∃ φ : ℝ → ℕ, ∃ χ : ℝ → ℝ,
    (∀ c : Fin 2, ∀ M : Multiset (Fin 2), M.card < 2 →
      M.count c = φ (χ ((1 + √2) * f₂ c + (M.map f₂).sum)) ∧
      (1 + √2) * f₁ c + (M.map f₁).sum =
        χ ((1 + √2) * f₂ c + (M.map f₂).sum)) ∧
    ¬ ∃ ψ : ℝ → ℕ, ∀ c : Fin 2, ∀ M : Multiset (Fin 2), M.card < 2 →
      M.count c = ψ ((M.map f₁).sum) := by
  obtain ⟨f₁, hall₁⟩ :=
    exists_gin_sum_universal_bounded_multiset.{0, 0} (X := Fin 2) (N := 2)
  obtain ⟨_, huniv₁⟩ := hall₁ (√2) irrational_sqrt_two
  obtain ⟨φ, hφ⟩ :=
    huniv₁ (fun (c : Fin 2) (M : Multiset (Fin 2)) => M.count c)
  obtain ⟨f₂, hall₂⟩ :=
    exists_gin_sum_universal_bounded_multiset.{0, 0} (X := Fin 2) (N := 2)
  obtain ⟨_, huniv₂⟩ := hall₂ (√2) irrational_sqrt_two
  obtain ⟨χ, hχ⟩ :=
    huniv₂ (fun (c : Fin 2) (M : Multiset (Fin 2)) =>
      (1 + √2) * f₁ c + (M.map f₁).sum)
  refine ⟨f₁, f₂, φ, χ, fun c M hm => ?_, ?_⟩
  · exact ⟨(hφ c M hm).trans (congrArg φ (hχ c M hm)), hχ c M hm⟩
  · rintro ⟨ψ, hψ⟩
    have h0 : (({0} : Multiset (Fin 2)).count (0 : Fin 2)) =
        ψ ((({0} : Multiset (Fin 2)).map f₁).sum) :=
      hψ 0 {0} (by decide)
    have h1 : (({0} : Multiset (Fin 2)).count (1 : Fin 2)) =
        ψ ((({0} : Multiset (Fin 2)).map f₁).sum) :=
      hψ 1 {0} (by decide)
    have c00 : (({0} : Multiset (Fin 2)).count (0 : Fin 2)) = 1 := by decide
    have c10 : (({0} : Multiset (Fin 2)).count (1 : Fin 2)) = 0 := by decide
    rw [c00] at h0
    rw [c10] at h1
    omega

#print axioms countable_wlColor
#print axioms countable_range_of_bounded_multiset
#print axioms exists_rat_sum_injOn_bounded_multiset
#print axioms exists_sum_universal_bounded_multiset
#print axioms exists_vec_sum_universal_bounded_multiset
#print axioms exists_gin_sum_universal_bounded_multiset
#print axioms exists_gin_vec_sum_universal_bounded_multiset

end CSLibExt.MachineLearning.NeuralNetworks.GraphMessagePassingGINTests
