/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Logics.Probabilistic.PCTL

/-! Tests for PCTL: the threshold relations, the Boolean and path clauses, the bounded-until
degenerate case and its monotonicity, and the uniqueness of the path measure. -/

namespace CslibTest.Logics.Probabilistic.PCTL

open MeasureTheory
open scoped ENNReal
open Cslib.Probabilistic.PCTL
open Cslib.Probabilistic.MarkovDecisionProcessWanted

/-- The four threshold relations read as their comparisons. -/
theorem comparisons (q p : ℝ≥0∞) :
    (Comparison.le.holds q p ↔ q ≤ p) ∧ (Comparison.lt.holds q p ↔ q < p) ∧
      (Comparison.ge.holds q p ↔ p ≤ q) ∧ (Comparison.gt.holds q p ↔ p < q) :=
  ⟨Iff.rfl, Iff.rfl, Iff.rfl, Iff.rfl⟩

/-- A threshold is at most one. -/
theorem threshold_le_one (p : Threshold) : p.val ≤ 1 := p.property

variable {S A AP : Type*} [Fintype S] [Fintype A] {M : MDP S A AP}
variable (μ : ∀ s : S, Adversary M → Measure (InfinitePath M s)) (Adv : Set (Adversary M))

/-- Bounded until at bound zero is the right formula holding at the start. -/
theorem untilBounded_zero {s : S} (x : InfinitePath M s) (φ₁ φ₂ : StateFormula AP) :
    PathFormula.Sat M μ Adv x (.untilBounded φ₁ 0 φ₂) ↔
      StateFormula.Sat M μ Adv (x.states 0) φ₂ :=
  Sat_untilBounded_zero M μ Adv x φ₁ φ₂

/-- Bounded until is monotone in its bound. -/
theorem untilBounded_monotone {s : S} (x : InfinitePath M s) (φ₁ φ₂ : StateFormula AP)
    {k l : ℕ} (hkl : k ≤ l) (h : PathFormula.Sat M μ Adv x (.untilBounded φ₁ k φ₂)) :
    PathFormula.Sat M μ Adv x (.untilBounded φ₁ l φ₂) :=
  untilBounded_mono M μ Adv x φ₁ φ₂ hkl h

/-- The paths satisfying a path formula form a measurable set. -/
theorem measurable {s : S} (ψ : PathFormula AP) :
    MeasurableSet (satPaths M μ Adv (s := s) ψ) :=
  satPaths_measurable M μ Adv s ψ

/-- The zero-step cylinder is the whole path space. -/
theorem cylinder_root_univ (s : S) : cylinder (M := M) s (root M s) = Set.univ :=
  Cslib.Probabilistic.PCTL.cylinder_root s

/-- At most one measure is an adversary's path law from a given start. -/
theorem path_measure_unique (σ : Adversary M) (s : S)
    {ν ν' : Measure (InfinitePath M s)}
    (h : IsPathMeasure M σ s ν) (h' : IsPathMeasure M σ s ν') : ν = ν' :=
  isPathMeasure_unique M σ s h h'

end CslibTest.Logics.Probabilistic.PCTL
