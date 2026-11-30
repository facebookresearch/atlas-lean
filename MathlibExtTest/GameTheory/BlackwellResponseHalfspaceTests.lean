/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.BlackwellResponseHalfspace

/-!
# Tests for Blackwell's one-shot response and halfspace conditions

The finite vector-payoff games below verify the conditions independently of repeated play,
including a game where the exact response cannot be chosen independently of the column mixture.
-/

namespace MathlibExt.GameTheory.BlackwellApproachability

open Convexity
open scoped InnerProductSpace

private noncomputable def uniformTwo : StdSimplex ℝ (Fin 2) :=
  .duple 0 1 (s := 1 / 2) (t := 1 / 2) (by norm_num) (by norm_num) (by norm_num)

private def matchingPayoff (i j : Fin 2) : ℝ := if i = j then 1 else -1

-- The uniform row mixture gives exactly zero against either column.
private theorem matching_column (j : Fin 2) :
    (∑ i, uniformTwo.weights i • matchingPayoff i j) = 0 := by
  fin_cases j <;>
    norm_num [Fin.sum_univ_two, uniformTwo, matchingPayoff, Finsupp.single_apply, smul_eq_mul]

private theorem matching_response (q : StdSimplex ℝ (Fin 2)) :
    ∃ p : StdSimplex ℝ (Fin 2),
      (∑ j, q.weights j • ∑ i, p.weights i • matchingPayoff i j) ∈ ({0} : Set ℝ) :=
  ⟨uniformTwo, by simp only [matching_column, smul_zero, Finset.sum_const_zero,
    Set.mem_singleton_iff]⟩

private theorem matching_halfspace (w c : ℝ) (hc : ∀ x ∈ ({0} : Set ℝ), ⟪w, x⟫_ℝ ≤ c) :
    ∃ p : StdSimplex ℝ (Fin 2), ∀ j, ⟪w, ∑ i, p.weights i • matchingPayoff i j⟫_ℝ ≤ c :=
  ⟨uniformTwo, fun j => by simpa only [matching_column] using hc 0 (by simp)⟩

-- Payoff rows `(0, 1)` and `(-1, 0)`.
private def dependentPayoff (i j : Fin 2) : ℝ := if i = j then 0 else if i = 0 then 1 else -1

private theorem dependent_payoff_eq (p q : StdSimplex ℝ (Fin 2)) :
    (∑ j, q.weights j • ∑ i, p.weights i • dependentPayoff i j) =
      p.weights 0 + q.weights 1 - 1 := by
  norm_num [Fin.sum_univ_two, dependentPayoff, smul_eq_mul]
  rw [show p.weights 1 = 1 - p.weights 0 by linarith [p.total_fin_two],
    show q.weights 0 = 1 - q.weights 1 by linarith [q.total_fin_two]]
  ring

-- Use the same weights for the row response: its first weight is `1 - q.weights 1`.
private theorem dependent_response (q : StdSimplex ℝ (Fin 2)) :
    ∃ p : StdSimplex ℝ (Fin 2),
      (∑ j, q.weights j • ∑ i, p.weights i • dependentPayoff i j) ∈ ({0} : Set ℝ) := by
  refine ⟨q, ?_⟩
  rw [dependent_payoff_eq, Set.mem_singleton_iff]
  linarith [q.total_fin_two]

-- Against the two pure columns the first row weight would have to be one and zero.
example : ¬ (∃ p : StdSimplex ℝ (Fin 2), ∀ q : StdSimplex ℝ (Fin 2),
    (∑ j, q.weights j • ∑ i, p.weights i • dependentPayoff i j) ∈ ({0} : Set ℝ)) := by
  rintro ⟨p, hp⟩
  have h₀ := hp (.single 0)
  have h₁ := hp (.single 1)
  rw [dependent_payoff_eq, Set.mem_singleton_iff] at h₀ h₁
  norm_num [Finsupp.single_apply] at h₀ h₁
  linarith

example (w c : ℝ) (hc : ∀ x ∈ ({0} : Set ℝ), ⟪w, x⟫_ℝ ≤ c) :
    ∃ p : StdSimplex ℝ (Fin 2), ∀ j, ⟪w, ∑ i, p.weights i • dependentPayoff i j⟫_ℝ ≤ c :=
  (blackwell_response_iff_halfspace dependentPayoff (Set.singleton_nonempty 0)
    isCompact_singleton.isComplete (convex_singleton 0)).mp dependent_response w c hc

private def positiveColumnPayoff (_i : Fin 2) (j : Fin 2) : ℝ := if j = 0 then 1 else -1

private theorem positive_column (p : StdSimplex ℝ (Fin 2)) :
    (∑ i, p.weights i • positiveColumnPayoff i 0) = 1 := by
  simp [positiveColumnPayoff, smul_eq_mul]

-- The opponent can play column zero purely, and no mixed row hits the target.
example : ¬ (∀ q : StdSimplex ℝ (Fin 2), ∃ p : StdSimplex ℝ (Fin 2),
    (∑ j, q.weights j • ∑ i, p.weights i • positiveColumnPayoff i j) ∈ ({0} : Set ℝ)) := by
  intro hresponse
  obtain ⟨p, hp⟩ := hresponse (.single 0)
  rw [Fin.sum_univ_two, positive_column] at hp
  norm_num [Finsupp.single_apply] at hp

-- The containing halfspace x ≤ 0 is not forceable, since column zero always pays one.
example : ¬ (∀ (w c : ℝ), (∀ x ∈ ({0} : Set ℝ), ⟪w, x⟫_ℝ ≤ c) →
    ∃ p : StdSimplex ℝ (Fin 2), ∀ j,
      ⟪w, ∑ i, p.weights i • positiveColumnPayoff i j⟫_ℝ ≤ c) := by
  intro hforce
  obtain ⟨p, hp⟩ := hforce 1 0 (by simp)
  have h := hp 0
  rw [positive_column] at h
  norm_num at h

example (w c : ℝ) (hc : ∀ x ∈ ({0} : Set ℝ), ⟪w, x⟫_ℝ ≤ c) :
    ∃ p : StdSimplex ℝ (Fin 2), ∀ j, ⟪w, ∑ i, p.weights i • matchingPayoff i j⟫_ℝ ≤ c :=
  (blackwell_response_iff_halfspace matchingPayoff (Set.singleton_nonempty 0)
    isCompact_singleton.isComplete (convex_singleton 0)).mp matching_response w c hc

example (q : StdSimplex ℝ (Fin 2)) :
    ∃ p : StdSimplex ℝ (Fin 2),
      (∑ j, q.weights j • ∑ i, p.weights i • matchingPayoff i j) ∈ ({0} : Set ℝ) :=
  (blackwell_response_iff_halfspace matchingPayoff (Set.singleton_nonempty 0)
    isCompact_singleton.isComplete (convex_singleton 0)).mpr matching_halfspace q

#print axioms blackwell_response_iff_halfspace

end MathlibExt.GameTheory.BlackwellApproachability
