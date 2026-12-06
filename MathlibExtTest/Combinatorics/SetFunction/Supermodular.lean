/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SetFunction.Supermodular
import Mathlib.Algebra.Order.Group.Indicator
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! Tests for supermodular set functions on the subsets of a set. Direct unfolding checks: the
value `1` at sets avoiding both elements of `Fin 2` is supermodular (adding `0` lowers it by `1`
at `∅` and by `0` at `{1}`), while its negative is not; the negative is supermodular on the
subsets of `{0}`, which exercises both the `P₂ ⊆ Q` and the `e ∈ Q` clauses; the increasing
modular function "contains `0`" is supermodular, which needs the clause `e ∉ P₂`. The closure
lemmas then rebuild the first example from indicators, and the series lemma gives twice it as
the sum of a geometric series of its multiples. -/

@[expose] public section

open MetaMathlibExt.SetFunction

namespace MathlibExtTest.Combinatorics.SetFunction.Supermodular

-- The function `P ↦ [0 ∉ P] * [1 ∉ P]` on subsets of `Fin 2`, written with indicators.
example : IsSupermodularOn (fun P : Set (Fin 2) =>
    (Pᶜ).indicator (fun _ => (1 : ℝ)) 0 * (Pᶜ).indicator (fun _ => (1 : ℝ)) 1) Set.univ := by
  intro P₁ P₂ e h₁ _ _ he₂
  have h0 : (0 : Fin 2) ∈ P₁ → (0 : Fin 2) ∈ P₂ := fun h => h₁ h
  have h1 : (1 : Fin 2) ∈ P₁ → (1 : Fin 2) ∈ P₂ := fun h => h₁ h
  fin_cases e
  · have hn : (0 : Fin 2) ∉ P₂ := he₂
    have hn₁ : (0 : Fin 2) ∉ P₁ := fun h => hn (h0 h)
    by_cases a : (1 : Fin 2) ∈ P₂ <;> by_cases b : (1 : Fin 2) ∈ P₁ <;>
      simp_all
  · have hn : (1 : Fin 2) ∉ P₂ := he₂
    have hn₁ : (1 : Fin 2) ∉ P₁ := fun h => hn (h1 h)
    by_cases a : (0 : Fin 2) ∈ P₂ <;> by_cases b : (0 : Fin 2) ∈ P₁ <;>
      simp_all

-- Its negative is not supermodular: at `P₁ = ∅`, `P₂ = {1}`, `e = 0` the drops are `0` and `-1`.
example : ¬ IsSupermodularOn (fun P : Set (Fin 2) =>
    -((Pᶜ).indicator (fun _ => (1 : ℝ)) 0 * (Pᶜ).indicator (fun _ => (1 : ℝ)) 1)) Set.univ := by
  intro h
  have := h (P₁ := ∅) (P₂ := {1}) (e := 0) (Set.empty_subset _) (Set.subset_univ _)
    (Set.mem_univ _) (by simp)
  norm_num [Set.indicator_apply] at this

-- On the subsets of `{0}` the negative is supermodular: only `P₁ = P₂ = ∅` and `e = 0` occur.
example : IsSupermodularOn (fun P : Set (Fin 2) =>
    -((Pᶜ).indicator (fun _ => (1 : ℝ)) 0 * (Pᶜ).indicator (fun _ => (1 : ℝ)) 1)) {0} := by
  intro P₁ P₂ e h₁ h₂ he he₂
  have he0 : e = 0 := he
  subst he0
  have hP₂ : P₂ = ∅ := Set.eq_empty_of_forall_notMem fun x hx => by
    have : x = 0 := h₂ hx
    exact he₂ (this ▸ hx)
  have hP₁ : P₁ = ∅ := Set.subset_empty_iff.1 (hP₂ ▸ h₁)
  subst hP₂ hP₁
  exact le_rfl

-- The increasing modular function `P ↦ [0 ∈ P]` is supermodular; without the clause `e ∉ P₂`
-- the choice `P₁ = ∅`, `P₂ = {0}`, `e = 0` would require `0 ≤ -1`.
example : IsSupermodularOn (fun P : Set (Fin 2) => P.indicator (fun _ => (1 : ℝ)) 0)
    Set.univ := by
  intro P₁ P₂ e h₁ _ _ he₂
  by_cases hae : e = 0
  · subst hae
    have hn₁ : (0 : Fin 2) ∉ P₁ := fun h => he₂ (h₁ h)
    simp [he₂, hn₁]
  · have key : ∀ P : Set (Fin 2),
        (insert e P).indicator (fun _ => (1 : ℝ)) 0 = P.indicator (fun _ => (1 : ℝ)) 0 :=
      fun P => by
        by_cases h0 : (0 : Fin 2) ∈ P
        · rw [Set.indicator_of_mem (Set.mem_insert_of_mem e h0), Set.indicator_of_mem h0]
        · have h0' : (0 : Fin 2) ∉ insert e P := by simp [h0, Ne.symm hae]
          rw [Set.indicator_of_notMem h0', Set.indicator_of_notMem h0]
    simp only [key, sub_self, le_refl]

-- The same first example, assembled from the closure lemmas.
example : IsSupermodularOn (fun P : Set (Fin 2) =>
    (Pᶜ).indicator (fun _ => (1 : ℝ)) 0 * (Pᶜ).indicator (fun _ => (1 : ℝ)) 1) Set.univ :=
  (isSupermodularOn_indicator_compl 0 1).mul (isSupermodularOn_indicator_compl 1 1)
    (fun _ _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _)
    (fun _ _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _)
    ((antitone_indicator_compl 0 zero_le_one).antitoneOn _)
    ((antitone_indicator_compl 1 zero_le_one).antitoneOn _)

-- A geometric series of the supermodular functions `2⁻ᵏ` times the first example.
example : IsSupermodularOn (fun P : Set (Fin 2) =>
    2 * ((Pᶜ).indicator (fun _ => (1 : ℝ)) 0 * (Pᶜ).indicator (fun _ => (1 : ℝ)) 1)) Set.univ := by
  refine IsSupermodularOn.of_hasSum (F := fun k (P : Set (Fin 2)) =>
    (1 / 2 : ℝ) ^ k * ((Pᶜ).indicator (fun _ => (1 : ℝ)) 0 * (Pᶜ).indicator (fun _ => (1 : ℝ)) 1))
    (fun k => ?_) (fun P _ => ?_)
  · exact ((isSupermodularOn_indicator_compl 0 1).mul (isSupermodularOn_indicator_compl 1 1)
      (fun _ _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _)
      (fun _ _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _)
      ((antitone_indicator_compl 0 zero_le_one).antitoneOn _)
      ((antitone_indicator_compl 1 zero_le_one).antitoneOn _)).const_mul (by positivity)
  · have := (hasSum_geometric_two).mul_right
      ((Pᶜ).indicator (fun _ => (1 : ℝ)) 0 * (Pᶜ).indicator (fun _ => (1 : ℝ)) 1)
    simpa [one_div] using this

end MathlibExtTest.Combinatorics.SetFunction.Supermodular
