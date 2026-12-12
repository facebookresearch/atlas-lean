/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Dynamics.OneStepControllability
import Mathlib.Data.Finset.Card
import Mathlib.Logic.Function.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity

/-!
# Tests for one-step controllability from a minimum dominating set

A two-node network with the single edge `0 → 1`, driven from the zero state to a
nonnegative target in one step: node `0` is overridden by its node control and node `1`
is steered through its edge control, while `{1}` is not a dominating set. A three-node
network with edges `0 → 1`, `0 → 2` and `1 → 2`, driven from a nonzero state to a
nonnegative target in one step: node `0` is overridden by its node control and node `2`
is steered through its edge control while reading the start state at its in-neighbour
`1` outside `{0}`, which pins down the edge control value.

Source: V. Ravindran, J. C. Nacher, T. Akutsu, M. Ishitsuka, A. Osadcenco,
V. Sunitha, G. Bagler, J.-M. Schwartz and D. L. Robertson, "Network controllability
analysis of intracellular signalling reveals viruses are actively controlling
molecular systems", Scientific Reports 9 (2019), 2066,
https://doi.org/10.1038/s41598-018-38224-9, PMCID: PMC6375943; J. C. Nacher and
T. Akutsu, "Dominating scale-free networks with variable scaling exponent:
heterogeneous networks are not difficult to control", New Journal of Physics 14
(2012), 073005.
-/

set_option linter.privateModule false

namespace DomainsTest.Biology.OneStepControllability

open WantedExt.Biology.OneStepControllabilityWanted

private def E : Fin 2 → Fin 2 → Prop := fun j i => j = 0 ∧ i = 1

private def f : (i : Fin 2) → (Fin 2 → ℝ) → ℝ := fun i x => if i = 1 then x 0 else 0

private def D : Set ℝ := {y | 0 ≤ y}

private def start : Fin 2 → ℝ := fun _ => 0

private def target : Fin 2 → ℝ := fun i => (i.val : ℝ) + 1

private theorem hdom : IsDominatingSet E {0} := by
  intro i
  fin_cases i
  · intro hi
    simp at hi
  · intro _
    refine ⟨0, Finset.mem_singleton_self 0, rfl, ?_⟩
    simp

private theorem hU : IsMinimumDominatingSet E {0} := by
  refine ⟨hdom, ?_⟩
  intro V hV
  rw [Finset.card_singleton]
  by_contra hlt
  have hcard : V.card = 0 := by omega
  have hV0 : V = ∅ := Finset.card_eq_zero.mp hcard
  obtain ⟨j, hj, _⟩ := hV 0 (by simp [hV0])
  simp [hV0] at hj

private theorem hlocal : ∀ (i : Fin 2) (x y : Fin 2 → ℝ),
    (∀ j : Fin 2, E j i → x j = y j) → f i x = f i y := by
  intro i x y h
  by_cases hi : i = 1
  · subst hi
    simp only [f]
    exact h 0 ⟨rfl, rfl⟩
  · simp only [f, ite_eq_right hi]

private theorem hsteer : ∀ (i j : Fin 2), E j i → ∀ (x : Fin 2 → ℝ) (b : ℝ),
    b ∈ D → ∃ a : ℝ, f i (Function.update x j a) = b := by
  intro i j hij x b _
  obtain ⟨rfl, rfl⟩ := hij
  exact ⟨b, by simp [f, Function.update_self]⟩

private theorem hb : ∀ i : Fin 2, target i ∈ D := by
  intro i
  simp only [target, D, Set.mem_ofPred_eq]
  positivity

example : ∃ u : Control 2, controlledStep E f {0} start u = target :=
  oneStepControllability_of_minimumDominatingSet E f D {0} hU hlocal hsteer start
    target hb

example : ∃ u_edge : Fin 2 → Fin 2 → ℝ,
    f 1 (fun j => if j ∈ ({0} : Finset (Fin 2)) then u_edge j 1 else start j) =
      target 1 := by
  obtain ⟨u, hu⟩ := oneStepControllability_of_minimumDominatingSet E f D {0} hU hlocal
    hsteer start target hb
  refine ⟨u.2, ?_⟩
  have h1 := congrFun hu 1
  have h10 : (1 : Fin 2) ∉ ({0} : Finset (Fin 2)) := by decide
  simp only [controlledStep, h10] at h1
  exact h1

example : ∃ u : Control 2, controlledStep E f {0} start u = target ∧
    u.1 0 = target 0 := by
  obtain ⟨u, hu⟩ := oneStepControllability_of_minimumDominatingSet E f D {0} hU hlocal
    hsteer start target hb
  refine ⟨u, hu, ?_⟩
  have h0 := congrFun hu 0
  simp only [controlledStep] at h0
  rw [ite_eq_left (Finset.mem_singleton_self 0)] at h0
  exact h0

example : ¬ IsDominatingSet E {1} := by
  intro h
  obtain ⟨j, hj, hE⟩ := h 0 (by decide : (0 : Fin 2) ∉ ({1} : Finset (Fin 2)))
  obtain ⟨rfl, _⟩ := hE
  exact (by decide : (0 : Fin 2) ∉ ({1} : Finset (Fin 2))) hj

private def E3 : Fin 3 → Fin 3 → Prop :=
  fun j i => (j = 0 ∧ i = 1) ∨ (j = 0 ∧ i = 2) ∨ (j = 1 ∧ i = 2)

private def f3 : (i : Fin 3) → (Fin 3 → ℝ) → ℝ :=
  fun i x => if i = 1 then x 0 else if i = 2 then x 0 + x 1 else 0

private def D3 : Set ℝ := {y | 0 ≤ y}

private def start3 : Fin 3 → ℝ := fun i => if i = 1 then 2 else 1

private def target3 : Fin 3 → ℝ := fun i => if i = 2 then 5 else 1

private theorem fin3_cases : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide

private theorem f3_zero (x : Fin 3 → ℝ) : f3 0 x = 0 := by
  simp only [f3]
  rw [ite_eq_right (show (0 : Fin 3) ≠ 1 by decide),
    ite_eq_right (show (0 : Fin 3) ≠ 2 by decide)]

private theorem f3_one (x : Fin 3 → ℝ) : f3 1 x = x 0 := by simp [f3]

private theorem f3_two (x : Fin 3 → ℝ) : f3 2 x = x 0 + x 1 := by
  simp only [f3, ite_eq_right (show (2 : Fin 3) ≠ 1 by decide), ite_true]

private theorem start3_one : start3 1 = 2 := by simp [start3]

private theorem target3_zero : target3 0 = 1 := by
  simp only [target3]
  rw [ite_eq_right (show (0 : Fin 3) ≠ 2 by decide)]

private theorem target3_two : target3 2 = 5 := by simp [target3]

private theorem hdom3 : IsDominatingSet E3 {0} := by
  intro i
  rcases fin3_cases i with rfl | rfl | rfl
  · intro hi
    simp at hi
  · intro _
    exact ⟨0, Finset.mem_singleton_self 0, Or.inl ⟨rfl, rfl⟩⟩
  · intro _
    exact ⟨0, Finset.mem_singleton_self 0, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩

private theorem hU3 : IsMinimumDominatingSet E3 {0} := by
  refine ⟨hdom3, ?_⟩
  intro V hV
  rw [Finset.card_singleton]
  by_contra hlt
  have hcard : V.card = 0 := by omega
  have hV0 : V = ∅ := Finset.card_eq_zero.mp hcard
  obtain ⟨j, hj, _⟩ := hV 0 (by simp [hV0])
  simp [hV0] at hj

private theorem hlocal3 : ∀ (i : Fin 3) (x y : Fin 3 → ℝ),
    (∀ j : Fin 3, E3 j i → x j = y j) → f3 i x = f3 i y := by
  intro i x y h
  rcases fin3_cases i with rfl | rfl | rfl
  · rw [f3_zero, f3_zero]
  · rw [f3_one, f3_one]
    exact h 0 (Or.inl ⟨rfl, rfl⟩)
  · rw [f3_two, f3_two]
    rw [h 0 (Or.inr (Or.inl ⟨rfl, rfl⟩)), h 1 (Or.inr (Or.inr ⟨rfl, rfl⟩))]

private theorem hsteer3 : ∀ (i j : Fin 3), E3 j i → ∀ (x : Fin 3 → ℝ) (b : ℝ),
    b ∈ D3 → ∃ a : ℝ, f3 i (Function.update x j a) = b := by
  intro i j hij x b _
  rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨b, by simp only [f3_one, Function.update_self]⟩
  · refine ⟨b - x 1, ?_⟩
    simp only [f3_two, Function.update_self,
      Function.update_of_ne (show (1 : Fin 3) ≠ 0 by decide), sub_add_cancel]
  · refine ⟨b - x 0, ?_⟩
    simp only [f3_two, Function.update_self,
      Function.update_of_ne (show (0 : Fin 3) ≠ 1 by decide), add_comm (x 0),
      sub_add_cancel]

private theorem hb3 : ∀ i : Fin 3, target3 i ∈ D3 := by
  intro i
  by_cases hi : i = 2
  · subst hi
    rw [target3_two]
    simp only [D3, Set.mem_ofPred_eq]
    positivity
  · have h1 : target3 i = 1 := by
      simp only [target3]
      rw [ite_eq_right hi]
    rw [h1]
    simp only [D3, Set.mem_ofPred_eq]
    positivity

example : ∃ u : Control 3, controlledStep E3 f3 {0} start3 u = target3 :=
  oneStepControllability_of_minimumDominatingSet E3 f3 D3 {0} hU3 hlocal3 hsteer3
    start3 target3 hb3

example : ∃ u : Control 3, controlledStep E3 f3 {0} start3 u = target3 ∧ u.1 0 = 1 ∧
    u.2 0 2 + 2 = 5 := by
  obtain ⟨u, hu⟩ := oneStepControllability_of_minimumDominatingSet E3 f3 D3 {0} hU3
    hlocal3 hsteer3 start3 target3 hb3
  refine ⟨u, hu, ?_, ?_⟩
  · have h0 := congrFun hu 0
    simp only [controlledStep] at h0
    rw [ite_eq_left (Finset.mem_singleton_self 0), target3_zero] at h0
    exact h0
  · have h2 := congrFun hu 2
    have h2mem : (2 : Fin 3) ∉ ({0} : Finset (Fin 3)) := by decide
    have h1mem : (1 : Fin 3) ∉ ({0} : Finset (Fin 3)) := by decide
    have h0mem : (0 : Fin 3) ∈ ({0} : Finset (Fin 3)) :=
      Finset.mem_singleton_self 0
    simp only [controlledStep] at h2
    rw [ite_eq_right h2mem] at h2
    simp only [f3_two] at h2
    rw [ite_eq_left h0mem, ite_eq_right h1mem, start3_one, target3_two] at h2
    exact h2

end DomainsTest.Biology.OneStepControllability
