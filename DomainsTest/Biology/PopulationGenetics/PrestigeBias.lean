/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.PrestigeBias
import Mathlib.Tactic

/-!
# Tests for prestige-biased role-model choice

The first copier chooses each role-model with probability proportional to its success. When all
role-models are equally successful (`β = 1`), the number of copiers of a role-model has variance
`(N - 1) / (α N + (1 - α))`, and as `α → 0⁺` all copiers choose a given role-model with probability
tending to `1 / N`. With two role-models, two copiers, equal success and `α = 1 / 2`, each
role-model is chosen once with probability `1 / 3`.
-/

@[expose] public section

set_option autoImplicit false

open Finset MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

namespace DomainsTest.Biology.PopulationGenetics.PrestigeBias

open Domains.Biology.PopulationGenetics.PrestigeBias

/-- The first copier chooses role-model `j` with probability `β(Aⱼ + e) / ∑ₖ β(Aₖ + e)`. -/
example {m : ℕ} {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) {β : ℝ → ℝ} (hβ : ∀ x, 0 < β x)
    (A : Fin (m + 1) → ℝ) (e : ℝ) (j : Fin (m + 1)) :
    choiceProb α β A e (fun i : Fin 0 ↦ i.elim0) j = β (A j + e) / ∑ k, β (A k + e) :=
  ((choiceLaw_counts_dirichletMultinomial hβ A e).1 α hα j).2.1

/-- Equally successful role-models: the number of copiers of a role-model has variance
`(N - 1) / (α N + (1 - α))` with `N = m + 1`. -/
example {m : ℕ} {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (A : Fin (m + 1) → ℝ) (e : ℝ)
    (j : Fin (m + 1)) :
    variance (fun s ↦ (#{i | s i = j} : ℝ)) (choiceLaw α (fun _ ↦ 1) A e (m + 1)) =
      m / (α * (m + 1) + (1 - α)) := by
  rw [((choiceLaw_counts_dirichletMultinomial (fun _ ↦ one_pos) A e).2.2.1 α hα j).2]
  have h1 : 0 < 1 - α := by linarith [hα.2]
  have hα0 := hα.1
  simp only [urnWeight, mul_one, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  field_simp
  ring

/-- Equally successful role-models: as `α → 0⁺`, all copiers choose role-model `j` with
probability tending to `1 / N`. -/
example {m : ℕ} (A : Fin (m + 1) → ℝ) (e : ℝ) (j : Fin (m + 1)) :
    Tendsto (fun α ↦ (choiceLaw α (fun _ ↦ 1) A e (m + 1) {s | ∀ i, s i = j}).toReal)
      (𝓝[>] 0) (𝓝 (1 / (m + 1))) := by
  have h := (choiceLaw_counts_dirichletMultinomial (fun _ ↦ one_pos) A e).2.2.2.2.2.2.1 j
  simpa using h

/-- Two role-models, two copiers and `α = 1 / 2` with equal success: each role-model is chosen
once with probability `1 / 3`. -/
example (A : Fin 2 → ℝ) (e : ℝ) :
    (choiceLaw (1 / 2) (fun _ ↦ 1) A e 2).map (fun s j ↦ #{i | s i = j}) {![1, 1]} =
      ENNReal.ofReal (1 / 3) := by
  rw [((choiceLaw_counts_dirichletMultinomial (fun _ ↦ one_pos) A e).2.1 (1 / 2)
    ⟨by norm_num, by norm_num⟩ ![1, 1]).1]
  have hw : urnWeight (1 / 2) (fun _ ↦ 1) A e = ![(1 : ℝ), 1] := by
    funext j
    fin_cases j <;> norm_num [urnWeight]
  have hpos : ∀ i, 0 < ![(1 : ℝ), 1] i := by
    intro i
    fin_cases i <;> simp
  rw [hw, dirichletMultinomialReal, ite_eq_left (by decide),
    dirichletMarginal_eq_prod_ascPochhammer hpos]
  have hm : Nat.multinomial univ ![1, 1] = 2 := by decide
  simp only [Fin.sum_univ_two, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, hm]
  norm_num [ascPochhammer_succ_eval]

end DomainsTest.Biology.PopulationGenetics.PrestigeBias
