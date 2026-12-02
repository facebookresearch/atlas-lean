/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationGenetics.LinkageDiseqSqEstimator
import Mathlib.Tactic.NormNum

/-!
# Tests for the haplotype-count estimator of the squared linkage disequilibrium

Haplotypes are `AB = (true, true)`, `Ab = (true, false)`, `aB = (false, true)` and
`ab = (false, false)`.
-/

open Finset MeasureTheory MathlibExt.Biology.PopulationGenetics.Linkage
  Domains.Biology.PopulationGenetics.LinkageDiseqSqEstimator

/-- Haplotype counts `(n_AB, n_Ab, n_aB, n_ab) = (a, b, c, d)`. -/
private def counts (a b c d : ℕ) : Bool × Bool → ℕ
  | (true, true) => a
  | (true, false) => b
  | (false, true) => c
  | (false, false) => d

private theorem sum_counts (a b c d : ℕ) : ∑ g, counts a b c d g = a + b + c + d := by
  simp [Fintype.sum_prod_type, counts]
  ring

/-- One haplotype of each type, `n = 4`: the estimator is
`(0 + 0 - 2) / (4 · 3 · 2 · 1) = -1 / 12 < 0`. -/
example : linkageDiseqSqEstimator (counts 1 1 1 1) = -1 / 12 := by
  rw [linkageDiseqSqEstimator, sum_counts]
  norm_num [counts]

/-- Two `AB` and two `ab`, `n = 4`: the estimator is `(2 · 1 · 2 · 1) / 24 = 1 / 6`. -/
example : linkageDiseqSqEstimator (counts 2 0 0 2) = 1 / 6 := by
  rw [linkageDiseqSqEstimator, sum_counts]
  norm_num [counts]

/-- The counts `(3, 1, 2, 4)`, `n = 10`: the estimator is `(72 + 0 - 48) / 5040 = 1 / 210`, and
the multinomial form of `linkageDiseqSqEstimator_spec`, item 1, with the coefficients `6`, `6` and
`24` of item 2, evaluates to the same value,
`C(3, 2) C(4, 2) / (6 C(10, 4)) + C(1, 2) C(2, 2) / (6 C(10, 4)) - 2 · 24 / (24 C(10, 4))
= 1 / 70 + 0 - 1 / 105`. -/
example : linkageDiseqSqEstimator (counts 3 1 2 4) = 1 / 210 ∧
    ((3 : ℕ).choose 2 * (4 : ℕ).choose 2 : ℝ) / (6 * (10 : ℕ).choose 4) +
        ((1 : ℕ).choose 2 * (2 : ℕ).choose 2 : ℝ) / (6 * (10 : ℕ).choose 4) -
        2 * 3 * 1 * 2 * 4 / (24 * (10 : ℕ).choose 4 : ℝ) = 1 / 210 := by
  constructor
  · rw [linkageDiseqSqEstimator, sum_counts]
    norm_num [counts]
  · norm_num [Nat.choose]

/-- Below four haplotypes the numerator vanishes as well as the denominator: at the counts
`(2, 0, 0, 1)`, `n = 3`, the estimator is `0`. -/
example : linkageDiseqSqEstimator (counts 2 0 0 1) = 0 := by
  rw [linkageDiseqSqEstimator, sum_counts]
  norm_num [counts]

/-- The source's estimate of `D`, `D̂ = (n_AB n_ab - n_Ab n_aB) / (n (n - 1))`, is `0` at the
counts `(1, 1, 1, 1)`, where the estimator of `D²` is `-1 / 12`: it is not `D̂²`. -/
example :
    let Dhat : (Bool × Bool → ℕ) → ℝ := fun c ↦
      ((c (true, true) : ℝ) * c (false, false) - c (true, false) * c (false, true)) /
        ((∑ g, c g : ℕ) * ((∑ g, c g : ℕ) - 1 : ℝ))
    linkageDiseqSqEstimator (counts 1 1 1 1) ≠ Dhat (counts 1 1 1 1) ^ 2 := by
  intro Dhat
  simp only [Dhat, linkageDiseqSqEstimator, sum_counts]
  norm_num [counts]

/-- The multinomial coefficients of the three compositions are `6`, `6` and `24`
(`linkageDiseqSqEstimator_spec`, item 2), and so are the numbers of orderings of the
compositions, counted directly (item 4). -/
example :
    Nat.multinomial univ (Pi.single (true, true) 2 + Pi.single (false, false) 2 :
        Bool × Bool → ℕ) = 6 ∧
      #{w : Fin 4 → Bool × Bool | ∀ g, #{i | w i = g} =
        (Pi.single (true, true) 2 + Pi.single (false, false) 2 : Bool × Bool → ℕ) g} = 6 ∧
      #{w : Fin 4 → Bool × Bool | ∀ g, #{i | w i = g} = (1 : Bool × Bool → ℕ) g} = 24 := by
  have h := linkageDiseqSqEstimator_spec
  dsimp only at h
  obtain ⟨-, ⟨h₁, -, h₃⟩, -, h₄, -, -⟩ := h
  refine ⟨h₁, ?_, ?_⟩
  · rw [h₄ _ (by simp), h₁]
  · rw [h₄ _ (by simp), h₃]

/-- Item 3 on the sample `(AB, AB, ab, ab, Ab)` of five haplotypes, checked by direct counts: one
four-element subset has two `AB` and two `ab`, and `C(n_AB, 2) C(n_ab, 2) = C(2, 2) C(2, 2) = 1`;
no four-element subset has one haplotype of each type, and `n_aB = 0`, so that
`n_AB n_Ab n_aB n_ab = 0`. -/
example :
    let s : Fin 5 → Bool × Bool :=
      ![(true, true), (true, true), (false, false), (false, false), (true, false)]
    #{T ∈ (univ : Finset (Fin 5)).powersetCard 4 | ∀ g, #{i ∈ T | s i = g} =
        (Pi.single (true, true) 2 + Pi.single (false, false) 2 : Bool × Bool → ℕ) g} = 1 ∧
      (#{i | s i = (true, true)}).choose 2 * (#{i | s i = (false, false)}).choose 2 = 1 ∧
      #{T ∈ (univ : Finset (Fin 5)).powersetCard 4 | ∀ g, #{i ∈ T | s i = g} =
        (1 : Bool × Bool → ℕ) g} = 0 ∧
      #{i | s i = (false, true)} = 0 := by
  decide

/-- The haplotype law with masses `1 / 2` at `AB` and `ab`. -/
private noncomputable def μAB : Measure (Bool × Bool) :=
  (2⁻¹ : ENNReal) • Measure.dirac (true, true) + (2⁻¹ : ENNReal) • Measure.dirac (false, false)

private instance : IsProbabilityMeasure μAB :=
  ⟨by simp [μAB, ENNReal.inv_two_add_inv_two]⟩

private theorem measureReal_μAB (g : Bool × Bool) :
    μAB.real {g} = if g.1 = g.2 then 1 / 2 else 0 := by
  obtain ⟨_ | _, _ | _⟩ := g <;> simp [μAB, measureReal_def]

/-- Item 5 is not vacuous: the probability measure with masses `1 / 2` at `AB` and `ab` meets its
hypotheses, and there `P(AB, AB, ab, ab) = 1 / 16 = D²`. -/
example :
    (Measure.pi fun _ : Fin 4 ↦ μAB).real
        {![(true, true), (true, true), (false, false), (false, false)]} = 1 / 16 ∧
      linkageDiseq (fun g ↦ μAB.real {g}) ^ 2 = 1 / 16 := by
  have h := linkageDiseqSqEstimator_spec
  dsimp only at h
  obtain ⟨-, -, -, -, h₅, -⟩ := h
  obtain ⟨hP₁, -, -, -⟩ := h₅ _ μAB measureReal_μAB
  refine ⟨?_, ?_⟩
  · rw [hP₁]
    norm_num
  · simp only [linkageDiseq, measureReal_μAB]
    norm_num

/-- Item 6 at `n = 4`: some counts with total `4` give a negative estimate. -/
example : ∃ c : Bool × Bool → ℕ, ∑ g, c g = 4 ∧ linkageDiseqSqEstimator c < 0 := by
  have h := linkageDiseqSqEstimator_spec
  dsimp only at h
  exact (h.2.2.2.2.2 4 le_rfl).1
