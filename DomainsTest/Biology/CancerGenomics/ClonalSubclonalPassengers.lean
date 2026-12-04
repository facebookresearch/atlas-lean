/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.ClonalSubclonalPassengers

/-! Tests for the expected numbers of clonal and subclonal passenger mutations.

* The eventual-fraction law of two other cells with `δ = 1/2` gives the interval `(1/4, 1/2)`
  the mass `(7/8)^2 - (3/4)^2 = 13/64`, and `(1/2, 1)` the mass `(3/4)^2 - (1/2)^2 = 5/16`.
* Non-vacuity of `IsFirstStepSolution`: with no deaths (`δ = 0`) and `0 < α < 1`,
  `m k = u (1 - α)^k / α` solves the first-step equations for the subclonal passengers above `α`,
  and the main theorem, with `b = 1` and `d = 0`, gives every solution `m 1 = u (1 - α) / α`;
  with deaths, `0 ≤ δ < 1`, `m k = u (k δ^k + δ^(k+1) / (1 - δ))` solves the equations for the
  clonal passengers, and the main theorem, with `b = 1` and `d = δ`, gives its value
  `δ u / (1 - δ)` at one cell.
* The main theorem with `b = 2`, `d = 1` (`δ = 1/2`), `u = 3/200` and `α = 1/2`: some solution of
  the equations for the subclonal passengers above one half has the value `3/100`, and some solution
  of those for the clonal passengers has the value `3/200`.
* The closed forms reproduce the source's Table 1 at `δ = 0.99` and `u = 0.015`: `148.5` subclonal
  passengers above `1%` and `1.485` clonal passengers.
* The allele-frequency form at `f = 1/8` is `2 u / (1 - δ)`, and `(u, δ) = (1/100, 1/2)` and
  `(1/50, 0)`, with the same `u / (1 - δ)`, give the same law, while `(1/100, 0)` gives another.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology
open Domains.Biology.CancerGenomics.PassengerMutationFraction
open Domains.Biology.CancerGenomics.ClonalSubclonalPassengers

-- Interval masses of the eventual-fraction law beside two other cells, `δ = 1/2`.
example : (fractionLaw 2 (1 / 2)).real (Ioo (1 / 4) (1 / 2)) = 13 / 64 := by
  rw [fractionLaw_real_Ioo 2 (by constructor <;> norm_num) (by norm_num) (by norm_num)
    (by norm_num)]
  norm_num

example : (fractionLaw 2 (1 / 2)).real (Ioo (1 / 2) 1) = 5 / 16 := by
  rw [fractionLaw_real_Ioo_one 2 (by constructor <;> norm_num) (by constructor <;> norm_num)]
  norm_num

-- With no deaths, `m k = u (1 - α)^k / α` solves the first-step equations for `S = (α, 1)`.
private lemma isFirstStepSolution_pureBirth (u : ℝ) {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) :
    IsFirstStepSolution u 0 (Ioo α 1) (fun k ↦ u * (1 - α) ^ k / α) := by
  have hα0 : α ≠ 0 := hα.1.ne'
  have hS (k : ℕ) (hk : 1 ≤ k) : (fractionLaw k 0).real (Ioo α 1) = (1 - α) ^ k := by
    rw [fractionLaw_real_Ioo_one k ⟨le_rfl, zero_le_one⟩ ⟨hα.1.le, hα.2⟩]
    simp [zero_pow (by omega : k ≠ 0)]
  refine ⟨?_, fun k hk ↦ ?_, ?_⟩
  · rw [hS 1 le_rfl]
    field_simp
    ring
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
    rw [hS (j + 2) (by omega), show j + 2 - 1 = j + 1 by omega]
    field_simp
    ring
  · have h := ((tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith [hα.2] : (0 : ℝ) ≤ 1 - α)
      (by linarith [hα.1])).const_mul u).div_const α
    simpa using h

-- With no deaths, the main theorem (`b = 1`, `d = 0`) gives every solution the value
-- `u (1 - α) / α` at one cell.
example (u : ℝ) {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) :
    ∀ m, IsFirstStepSolution u 0 (Ioo α 1) m → m 1 = u * (1 - α) / α := by
  have h := (expected_clonal_subclonal_passengers (b := 1) (d := 0) le_rfl one_pos u).2.1 α hα
  simp only [zero_div, sub_zero, one_mul] at h
  exact fun m hm ↦ (h.2.2 m hm).2

-- With deaths, `0 ≤ δ < 1`, `m k = u (k δ^k + δ^(k+1) / (1 - δ))` solves the first-step equations
-- for the clonal passengers, `S = {1}`, which use both `p` and `1 - p`.
private lemma isFirstStepSolution_clonal (u : ℝ) {δ : ℝ} (hδ : δ ∈ Ico (0 : ℝ) 1) :
    IsFirstStepSolution u δ {1} (fun k ↦ u * (k * δ ^ k + δ ^ (k + 1) / (1 - δ))) := by
  have h1 : 1 - δ ≠ 0 := (sub_pos.mpr hδ.2).ne'
  have h2 : 1 + δ ≠ 0 := by linarith [hδ.1]
  have hS (k : ℕ) : (fractionLaw k δ).real {1} = δ ^ k := fractionLaw_atom k hδ.1
  refine ⟨?_, fun k hk ↦ ?_, ?_⟩
  · rw [hS]
    push_cast
    field_simp
    ring
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
    rw [hS, show j + 2 - 1 = j + 1 by omega]
    push_cast
    field_simp
    ring
  · have ha := tendsto_self_mul_const_pow_of_lt_one hδ.1 hδ.2
    have hb := (tendsto_pow_atTop_nhds_zero_of_lt_one hδ.1 hδ.2).comp (tendsto_add_atTop_nat 1)
    simpa using (ha.add (hb.div_const (1 - δ))).const_mul u

-- The main theorem (`b = 1`, `d = δ`) gives this solution the clonal count `δ u / (1 - δ)`.
example (u : ℝ) {δ : ℝ} (hδ : δ ∈ Ico (0 : ℝ) 1) :
    ∃ m, IsFirstStepSolution u δ {1} m ∧ m 1 = δ * u / (1 - δ) := by
  have h := (expected_clonal_subclonal_passengers (b := 1) (d := δ) hδ.1 hδ.2 u).2.2.1
  simp only [div_one] at h
  exact ⟨_, isFirstStepSolution_clonal u hδ, (h.2.2 _ (isFirstStepSolution_clonal u hδ)).2⟩

-- `δ = 1/2`, `u = 3/200`, `α = 1/2`: the expected numbers `3/100` (subclonal above one half)
-- and `3/200` (clonal).
example : (∃ m, IsFirstStepSolution (3 / 200) (1 / 2) (Ioo (1 / 2) 1) m ∧ m 1 = 3 / 100) ∧
    ∃ m, IsFirstStepSolution (3 / 200) (1 / 2) {1} m ∧ m 1 = 3 / 200 := by
  have h := expected_clonal_subclonal_passengers (b := 2) (d := 1) zero_le_one one_lt_two
    (3 / 200)
  obtain ⟨-, hsub, hclon, -, -⟩ := h
  obtain ⟨-, ⟨m, hm⟩, hval⟩ := hsub (1 / 2) ⟨by norm_num, by norm_num⟩
  obtain ⟨-, ⟨m', hm'⟩, hval'⟩ := hclon
  refine ⟨⟨m, hm, ?_⟩, m', hm', ?_⟩
  · rw [(hval m hm).2]
    norm_num
  · rw [(hval' m' hm').2]
    norm_num

-- The source's Table 1 at `δ = 0.99`, `u = 0.015`.
example : (0.015 : ℝ) * (1 - 0.01) / ((1 - 0.99) * 0.01) = 148.5 := by norm_num

example : (0.99 : ℝ) * 0.015 / (1 - 0.99) = 1.485 := by norm_num

-- The allele-frequency form at `f = 1/8`.
example (u δ : ℝ) : u / (2 * (1 - δ)) * (1 / (1 / 8) - 1 / 0.25) = 2 * u / (1 - δ) := by
  rw [div_mul_eq_mul_div, div_eq_div_iff_comm]
  norm_num
  ring

-- The same `u / (1 - δ)` gives the same law; another `u / (1 - δ)` gives another.
example : ∀ f ∈ Ioo (0 : ℝ) (1 / 4), 1 / 100 / (2 * (1 - 1 / 2)) * (1 / f - 1 / 0.25) =
    1 / 50 / (2 * (1 - 0)) * (1 / f - 1 / 0.25) :=
  (alleleFrequencyLaw_eq_iff _ _ _ _).2 (by norm_num)

example : ¬ ∀ f ∈ Ioo (0 : ℝ) (1 / 4), 1 / 100 / (2 * (1 - 1 / 2)) * (1 / f - 1 / 0.25) =
    1 / 100 / (2 * (1 - 0)) * (1 / f - 1 / 0.25) := by
  rw [alleleFrequencyLaw_eq_iff]
  norm_num
