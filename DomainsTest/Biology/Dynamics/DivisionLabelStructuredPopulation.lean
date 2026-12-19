/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.DivisionLabelStructuredPopulation
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Tests for the division- and label-structured population model

The label density of one generation at time $0$; the exponential profile $e^{-x}$ stays a
probability density; the factored solution for constant rates $\alpha = \beta = 1$, no label decay,
dilution factor $2$ and initial profile $e^{-x}$, with its initial condition and subpopulation
sizes; the size of generation $1$ for constant rates; and the size of generation $1$ for rates
constant in time with distinct sums.
-/

@[expose] public section

open Real Set MeasureTheory Finset
open scoped Nat
open Domains.Biology.Dynamics.DivisionLabelStructuredPopulation

namespace DomainsTest.Biology.Dynamics.DivisionLabelStructuredPopulation

/-- At time $0$, generation $1$ with dilution factor $2$ has label density
$2\,n_{0,\mathrm{init}}(2x)$, for any initial profile $n_{0,\mathrm{init}}$. -/
example (k n₀ : ℝ → ℝ) (x : ℝ) : labelDensity 2 k n₀ 1 0 x = 2 * n₀ (2 * x) := by
  simp [labelDensity]

/-- The profile $e^{-x}$ stays a probability density on $(0, \infty)$, for decay rate $1$. -/
example (i : ℕ) (t : ℝ) :
    ∫ x in Ioi 0, labelDensity 2 (fun _ => 1) (fun x => exp (-x)) i t x = 1 :=
  (labelDensity_isProbabilityDensity two_pos _ (fun _ _ => (exp_pos _).le)
    integral_exp_neg_Ioi_zero i t).2.2

/-- The subpopulation sizes for $\alpha = \beta = 1$ and initial size $1$. -/
noncomputable def sizes (i : ℕ) (t : ℝ) : ℝ := (2 * 1 * t) ^ i / i ! * exp (-(1 + 1) * t) * 1

theorem solvesSizeChain_sizes :
    SolvesSizeChain (fun _ _ => 1) (fun _ _ => 1) (∫ x in Ioi 0, exp (-x)) sizes := by
  rw [integral_exp_neg_Ioi_zero]
  exact solvesSizeChain_const_iff.2 fun _ _ _ => rfl

/-- For the profile $e^{-x}$, the decomposed solution starts from $e^{-x}$, and its label
densities integrate to the subpopulation sizes. -/
example (x : ℝ) (i : ℕ) (t : ℝ) :
    sizes 0 0 * labelDensity 2 (fun _ => 0) (fun y => exp (-y) / ∫ x in Ioi 0, exp (-x)) 0 0 x =
        exp (-x) ∧
      ∫ x in Ioi 0, sizes i t *
        labelDensity 2 (fun _ => 0) (fun y => exp (-y) / ∫ x in Ioi 0, exp (-x)) i t x =
        sizes i t := by
  have h := factored_solves (α := fun _ _ => 1) (β := fun _ _ => 1) (k := fun _ => 0)
    continuous_const two_pos (N₀ := fun x => exp (-x))
    (fun _ _ => (differentiableAt_neg_iff.2 differentiableAt_id).exp)
    (by rw [integral_exp_neg_Ioi_zero]; norm_num) solvesSizeChain_sizes (fun _ _ _ => rfl)
  exact ⟨h.1 x, h.2.2.2.2 i t⟩

/-- For $\alpha = \beta = 1$ and initial size $3$, generation $1$ has size $6 e^{-2}$ at
time $1$. -/
example {Nbar : ℕ → ℝ → ℝ} (h : SolvesSizeChain (fun _ _ => 1) (fun _ _ => 1) 3 Nbar) :
    Nbar 1 1 = 6 * exp (-2) := by
  rw [solvesSizeChain_const_iff.1 h 1 1 zero_le_one]
  norm_num
  ring

/-- For rates constant in time with $\alpha_0 + \beta_0 \ne \alpha_1 + \beta_1$, generation $1$
has size $2\alpha_0 \bar N_{0,\mathrm{init}} (e^{-(\alpha_0 + \beta_0) t} -
e^{-(\alpha_1 + \beta_1) t}) / ((\alpha_1 + \beta_1) - (\alpha_0 + \beta_0))$. -/
example {a b : ℕ → ℝ} (hab : Function.Injective fun i => a i + b i) {N₀ : ℝ}
    {Nbar : ℕ → ℝ → ℝ} (h : SolvesSizeChain (fun i _ => a i) (fun i _ => b i) N₀ Nbar) (t : ℝ)
    (ht : 0 ≤ t) :
    Nbar 1 t = 2 * a 0 * N₀ * (exp (-(a 0 + b 0) * t) - exp (-(a 1 + b 1) * t)) /
      ((a 1 + b 1) - (a 0 + b 0)) := by
  have hne : (a 1 + b 1) - (a 0 + b 0) ≠ 0 := fun h0 =>
    absurd (hab (sub_eq_zero.1 h0)) (by norm_num)
  have hne' : (a 0 + b 0) - (a 1 + b 1) ≠ 0 := fun h0 =>
    absurd (hab (sub_eq_zero.1 h0)) (by norm_num)
  rw [(solvesSizeChain_distinct_iff hab).1 h 1 t ht]
  simp only [sum_range_succ, range_one, sum_singleton]
  rw [show (range (1 + 1)).erase 0 = {1} by decide, show (range (1 + 1)).erase 1 = {0} by decide,
    Finset.prod_singleton, Finset.prod_singleton, Finset.prod_singleton]
  field_simp
  ring

end DomainsTest.Biology.Dynamics.DivisionLabelStructuredPopulation
