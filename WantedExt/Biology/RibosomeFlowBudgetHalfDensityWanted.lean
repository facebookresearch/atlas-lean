/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import WantedExt.Biology.RibosomeFlowWanted

/-!
# Half density of the budget-optimal ribosome flow model

The ribosome flow model (RFM) with `n` sites, occupancies `x₁, …, xₙ ∈ [0, 1]`, initiation rate
`λ₀`, elongation rates `λ₁, …, λₙ₋₁` and exit rate `λₙ` is the system
`ẋᵢ = λᵢ₋₁ xᵢ₋₁ (1 - xᵢ) - λᵢ xᵢ (1 - xᵢ₊₁)` with `x₀ = 1` and `xₙ₊₁ = 0`, whose vector field
is `RibosomeFlowWanted.vectorField`; its steady-state translation rate is `R = λₙ eₙ`
(`RibosomeFlowWanted.translationRate`). For positive rates the steady state is the unique
equilibrium in the unit cube (`RibosomeFlowWanted.existsUnique_globallyAttracting_equilibrium`
states this, with global attraction, for `n ≥ 2`).

Problem 1 of Zarai, Margaliot and Tuller with the homogeneous budget maximizes `R` over rates
`λᵢ ≥ 0` with `λ₀ + ⋯ + λₙ ≤ 1`. `budgetOptimal_halfDensity` states their Proposition 4: the
optimal steady-state occupancies are antisymmetric about the center of the chain, decrease
strictly along it and cross `1/2` at the center, so the optimal mean density is `1/2`, and the
optimal rates are symmetric and grow toward the center.

## References

* Y. Zarai, M. Margaliot and T. Tuller, "On the ribosomal density that maximizes protein
  translation rate", PLoS ONE 11 (2016) e0166481, https://doi.org/10.1371/journal.pone.0166481.
-/

@[expose] public section

namespace WantedExt.Biology.RibosomeFlowBudgetHalfDensityWanted

open WantedExt.Biology.RibosomeFlowWanted

/-- `e` is a steady state of the ribosome flow model with `n` sites and rates `rates`
(`rates j` is `λⱼ`, and coordinate `i` of `e` is site `i + 1`): it lies in the unit cube
`[0, 1]ⁿ` and the ribosome flow vector field `vectorField n rates` vanishes at `e`. -/
def IsSteadyState (n : ℕ) (rates : Fin (n + 1) → ℝ) (e : Fin n → ℝ) : Prop :=
  e ∈ Set.Icc 0 1 ∧ vectorField n rates e = 0

/-- The rates allowed by the homogeneous budget: `λᵢ ≥ 0` for `i = 0, …, n` and
`λ₀ + ⋯ + λₙ ≤ 1`. -/
def budgetRates (n : ℕ) : Set (Fin (n + 1) → ℝ) :=
  {rates | (∀ i, 0 ≤ rates i) ∧ ∑ i, rates i ≤ 1}

/-- The rates `rates`, with the steady state `e`, solve Problem 1 with the homogeneous budget for
a chain of `n ≥ 1` sites: `rates` is in `budgetRates n`, `e` is a steady state for `rates`, and
for every `rates'` in `budgetRates n` and every steady state `e'` for `rates'` the translation
rate `λ'ₙ e'ₙ` is at most `λₙ eₙ`. -/
def IsBudgetOptimal (n : ℕ) (hn : 0 < n) (rates : Fin (n + 1) → ℝ) (e : Fin n → ℝ) : Prop :=
  rates ∈ budgetRates n ∧ IsSteadyState n rates e ∧
    ∀ rates' ∈ budgetRates n, ∀ e' : Fin n → ℝ, IsSteadyState n rates' e' →
      translationRate n hn rates' e' ≤ translationRate n hn rates e

/-- **Half density of the budget-optimal ribosome flow model** (Proposition 4 of Zarai, Margaliot
and Tuller). Consider the ribosome flow model with `n ≥ 1` sites and Problem 1 with the
homogeneous budget: maximize the steady-state translation rate `R = λₙ eₙ` over rates
`λ₀, …, λₙ ≥ 0` with `λ₀ + ⋯ + λₙ ≤ 1`. This problem has an optimal solution. For every optimal
solution, with rates `λ*` and steady state `e*` (in the Lean, coordinate `i` of `e` is site
`i + 1` and `Fin.rev` reverses the indices):

1. `e*ᵢ = 1 - e*ₙ₊₁₋ᵢ` for `i = 1, …, n`;
2. `e*₁ > e*₂ > ⋯ > e*ₙ`;
3. `e*ᵢ > 1/2` for every site `i` with `2 i ≤ n`, `e*ᵢ = 1/2` for the site `i` with
   `2 i = n + 1` (when `n` is odd), and `e*ᵢ < 1/2` for every site `i` with `2 i ≥ n + 2`; with
   item 2 this is `e*₁ > ⋯ > e*_{n/2} > 1/2 > e*_{n/2+1} > ⋯ > e*ₙ` for even `n` and
   `e*₁ > ⋯ > e*_{(n-1)/2} > e*_{(n+1)/2} = 1/2 > ⋯ > e*ₙ` for odd `n`;
4. the mean density is `(e*₁ + ⋯ + e*ₙ) / n = 1/2`;
5. the rates are symmetric, `λ*ᵢ = λ*ₙ₋ᵢ` for `i = 0, …, n`;
6. the rates grow toward the center: `λ*₀ < λ*₁ < ⋯ < λ*_{⌊n/2⌋}`, so with item 5 they decrease
   from the center to `λ*ₙ`.

Source: Y. Zarai, M. Margaliot and T. Tuller, "On the ribosomal density that maximizes protein
translation rate", PLoS ONE 11 (2016) e0166481, https://doi.org/10.1371/journal.pone.0166481:
Problem 1, Eqs. (11)–(12), and Proposition 4, Eqs. (13)–(15), for items 1–4. Items 5 and 6 are
Eqs. (34) and (33) in the proof of Proposition 4, which the source cites from a preprint of
Y. Zarai and M. Margaliot, published as "On minimizing the maximal characteristic frequency of a
linear chain", IEEE Trans. Automat. Control 62 (2017) 4827–4833,
https://doi.org/10.1109/TAC.2017.2688323. The existence of an optimal solution is in Section A.4
of the source, which cites G. Poker, Y. Zarai, M. Margaliot and T. Tuller, J. R. Soc. Interface
11 (2014) 20140713, https://doi.org/10.1098/rsif.2014.0713. -/
theorem_wanted budgetOptimal_halfDensity (n : ℕ) (hn : 0 < n) :
    (∃ (rates : Fin (n + 1) → ℝ) (e : Fin n → ℝ), IsBudgetOptimal n hn rates e) ∧
    ∀ (rates : Fin (n + 1) → ℝ) (e : Fin n → ℝ), IsBudgetOptimal n hn rates e →
      (∀ i : Fin n, e i = 1 - e i.rev) ∧
      StrictAnti e ∧
      (∀ i : Fin n, 2 * (i.val + 1) ≤ n → 1 / 2 < e i) ∧
      (∀ i : Fin n, 2 * (i.val + 1) = n + 1 → e i = 1 / 2) ∧
      (∀ i : Fin n, n + 2 ≤ 2 * (i.val + 1) → e i < 1 / 2) ∧
      (∑ i, e i) / n = 1 / 2 ∧
      (∀ i : Fin (n + 1), rates i = rates i.rev) ∧
      ∀ i j : Fin (n + 1), i < j → 2 * j.val ≤ n → rates i < rates j

end WantedExt.Biology.RibosomeFlowBudgetHalfDensityWanted
