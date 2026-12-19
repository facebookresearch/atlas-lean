/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Haldane relation of the convenience rate law

Where the convenience rate law without modifiers vanishes at positive enzyme and reactant
concentrations, the mass-action ratio of products to substrates equals the ratio of turnover
rates times the ratio of the products' and substrates' constants, each raised to its
stoichiometric coefficient (`convenience_haldane_relation`).

Source: W. Liebermeister and E. Klipp, "Bringing metabolic networks to life: convenience rate
law and thermodynamic constraints", Theoretical Biology and Medical Modelling 3 (2006), 41,
Results, "Thermodynamic dependence between parameters", Eqs. (15)–(16),
https://doi.org/10.1186/1742-4682-3-41.
-/

@[expose] public section

namespace MathlibExt.Biology.Dynamics.ConvenienceKinetics

open scoped BigOperators

/-- **Haldane relation of the convenience rate law.** For a reversible reaction with substrates
`a i` (stoichiometric coefficients `α i > 0`, constants `Ka i > 0`) and products `b j`
(coefficients `β j > 0`, constants `Kb j > 0`), turnover rates `kPlus` and `kMinus > 0`, no
activators or inhibitors, enzyme abundance `E > 0` and all concentrations positive, the
convenience rate law, with normalized concentrations `ã i = a i / Ka i` and `b̃ j = b j / Kb j`,
is

`v = E (kPlus ∏ ã i ^ α i - kMinus ∏ b̃ j ^ β j) /
  (∏ (∑_{m ≤ α i} ã i ^ m) + ∏ (∑_{m ≤ β j} b̃ j ^ m) - 1)`.

If `v = 0`, then
`(∏ b j ^ β j) / (∏ a i ^ α i) = (kPlus / kMinus) * (∏ Kb j ^ β j) / (∏ Ka i ^ α i)`.
The positivity of `kPlus` and of the stoichiometric coefficients, part of the rate law's setting,
is not used.

Source: W. Liebermeister and E. Klipp, "Bringing metabolic networks to life: convenience rate
law and thermodynamic constraints", Theoretical Biology and Medical Modelling 3 (2006), 41,
Results, "Thermodynamic dependence between parameters", Eqs. (15)–(16) (Haldane relationship
from setting Eq. (3) to zero), https://doi.org/10.1186/1742-4682-3-41. -/
public theorem convenience_haldane_relation {nA nB : ℕ} (α : Fin nA → ℕ) (β : Fin nB → ℕ)
    (a Ka : Fin nA → ℝ) (b Kb : Fin nB → ℝ) (E kPlus kMinus : ℝ)
    (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) (hE : 0 < E)
    (hkMinus : 0 < kMinus)
    (hKa : ∀ i, 0 < Ka i) (hKb : ∀ j, 0 < Kb j)
    (hv : E * (kPlus * (∏ i, (a i / Ka i) ^ α i) - kMinus * (∏ j, (b j / Kb j) ^ β j)) /
        ((∏ i, ∑ m ∈ Finset.range (α i + 1), (a i / Ka i) ^ m) +
          (∏ j, ∑ m ∈ Finset.range (β j + 1), (b j / Kb j) ^ m) - 1) = 0) :
    (∏ j, b j ^ β j) / (∏ i, a i ^ α i) =
      kPlus / kMinus * (∏ j, Kb j ^ β j) / (∏ i, Ka i ^ α i) := by
  -- Each inclusive geometric sum of a nonnegative number is at least one.
  have hgeom : ∀ (x : ℝ) (n : ℕ), 0 ≤ x → 1 ≤ ∑ m ∈ Finset.range (n + 1), x ^ m := by
    intro x n hx
    rw [Finset.sum_range_succ']
    simp only [pow_zero]
    have : 0 ≤ ∑ m ∈ Finset.range n, x ^ (m + 1) :=
      Finset.sum_nonneg fun m _ => pow_nonneg hx _
    linarith
  have hprod : ∀ {n : ℕ} (k : Fin n → ℕ) (x : Fin n → ℝ), (∀ i, 0 ≤ x i) →
      1 ≤ ∏ i, ∑ m ∈ Finset.range (k i + 1), x i ^ m := by
    intro n k x hx
    calc (1 : ℝ) = ∏ _i : Fin n, (1 : ℝ) := by simp
      _ ≤ ∏ i, ∑ m ∈ Finset.range (k i + 1), x i ^ m :=
        Finset.prod_le_prod₀ (fun _ _ => zero_le_one) fun i _ => hgeom (x i) (k i) (hx i)
  have hden : 0 < (∏ i, ∑ m ∈ Finset.range (α i + 1), (a i / Ka i) ^ m) +
      (∏ j, ∑ m ∈ Finset.range (β j + 1), (b j / Kb j) ^ m) - 1 := by
    have h1 := hprod α (fun i => a i / Ka i) fun i => (div_pos (ha i) (hKa i)).le
    have h2 := hprod β (fun j => b j / Kb j) fun j => (div_pos (hb j) (hKb j)).le
    linarith
  -- A vanishing rate means a vanishing numerator.
  have hnum : kPlus * (∏ i, (a i / Ka i) ^ α i) = kMinus * (∏ j, (b j / Kb j) ^ β j) := by
    rw [div_eq_zero_iff] at hv
    rcases hv with hv | hv
    · rcases mul_eq_zero.mp hv with h | h
      · exact absurd h hE.ne'
      · linarith
    · exact absurd hv hden.ne'
  simp only [div_pow, Finset.prod_div_distrib] at hnum
  have hA : 0 < ∏ i, a i ^ α i := Finset.prod_pos fun i _ => pow_pos (ha i) _
  have hKA : 0 < ∏ i, Ka i ^ α i := Finset.prod_pos fun i _ => pow_pos (hKa i) _
  have hKB : 0 < ∏ j, Kb j ^ β j := Finset.prod_pos fun j _ => pow_pos (hKb j) _
  field_simp at hnum ⊢
  linarith [hnum]

end MathlibExt.Biology.Dynamics.ConvenienceKinetics
