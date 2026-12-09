/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.EliminationOrdering

/-!
# Burden and cost comparison of elimination orderings

The theorem collects the two-area burden comparisons, existence and optimality of
finite decreasing-burden orders, and importation-cost comparisons in the exact linear,
saturated and prevalence models. The proof combines the results of
`Domains.Biology.Epidemiology.EliminationOrdering`.

Source: N. Chitnis, A. Schapira, C. Schindler, M. A. Penny and T. A. Smith, *Mathematical
analysis to prioritise strategies for malaria elimination*, Journal of Theoretical Biology
455 (2018), Sections 3.1–3.2, Eqs. (9)–(11), (15), (18)–(20), Tables 2–3 and Appendices B–G,
https://doi.org/10.1016/j.jtbi.2018.07.007.
-/

@[expose] public section

namespace Domains.Biology.Epidemiology.EliminationOrderings

open Domains.Biology.Epidemiology.EliminationOrdering

-- The pinned interface binds hypothesis names the statement never references.
set_option linter.unusedVariables false in
/-- **Burden and cost comparison of elimination orderings.** Strategy A clears area 1 first;
strategy B clears area 2 first. During its own control, area `i` incurs burden `bᵢ` for time
`Tᵢ`; until control starts it incurs burden `Bᵢ`, and after elimination it incurs no burden.
The eliminated area retains surveillance preventing re-establishment, with transmission
potential `Rᵢ` and importation rate `Vᵢ` while the other area remains endemic. An imported case
costs `β`, and each of its `Rᵢ` expected secondary cases costs `γ`.

For `B₁ > B₂ > 0` and positive durations, the two total burdens have the displayed formulas,
and `E_B - E_A = B₁ T₂ - B₂ T₁`. Equal durations favor A strictly. When `T₁ > T₂`, A has
strictly lower burden iff `B₁ / B₂ > T₁ / T₂`, equal ratios give equal burdens, and A has
weakly lower burden iff `B₁ / B₂ ≥ T₁ / T₂`. The equality and weak clauses separate the tie
case from Table 2's strict comparison. For finitely many areas with a common positive
duration, decreasing-burden orders exist and every such order minimizes `orderBurden`.
The burdens during control may be arbitrary reals, since their contribution cancels.

The additional importation cost of A over B is
`ΔC = V₁ T₂ (β + γ R₁) - V₂ T₁ (β + γ R₂)`. For `R₁ > R₂ > 1`, positive migration intensity
and durations, nonnegative case costs with `β + γ > 0`, and the exact linear model
`V₁ = linearVulnerability η R₂`, `V₂ = linearVulnerability η R₁`, equal durations give
`ΔC = η T (β + γ) (R₂ - R₁) < 0`; `T₁ > T₂` also gives `ΔC < 0`. The identity uses the
linear model, not the approximation `Vᵢ ≈ η (Rⱼ - 1)` or the prevalence model
`Vᵢ = η (1 - 1 / Rⱼ)`: for `β = γ = η = T = 1` and `(R₁, R₂) = (6/5, 11/10)`, the latter
gives `-3/20` rather than `-1/5`. With saturated vulnerabilities `V₁ = V₂ = V > 0`,
`R₁ > R₂ > 1`, equal positive durations and `γ > 0`, `ΔC = V T γ (R₁ - R₂) > 0`, so B is
cheaper. Positivity is explicit where division or a strict comparison requires it.

Source: N. Chitnis, A. Schapira, C. Schindler, M. A. Penny and T. A. Smith, *Mathematical
analysis to prioritise strategies for malaria elimination*, Journal of Theoretical Biology
455 (2018), Sections 3.1–3.2, Eqs. (9)–(11), (15), (18)–(20), Tables 2–3 and Appendices B–G,
https://doi.org/10.1016/j.jtbi.2018.07.007. -/
public theorem burden_and_cost_comparison_of_elimination_orderings :
    (∀ (B₁ B₂ b₁ b₂ T₁ T₂ : ℝ) (hB₂ : 0 < B₂) (hB : B₂ < B₁)
        (hT₁ : 0 < T₁) (hT₂ : 0 < T₂),
      let E_A := burdenA B₁ B₂ b₁ b₂ T₁ T₂
      let E_B := burdenB B₁ B₂ b₁ b₂ T₁ T₂
      E_A = (b₁ + B₂) * T₁ + b₂ * T₂ ∧
      E_B = (b₂ + B₁) * T₂ + b₁ * T₁ ∧
      E_B - E_A = B₁ * T₂ - B₂ * T₁ ∧
      (T₁ = T₂ → E_A < E_B) ∧
      (T₂ < T₁ →
        (E_A < E_B ↔ T₁ / T₂ < B₁ / B₂) ∧
        (B₁ / B₂ = T₁ / T₂ → E_A = E_B) ∧
        (E_A ≤ E_B ↔ T₁ / T₂ ≤ B₁ / B₂))) ∧
    (∀ (n : ℕ) (B b : Fin n → ℝ) (T : ℝ) (hT : 0 < T),
      (∃ σ : Equiv.Perm (Fin n), Antitone (B ∘ σ)) ∧
      ∀ σ : Equiv.Perm (Fin n), Antitone (B ∘ σ) → ∀ τ : Equiv.Perm (Fin n),
        orderBurden B b (fun _ => T) σ ≤ orderBurden B b (fun _ => T) τ) ∧
    (∀ β γ R₁ R₂ V₁ V₂ T₁ T₂ : ℝ,
      let ΔC := costDifference β γ R₁ R₂ V₁ V₂ T₁ T₂
      ΔC = V₁ * T₂ * (β + γ * R₁) - V₂ * T₁ * (β + γ * R₂) ∧
      (∀ (η : ℝ) (hR₂ : 1 < R₂) (hR : R₂ < R₁) (hη : 0 < η)
          (hT₁ : 0 < T₁) (hT₂ : 0 < T₂) (hβ : 0 ≤ β) (hγ : 0 ≤ γ)
          (hβγ : 0 < β + γ) (hV₁ : V₁ = linearVulnerability η R₂)
          (hV₂ : V₂ = linearVulnerability η R₁),
        (T₁ = T₂ → ΔC = η * T₂ * (β + γ) * (R₂ - R₁) ∧ ΔC < 0) ∧
        (T₂ < T₁ → ΔC < 0)) ∧
      (∀ (hR₂ : 1 < R₂) (hR : R₂ < R₁) (hV : 0 < V₁) (hT : 0 < T₂)
          (hγ : 0 < γ) (hVeq : V₁ = V₂) (hTeq : T₁ = T₂),
        ΔC = V₁ * T₂ * γ * (R₁ - R₂) ∧ 0 < ΔC)) ∧
    (costDifference 1 1 (6 / 5) (11 / 10) (prevalence (11 / 10))
        (prevalence (6 / 5)) 1 1 = -3 / 20 ∧
      (1 : ℝ) * 1 * (1 + 1) * (11 / 10 - 6 / 5) = -1 / 5) ∧
    (∀ b₁ b₂ : ℝ, burdenA 2 1 b₁ b₂ 2 1 = burdenB 2 1 b₁ b₂ 2 1)
    := by
  refine ⟨?_, ?_, ?_, costDifference_prevalence_example, ?_⟩
  · intro B₁ B₂ b₁ b₂ T₁ T₂ hB₂ hB _hT₁ hT₂
    refine ⟨burdenA_eq .., burdenB_eq .., burdenB_sub_burdenA .., ?_, ?_⟩
    · intro hT
      subst T₁
      exact burdenA_lt_burdenB_of_eq_duration b₁ b₂ hT₂ hB
    · intro _hT
      exact ⟨burdenA_lt_burdenB_iff_div b₁ b₂ hB₂ hT₂,
        (burdenA_eq_burdenB_iff_div b₁ b₂ hB₂ hT₂).mpr,
        burdenA_le_burdenB_iff_div b₁ b₂ hB₂ hT₂⟩
  · intro n B b T hT
    exact ⟨exists_antitone_comp B,
      fun _ hσ τ => orderBurden_le_of_antitone b hT.le hσ τ⟩
  · intro β γ R₁ R₂ V₁ V₂ T₁ T₂
    refine ⟨rfl, ?_, ?_⟩
    · intro η hR₂ hR hη _hT₁ hT₂ hβ hγ hβγ hV₁ hV₂
      rw [hV₁, hV₂]
      constructor
      · intro hT
        subst T₁
        exact ⟨costDifference_linear_eq .., costDifference_linear_neg hη hT₂ hβγ hR⟩
      · intro hT
        exact costDifference_linear_neg_of_le hη hT₂ hT.le hβ hγ hβγ
          (zero_le_one.trans hR₂.le) hR (hR₂.trans hR).le
    · intro _hR₂ hR hV hT hγ hVeq hTeq
      subst V₂
      subst T₁
      exact ⟨costDifference_saturated_eq .., costDifference_saturated_pos hV hT hγ hR⟩
  · intro b₁ b₂
    exact (burdenA_eq_burdenB_iff_div b₁ b₂ one_pos one_pos).mpr rfl

end Domains.Biology.Epidemiology.EliminationOrderings
