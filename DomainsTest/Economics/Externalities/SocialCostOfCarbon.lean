/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.Externalities.SocialCostOfCarbon
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-! The page's hypotheses on the benefits give the theorem's; two countries with logarithmic
benefits `cᵢ log x` on the positive emissions, where the efficient emissions are `cᵢ / A` and the
Nash equilibrium is `cᵢ / αᵢ`; and the emissions demand of the benefit `log x`, `s ↦ 1 / s`, with
derivative `-1 / s²`. -/

open Set MathlibExt.GameTheory MathlibExt.Economics.SocialCostOfCarbon

namespace SocialCostOfCarbonTest

/-- Twice differentiable benefits with a negative second derivative on an open interval, as on the
page, have a strictly decreasing derivative there. -/
example {g g' g'' : ℝ → ℝ} {U : Set ℝ} (hUo : IsOpen U) (hUc : Convex ℝ U)
    (hg : ∀ x ∈ U, HasDerivAt g (g' x) x) (hg' : ∀ x ∈ U, HasDerivAt g' (g'' x) x)
    (hneg : ∀ x ∈ U, g'' x < 0) : StrictAntiOn (deriv g) U := by
  have hanti : StrictAntiOn g' U := strictAntiOn_of_deriv_neg hUc
    (fun x hx => (hg' x hx).continuousAt.continuousWithinAt) fun x hx => by
      rw [hUo.interior_eq] at hx
      rw [(hg' x hx).deriv]
      exact hneg x hx
  intro a ha b hb hab
  rw [(hg a ha).deriv, (hg b hb).deriv]
  exact hanti ha hb hab

/-- Logarithmic benefits `c i * log x`. -/
private noncomputable def benefit (i : Fin 2) (x : ℝ) : ℝ := ![6, 12] i * Real.log x

/-- Marginal damages `1` and `2`, so the global social cost of carbon is `3`. -/
private def damage : Fin 2 → ℝ := ![1, 2]

private theorem deriv_benefit (i : Fin 2) {x : ℝ} (hx : 0 < x) :
    deriv (benefit i) x = ![6, 12] i / x := by
  have h : HasDerivAt (benefit i) (![6, 12] i * x⁻¹) x :=
    (Real.hasDerivAt_log hx.ne').const_mul _
  rw [h.deriv, div_eq_mul_inv]

private theorem differentiableOn_benefit (i : Fin 2) : DifferentiableOn ℝ (benefit i) (Ioi 0) :=
  fun _ hx => ((Real.hasDerivAt_log (ne_of_gt hx)).const_mul _).differentiableAt
    |>.differentiableWithinAt

private theorem coeff_pos (i : Fin 2) : (0 : ℝ) < ![6, 12] i := by
  fin_cases i <;> norm_num

private theorem strictAntiOn_deriv_benefit (i : Fin 2) :
    StrictAntiOn (deriv (benefit i)) (Ioi 0) := by
  intro x hx y hy hxy
  rw [deriv_benefit i hx, deriv_benefit i hy]
  exact div_lt_div_of_pos_left (coeff_pos i) hx hxy

/-- The theorem for these benefits and damages, on the positive emissions. -/
local notation "main" => efficient_and_nash_emissions (B := benefit) (α := damage)
  (U := fun _ => Ioi 0) (fun _ => isOpen_Ioi) (fun _ => convex_Ioi 0)
  (fun _ => nonempty_Ioi) differentiableOn_benefit strictAntiOn_deriv_benefit

/-- The emissions `(2, 4)`, where each marginal benefit `cᵢ / x` equals `3`, are efficient. -/
example : IsMaxOn (surplus benefit damage) (univ.pi fun _ => Ioi 0) ![2, 4] := by
  have hx : (![2, 4] : Fin 2 → ℝ) ∈ univ.pi fun _ => Ioi (0 : ℝ) := by
    intro i _
    fin_cases i <;> norm_num
  refine ((main).1 _ hx).2 fun i => ?_
  have hpos : (0 : ℝ) < ![2, 4] i := hx i (mem_univ i)
  rw [deriv_benefit i hpos, globalSocialCostOfCarbon, Fin.sum_univ_two]
  fin_cases i <;> norm_num [damage]

/-- The Nash equilibrium: both countries emit `6`, where `cᵢ / x = αᵢ`. -/
private noncomputable def nash : ∀ _ : Fin 2, Ioi (0 : ℝ) := fun _ => ⟨6, by norm_num⟩

private theorem isNash_nash :
    (emissionsGame benefit damage _ fun _ => nonempty_Ioi).IsNash nash := by
  refine ((main).2.2.1.1 nash).2 fun i => ?_
  rw [deriv_benefit i (nash i).2]
  fin_cases i <;> norm_num [nash, damage]

/-- Every Nash equilibrium is `nash`. -/
example (σ : ∀ _ : Fin 2, Ioi (0 : ℝ))
    (hσ : (emissionsGame benefit damage _ fun _ => nonempty_Ioi).IsNash σ) : σ = nash :=
  (main).2.2.1.2 σ nash hσ isNash_nash

/-- Both countries emit more in the Nash equilibrium than at the efficient emissions `(2, 4)`. -/
example : (∀ i, (![2, 4] : Fin 2 → ℝ) i < nash i) ∧
    ∑ i, (![2, 4] : Fin 2 → ℝ) i < ∑ i, (nash i : ℝ) := by
  have hx : (![2, 4] : Fin 2 → ℝ) ∈ univ.pi fun _ => Ioi (0 : ℝ) := by
    intro i _
    fin_cases i <;> norm_num
  refine (main).2.2.2 inferInstance (fun i => ?_) _ hx nash ?_ isNash_nash
  · fin_cases i <;> norm_num [damage]
  · refine ((main).1 _ hx).2 fun i => ?_
    rw [deriv_benefit i (hx i (mem_univ i)), globalSocialCostOfCarbon, Fin.sum_univ_two]
    fin_cases i <;> norm_num [damage]

/-- The benefit `log x` on the positive emissions has `B' = x⁻¹` and `B'' = -(x²)⁻¹ < 0`; its
emissions demand at `s > 0` is `1 / s`, with derivative `1 / B''(1 / s) = -1 / s²`. -/
example {s : ℝ} (hs : 0 < s) :
    emissionsDemand Real.log (Ioi 0) s = s⁻¹ ∧
      HasDerivAt (emissionsDemand Real.log (Ioi 0)) (-(s ^ 2)⁻¹) s := by
  have hsJ : s ∈ deriv Real.log '' Ioi 0 :=
    ⟨s⁻¹, inv_pos.mpr hs, by rw [Real.deriv_log, inv_inv]⟩
  obtain ⟨⟨-, -, huniq⟩, hder, -⟩ := hasDerivAt_emissionsDemand (B' := fun x => x⁻¹)
    (B'' := fun x => -(x ^ 2)⁻¹) isOpen_Ioi (convex_Ioi 0)
    (fun x hx => Real.hasDerivAt_log (ne_of_gt hx)) (fun x hx => hasDerivAt_inv (ne_of_gt hx))
    (fun x hx => neg_neg_of_pos (inv_pos.mpr (pow_pos hx 2))) hsJ
  have hd : emissionsDemand Real.log (Ioi 0) s = s⁻¹ :=
    (huniq s⁻¹ (inv_pos.mpr hs) (by rw [Real.deriv_log, inv_inv])).symm
  refine ⟨hd, ?_⟩
  rw [hd] at hder
  convert hder using 1
  field_simp

end SocialCostOfCarbonTest
