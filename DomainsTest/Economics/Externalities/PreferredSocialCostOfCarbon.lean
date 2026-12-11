/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.Externalities.PreferredSocialCostOfCarbon
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Countries with the benefit `10 x - x² / 2` on all real emissions, whose emissions demand
`10 - s` is linear with slope `-1`. With two countries of marginal damages `2` and `3`, the first
country's preferred social cost of carbon is `4`: above its domestic social cost of carbon `2`
and below the global one `5`, as its damage is the smaller. With two identical countries of
marginal damage `2`, it is the global social cost of carbon `4`. -/

open Set Filter Topology MathlibExt.Economics.SocialCostOfCarbon

namespace PreferredSocialCostOfCarbonTest

/-- The benefit `10 x - x² / 2`. -/
private noncomputable def quad (x : ℝ) : ℝ := 10 * x - x ^ 2 / 2

private theorem hasDerivAt_quad (x : ℝ) : HasDerivAt quad (10 - x) x := by
  have h := ((hasDerivAt_id x).const_mul 10).sub ((hasDerivAt_pow 2 x).div_const 2)
  convert h using 1
  · funext y
    simp [quad]
  · simp

private theorem deriv_quad : deriv quad = fun x => 10 - x :=
  funext fun x => (hasDerivAt_quad x).deriv

private theorem emissionsAtMinimum_quad (a t : ℝ) :
    emissionsAtMinimum quad univ a t = 10 - max t a := by
  have hex : ∃ y ∈ (univ : Set ℝ), deriv quad y = max t a :=
    ⟨10 - max t a, mem_univ _, by rw [deriv_quad]; ring⟩
  have h := Function.invFunOn_eq hex
  rw [deriv_quad] at h
  simp only [emissionsAtMinimum, emissionsDemand, deriv_quad]
  linarith

/-- Near a shadow value above `a`, the emissions under that minimum fall with slope `-1`. -/
private theorem hasDerivAt_emissionsAtMinimum_quad {a t : ℝ} (ht : a < t) :
    HasDerivAt (emissionsAtMinimum quad univ a) (-1) t := by
  have heq : (fun s => 10 - s) =ᶠ[𝓝 t] emissionsAtMinimum quad univ a := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    rw [emissionsAtMinimum_quad, max_eq_left (le_of_lt hs)]
  have h : HasDerivAt (fun s : ℝ => 10 - s) (-1) t := by
    simpa using (hasDerivAt_id t).const_sub 10
  exact h.congr_of_eventuallyEq heq.symm

private theorem strictAntiOn_deriv_quad : StrictAntiOn (deriv quad) univ := by
  intro x _ y _ hxy
  simp only [deriv_quad]
  linarith

/-- The marginal damages `2` and `3`. -/
private def damage : Fin 2 → ℝ := ![2, 3]

/-- The first country's net benefit under the minimum `t`, near `t = 4`. -/
private theorem netBenefit_near (t : ℝ) (ht : 3 < t) :
    quad (emissionsAtMinimum quad univ (damage 0) t) -
        damage 0 * ∑ j, emissionsAtMinimum quad univ (damage j) t = 10 + 4 * t - t ^ 2 / 2 := by
  simp only [Fin.sum_univ_two, emissionsAtMinimum_quad, damage]
  norm_num
  rw [max_eq_left (by linarith), max_eq_left (by linarith)]
  simp only [quad]
  ring

-- The first country's preferred social cost of carbon `4` exceeds its domestic social cost of
-- carbon `2` and is below the global social cost of carbon `5`.
example : (2 : ℝ) < 4 ∧ (4 : ℝ) < globalSocialCostOfCarbon damage ∧
    (4 : ℝ) = 2 + 2 / (-1) * (-1) := by
  have hmax : IsLocalMax (fun t => quad (emissionsAtMinimum quad univ (damage 0) t) -
      damage 0 * ∑ j, emissionsAtMinimum quad univ (damage j) t) 4 := by
    filter_upwards [Ioi_mem_nhds (show (3 : ℝ) < 4 by norm_num)] with t ht
    rw [netBenefit_near t ht, netBenefit_near 4 (by norm_num)]
    nlinarith [sq_nonneg (t - 4)]
  have hd : ∀ j : Fin 2, damage j < 4 := fun j => by fin_cases j <;> norm_num [damage]
  have hpscc := preferredSocialCostOfCarbon (B := fun _ => quad) (α := damage) (U := fun _ => univ)
    (fun _ => isOpen_univ)
    (fun _ x _ => (hasDerivAt_quad x).differentiableAt.differentiableWithinAt)
    (fun _ => strictAntiOn_deriv_quad) (fun j => by fin_cases j <;> norm_num [damage]) (i := 0)
    (s := 4) ⟨6, mem_univ _, by rw [deriv_quad]; norm_num [damage]⟩ hmax
    (x' := fun _ => -1) (fun j => hasDerivAt_emissionsAtMinimum_quad (hd j)) (by norm_num)
  have hsum : ∑ j ∈ Finset.univ.erase (0 : Fin 2), (fun _ : Fin 2 => (-1 : ℝ)) j = -1 := by
    rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _)]
    simp
  refine ⟨hpscc.2.1 (by rw [hsum]; norm_num), ?_, ?_⟩
  · have h4 := hpscc.2.2.2 (fun _ => -1) (fun _ => by norm_num)
      (fun j t ht => hasDerivAt_emissionsAtMinimum_quad ht) hd
    exact ((h4.2.1 1 (by decide) (fun k => by fin_cases k <;> simp)).1 rfl).1.2
      (by norm_num [damage])
  · norm_num

/-- Two identical countries with marginal damage `2`. -/
private def damage₀ : Fin 2 → ℝ := fun _ => 2

-- For two identical countries, the preferred social cost of carbon is the global one, `4`.
example : (4 : ℝ) = globalSocialCostOfCarbon damage₀ := by
  have hnear : ∀ t : ℝ, 3 < t → quad (emissionsAtMinimum quad univ (damage₀ 0) t) -
      damage₀ 0 * ∑ j, emissionsAtMinimum quad univ (damage₀ j) t =
        4 * t - t ^ 2 / 2 + 18 - 8 := by
    intro t ht
    simp only [Fin.sum_univ_two, emissionsAtMinimum_quad, damage₀]
    rw [max_eq_left (by linarith)]
    simp only [quad]
    ring
  have hmax : IsLocalMax (fun t => quad (emissionsAtMinimum quad univ (damage₀ 0) t) -
      damage₀ 0 * ∑ j, emissionsAtMinimum quad univ (damage₀ j) t) 4 := by
    filter_upwards [Ioi_mem_nhds (show (3 : ℝ) < 4 by norm_num)] with t ht
    rw [hnear t ht, hnear 4 (by norm_num)]
    nlinarith [sq_nonneg (t - 4)]
  have hpscc := preferredSocialCostOfCarbon (B := fun _ => quad) (α := damage₀)
    (U := fun _ => univ) (fun _ => isOpen_univ)
    (fun _ x _ => (hasDerivAt_quad x).differentiableAt.differentiableWithinAt)
    (fun _ => strictAntiOn_deriv_quad) (fun _ => by norm_num [damage₀]) (i := 0) (s := 4)
    ⟨6, mem_univ _, by rw [deriv_quad]; norm_num [damage₀]⟩ hmax (x' := fun _ => -1)
    (fun _ => hasDerivAt_emissionsAtMinimum_quad (by norm_num [damage₀])) (by norm_num)
  exact hpscc.2.2.1 (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)

end PreferredSocialCostOfCarbonTest
