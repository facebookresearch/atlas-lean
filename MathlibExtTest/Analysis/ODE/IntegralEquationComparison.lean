/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.ODE.IntegralEquationComparison
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Tests for comparison principles for integral equations

Applications of `MathlibExt.Analysis.ODE.IntegralEquationComparison`: the lower bound
`y(1) ≥ -1` for every solution of `y(t) = ∫₀ᵗ f` with `f ≥ -1` wherever `y < 0`; orthant invariance
for the cooperative pair `y₀ = t`, `y₁ = t² / 2` and for `y = (t - 1)²`, whose integrand is negative
where `y > 0`; and the decay bound `e^{-2t} ≤ e^{-t}` from `f = -2 e^{-2t} ≤ -e^{-2t}`.
-/

@[expose] public section

open MeasureTheory Real Set
open MathlibExt.Analysis.ODE

namespace MathlibExtTest.Analysis.ODE.IntegralEquationComparison

/-- **A lower bound from the sign of the integrand where the solution is negative.** Every
continuous `y` on `[0, 1]` with `y(t) = ∫₀ᵗ f` and `f ≥ -1` wherever `y < 0` has `y(1) ≥ -1`. -/
example {y f : ℝ → ℝ} (hy : ContinuousOn y (Icc 0 1)) (hf : IntegrableOn f (Icc 0 1))
    (hy0 : y 0 = 0) (heq : ∀ t ∈ Icc (0 : ℝ) 1, y t = y 0 + ∫ r in (0 : ℝ)..t, f r)
    (hfy : ∀ r ∈ Icc (0 : ℝ) 1, y r < 0 → -1 ≤ f r) : -1 ≤ y 1 := by
  have h := neg_integral_le_of_integral_eq (g := fun _ => 1) hy hy0.ge hf
    continuousOn_const.integrableOn_Icc (fun _ _ => zero_le_one) heq hfy ⟨zero_le_one, le_rfl⟩
  simpa using h

example {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 2) : 0 ≤ t ^ 2 / 2 := by
  have key := nonneg_of_integral_eq (ι := Fin 2) (y := ![fun s => s, fun s => s ^ 2 / 2])
    (f := ![fun _ => 1, fun s => s]) (T := 2) (K := 1) zero_le_one
    (fun i => by
      fin_cases i
      exacts [continuousOn_id, (show ContinuousOn (fun s : ℝ => s ^ 2 / 2) (Icc 0 2) by fun_prop)])
    (fun i => by fin_cases i <;> norm_num)
    (fun i => by
      fin_cases i
      exacts [continuousOn_const.integrableOn_Icc, continuousOn_id.integrableOn_Icc])
    (fun i s hs => by
      fin_cases i
      · change s = 0 + ∫ r in (0 : ℝ)..s, (1 : ℝ)
        simp
      · change s ^ 2 / 2 = 0 ^ 2 / 2 + ∫ r in (0 : ℝ)..s, r
        rw [integral_id]
        ring)
    (fun i r hr hneg => by
      have hsum : (∑ k : Fin 2, max (-(![fun s => s, fun s => s ^ 2 / 2] : Fin 2 → ℝ → ℝ) k r) 0)
          = max (-r) 0 + max (-(r ^ 2 / 2)) 0 := by simp [Fin.sum_univ_two]
      rw [hsum]
      fin_cases i
      · change (-(1 * (max (-r) 0 + max (-(r ^ 2 / 2)) 0))) ≤ 1
        have := le_max_right (-r) 0
        have := le_max_right (-(r ^ 2 / 2)) 0
        linarith
      · change (-(1 * (max (-r) 0 + max (-(r ^ 2 / 2)) 0))) ≤ r
        have := le_max_left (-r) 0
        have := le_max_right (-(r ^ 2 / 2)) 0
        linarith) 1 ht
  exact key

/-- **Orthant invariance needs the bound only where a component is negative.** The integrand
`2 (t - 1)` of `y(t) = (t - 1)²` is negative on `[0, 1)`, but `y` never is. -/
example {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : 0 ≤ (t - 1) ^ 2 := by
  have hd : ∀ x : ℝ, HasDerivAt (fun r : ℝ => (r - 1) ^ 2) (2 * (x - 1)) x := fun x => by
    have h1 := ((hasDerivAt_id x).sub_const 1).pow 2
    refine h1.congr_deriv ?_
    simp only [id, Nat.cast_ofNat, mul_one]
    norm_num
  have key := nonneg_of_integral_eq (ι := Unit) (y := fun _ s => (s - 1) ^ 2)
    (f := fun _ s => 2 * (s - 1)) (T := 1) (K := 0) le_rfl (fun _ => by fun_prop)
    (fun _ => by norm_num)
    (fun _ => (by fun_prop : Continuous fun s : ℝ => 2 * (s - 1)).integrableOn_Icc)
    (fun _ s _ => by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
        ((by fun_prop : Continuous fun s : ℝ => 2 * (s - 1)).intervalIntegrable _ _)]
      ring)
    (fun _ r _ hneg => absurd hneg (not_lt.2 (sq_nonneg _))) () ht
  exact key

private theorem integral_neg_two_exp (t : ℝ) :
    ∫ s in (0 : ℝ)..t, -2 * exp (-2 * s) = exp (-2 * t) - 1 := by
  have hd : ∀ x ∈ uIcc 0 t, HasDerivAt (fun s => exp (-2 * s)) (-2 * exp (-2 * x)) x := by
    intro x _
    have h1 : HasDerivAt (fun s => -2 * s) (-2) x := by
      simpa using (hasDerivAt_id x).const_mul (-2)
    exact (h1.exp).congr_deriv (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous fun s : ℝ => -2 * exp (-2 * s)).intervalIntegrable _ _)]
  simp

/-- **Decay at rate two implies decay at rate one.** For `t ∈ [0, 3]`, `e^{-2t} ≤ e^{-t}`,
obtained from `le_mul_exp_of_integral_eq` with `y(t) = e^{-2t}`, `f = -2 e^{-2t}` and `κ = 1`.
Source: Sontag, *Mathematical Control Theory*, 2nd ed. (1998), Appendix C.3, the
integrating-factor argument in the proof of Lemma C.3.1, p. 475. -/
theorem exp_neg_two_mul_le {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 3) : exp (-2 * t) ≤ exp (-t) := by
  have h := le_mul_exp_of_integral_eq (y := fun s => exp (-2 * s)) (f := fun s => -2 * exp (-2 * s))
    (a := 0) (b := 3) (κ := 1) zero_le_one (by fun_prop)
    ((by fun_prop : Continuous fun s : ℝ => -2 * exp (-2 * s)).integrableOn_Icc)
    (fun s _ => by rw [integral_neg_two_exp]; simp)
    (fun r _ => by have := exp_pos (-2 * r); linarith) ht
  simpa using h

example : exp (-2 * (3 : ℝ)) ≤ exp (-3) := exp_neg_two_mul_le ⟨by norm_num, le_rfl⟩

end MathlibExtTest.Analysis.ODE.IntegralEquationComparison
