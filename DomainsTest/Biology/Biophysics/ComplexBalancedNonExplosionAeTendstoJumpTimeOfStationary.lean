/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Biophysics.ComplexBalancedNonExplosionAeTendstoJumpTimeOfStationary

/-!
# Tests for stationary-distribution non-explosion

For rates satisfying Condition 1 (nonnegative rates, summable off-diagonal rows and columns
bounded above), detailed balance implies the stationary forward equation and hence
non-explosion when the weighted exit rates are summable. A three-state chain has transitions
`0 → 1` at rate two, `1 → 0` at rate one, and an absorbing state two. One stationary distribution
is `1/6`, `1/3`, `1/2` (detailed balance holds between 0 and 1). The theorem applies from all
three states, including the padded absorbing state.

Source: D. F. Anderson, D. Cappelletti, M. Koyama, T. G. Kurtz, "Non-explosivity of
stochastically modeled reaction networks that are complex balanced", Bull. Math. Biol. 80 (2018)
2561–2579, Theorem 2.
-/

public section

open MeasureTheory ProbabilityTheory Filter
open WantedExt.Biology.Biophysics.ComplexBalancedNonExplosionWanted
open MathlibExt.Biology.Dynamics.StochasticCRNNonExplosion

namespace DomainsTest.Biology.Biophysics.ComplexBalancedNonExplosionAeTendstoJumpTimeOfStationary

theorem detailed_balance_nonexplosive {σ : Type*} [DecidableEq σ] [Countable σ]
    [MeasurableSpace σ] [MeasurableSingletonClass σ] {q : σ → σ → ℝ}
    (hq : ∀ x y, 0 ≤ q x y) (hsum : ∀ x, Summable fun y => if y = x then 0 else q x y)
    (hbdd : ∀ x, BddAbove (Set.range fun y => q y x)) {π : σ → ℝ} (hπ : ∀ x, 0 ≤ π x)
    (hπ1 : HasSum π 1) (hdb : ∀ x y, π x * q x y = π y * q y x)
    (h13 : Summable fun x => π x * totalRate q x) (P : σ → PMF σ)
    (hP : ∀ x y, (P x y).toReal = jumpProb q x y) (x₀ : σ) (hx₀ : π x₀ ≠ 0) :
    ∀ᵐ ω ∂JumpHold.inputMeasure P, Tendsto (JumpHold.jumpTime (holdRate q) x₀ ω) atTop atTop := by
  apply ae_tendsto_jumpTime_of_stationary hq hsum hbdd hπ hπ1 ?_ h13 P hP x₀ hx₀
  intro x
  have h := (hsum x).hasSum.mul_left (π x)
  change HasSum (fun y => π x * (if y = x then 0 else q x y)) (π x * totalRate q x) at h
  refine h.congr_fun fun y => ?_
  by_cases hy : y = x
  · simp [hy]
  · simp only [ite_eq_right hy]
    exact hdb y x

private instance : MeasurableSpace (Fin 3) := ⊤

private def rates (x y : Fin 3) : ℝ :=
  if x = 0 ∧ y = 1 then 2 else if x = 1 ∧ y = 0 then 1 else 0

private noncomputable def weights (x : Fin 3) : ℝ :=
  if x = 0 then 1 / 6 else if x = 1 then 1 / 3 else 1 / 2

private def nextState (x : Fin 3) : Fin 3 :=
  if x = 0 then 1 else if x = 1 then 0 else 2

private noncomputable def kernel (x : Fin 3) : PMF (Fin 3) := PMF.pure (nextState x)

example : totalRate rates 0 = 2 ∧ totalRate rates 1 = 1 ∧ totalRate rates 2 = 0 := by
  norm_num [totalRate, rates, tsum_fintype, Fin.sum_univ_three]

example : holdRate rates 2 = 1 ∧ kernel 2 2 = 1 ∧ kernel 2 0 = 0 ∧ kernel 2 1 = 0 := by
  norm_num [holdRate, totalRate, rates, kernel, nextState, PMF.pure_apply, tsum_fintype,
    Fin.sum_univ_three]

private theorem three_state_nonexplosive (x₀ : Fin 3) :
    ∀ᵐ ω ∂JumpHold.inputMeasure kernel,
      Tendsto (JumpHold.jumpTime (holdRate rates) x₀ ω) atTop atTop := by
  apply detailed_balance_nonexplosive (π := weights) (P := kernel)
  · intro x y
    fin_cases x <;> fin_cases y <;> norm_num [rates]
  · intro x
    exact (hasSum_fintype _).summable
  · intro x
    exact (Set.finite_range _).bddAbove
  · intro x
    fin_cases x <;> norm_num [weights]
  · have h := hasSum_fintype weights
    norm_num [weights, Fin.sum_univ_three] at h
    exact h
  · intro x y
    fin_cases x <;> fin_cases y <;> norm_num [weights, rates]
  · exact (hasSum_fintype _).summable
  · intro x y
    fin_cases x <;> fin_cases y <;>
      norm_num [kernel, nextState, rates, totalRate, jumpProb, PMF.pure_apply, tsum_fintype,
        Fin.sum_univ_three]
  · fin_cases x₀ <;> norm_num [weights]

end DomainsTest.Biology.Biophysics.ComplexBalancedNonExplosionAeTendstoJumpTimeOfStationary
