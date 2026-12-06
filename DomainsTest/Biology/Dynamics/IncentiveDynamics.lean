/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Dynamics.IncentiveDynamics
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Tests for `Domains.Biology.Dynamics.IncentiveDynamics`

The replicator incentive `φ_i(x) = x_i ((A x)_i - x · A x)` of a matrix game is payoff positive
for every payoff matrix. For the Hawk–Dove game with value `2` and cost `4`,
`A = [[-1, 2], [0, 1]]`, the mixed state `p = (1/2, 1/2)` is an evolutionarily stable state and
an incentive stable state of the replicator incentive: the incentive stability gap at a state
`x = (a, 1 - a)` with positive coordinates is `p · A x - x · A x = 2 (a - 1/2)²`. The main theorem
then applies: the Kullback–Leibler divergence from `p` is a local Lyapunov function, and `p` is
Lyapunov stable and locally attracting, with forward solutions from every state of the simplex
near `p`.
-/

namespace DomainsTest.Biology.Dynamics.IncentiveDynamics

open Domains.Biology.Dynamics.IncentiveDynamics Matrix Filter Topology
open MathlibExt.Biology.Dynamics.Replicator (relEntropy IsESS)
open MathlibExt.Analysis.ODE (IsForwardSolution)

/-- The replicator incentive `φ_i(x) = x_i ((A x)_i - x · A x)` of the payoff matrix `A`. -/
noncomputable def replicatorIncentive {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ)
    (x : ι → ℝ) : ι → ℝ :=
  fun i => x i * ((A *ᵥ x) i - x ⬝ᵥ A *ᵥ x)

/-- The replicator incentive is payoff positive for every payoff matrix. -/
theorem replicatorIncentive_isPayoffPositive {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) :
    IsPayoffPositive A (replicatorIncentive A) := by
  intro x _ h1 i hi
  have hsum : ∑ j, replicatorIncentive A x j = 0 := by
    simp only [replicatorIncentive, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, h1,
      one_mul]
    simp [dotProduct]
  rw [hsum, sub_zero, show replicatorIncentive A x i / x i = (A *ᵥ x) i - x ⬝ᵥ A *ᵥ x from
    mul_div_cancel_left₀ _ hi.ne', sub_pos]

/-- The Hawk–Dove payoff matrix with value `2` and cost `4`. -/
def hawkDove : Matrix (Fin 2) (Fin 2) ℝ := !![-1, 2; 0, 1]

/-- The mixed Hawk–Dove state `(1/2, 1/2)`. -/
noncomputable def hawkDoveESS : Fin 2 → ℝ := ![1 / 2, 1 / 2]

-- For `x = (a, 1 - a)`, `p · A x - x · A x = 2 (a - 1/2)²`.
private theorem hawkDove_gap (x : Fin 2 → ℝ) (h1 : x 0 + x 1 = 1) :
    hawkDoveESS ⬝ᵥ hawkDove *ᵥ x - x ⬝ᵥ hawkDove *ᵥ x = 2 * (x 0 - 1 / 2) ^ 2 := by
  have hx1 : x 1 = 1 - x 0 := by linarith
  simp [hawkDoveESS, hawkDove, dotProduct, mulVec, Fin.sum_univ_two, hx1]
  ring

private theorem hawkDove_ne {x : Fin 2 → ℝ} (h1 : x 0 + x 1 = 1) (hne : x ≠ hawkDoveESS) :
    x 0 ≠ 1 / 2 := by
  intro h
  refine hne (funext fun i => ?_)
  fin_cases i
  · simp [hawkDoveESS, h]
  · simp [hawkDoveESS]
    linarith

/-- The mixed Hawk–Dove state is an evolutionarily stable state. -/
theorem hawkDove_isESS : IsESS hawkDove hawkDoveESS := by
  refine ⟨⟨fun i => by fin_cases i <;> norm_num [hawkDoveESS], by
    norm_num [hawkDoveESS, Fin.sum_univ_two]⟩, fun q hq hne => Or.inr ⟨?_, ?_⟩⟩
  · have h1 : q 0 + q 1 = 1 := by simpa [Fin.sum_univ_two] using hq.2
    simp [hawkDoveESS, hawkDove, dotProduct, mulVec, Fin.sum_univ_two]
    linarith
  · have h1 : q 0 + q 1 = 1 := by simpa [Fin.sum_univ_two] using hq.2
    have := hawkDove_gap q h1
    have hsq : 0 < (q 0 - 1 / 2) ^ 2 := by
      have := hawkDove_ne h1 hne
      positivity
    linarith

/-- The mixed Hawk–Dove state is an incentive stable state of the replicator incentive. -/
theorem hawkDove_isIncentiveStable :
    IsIncentiveStable (replicatorIncentive hawkDove) hawkDoveESS := by
  refine ⟨fun i => by fin_cases i <;> norm_num [hawkDoveESS], by
    norm_num [hawkDoveESS, Fin.sum_univ_two], 1 / 2, by norm_num,
    fun x _ h1 hne hd => ?_⟩
  have h1' : x 0 + x 1 = 1 := by simpa [Fin.sum_univ_two] using h1
  have hxpos : ∀ i, 0 < x i := fun i => by
    have h := norm_le_pi_norm (x - hawkDoveESS) i
    rw [Pi.sub_apply, Real.norm_eq_abs] at h
    have h2 := neg_abs_le (x i - hawkDoveESS i)
    have h3 : hawkDoveESS i = 1 / 2 := by fin_cases i <;> rfl
    linarith
  have hsum : ∑ i, replicatorIncentive hawkDove x i = 0 := by
    simp only [replicatorIncentive, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, h1,
      one_mul]
    simp [dotProduct]
  have hterm : ∀ i, hawkDoveESS i * replicatorIncentive hawkDove x i / x i =
      hawkDoveESS i * ((hawkDove *ᵥ x) i - x ⬝ᵥ hawkDove *ᵥ x) := fun i => by
    rw [replicatorIncentive, mul_comm (x i), ← mul_assoc, mul_div_assoc,
      div_self (hxpos i).ne', mul_one]
  have hp : ∑ i, hawkDoveESS i * ((hawkDove *ᵥ x) i - x ⬝ᵥ hawkDove *ᵥ x) =
      hawkDoveESS ⬝ᵥ hawkDove *ᵥ x - x ⬝ᵥ hawkDove *ᵥ x := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    simp [hawkDoveESS, dotProduct, Fin.sum_univ_two]
    ring
  rw [hsum, Finset.sum_congr rfl fun i _ => hterm i, hp, hawkDove_gap x h1']
  have := hawkDove_ne h1' hne
  positivity

theorem contDiff_replicatorIncentive_hawkDove :
    ContDiff ℝ 1 (replicatorIncentive hawkDove) := by
  refine contDiff_pi.2 fun i => ?_
  simp only [replicatorIncentive, mulVec, dotProduct]
  fun_prop

-- The main theorem for the Hawk–Dove replicator incentive: the Kullback–Leibler divergence from
-- `p` is a local Lyapunov function, `p` is Lyapunov stable and locally attracting, and states of
-- the simplex near `p` start forward solutions.
example : IsLocalLyapunovFunction (replicatorIncentive hawkDove) (relEntropy hawkDoveESS)
    hawkDoveESS :=
  ((relEntropy_isLocalLyapunovFunction_iff hawkDove_isIncentiveStable.1
    hawkDove_isIncentiveStable.2.1).2.1).2 hawkDove_isIncentiveStable

example : ∀ ε > 0, ∃ δ > 0, ∀ x : ℝ → Fin 2 → ℝ,
    IsForwardSolution (field (replicatorIncentive hawkDove)) x → (∀ i, 0 ≤ x 0 i) →
      ∑ i, x 0 i = 1 → ‖x 0 - hawkDoveESS‖ < δ → ∀ t, 0 ≤ t → ‖x t - hawkDoveESS‖ < ε :=
  ((relEntropy_isLocalLyapunovFunction_iff hawkDove_isIncentiveStable.1
    hawkDove_isIncentiveStable.2.1).2.2.1 hawkDove_isIncentiveStable
      (Eventually.of_forall fun _ =>
        contDiff_replicatorIncentive_hawkDove.continuous.continuousAt)).1

example : ∃ δ > 0, ∀ x : ℝ → Fin 2 → ℝ,
    IsForwardSolution (field (replicatorIncentive hawkDove)) x → (∀ i, 0 ≤ x 0 i) →
      ∑ i, x 0 i = 1 → ‖x 0 - hawkDoveESS‖ < δ → Tendsto x atTop (𝓝 hawkDoveESS) :=
  ((relEntropy_isLocalLyapunovFunction_iff hawkDove_isIncentiveStable.1
    hawkDove_isIncentiveStable.2.1).2.2.1 hawkDove_isIncentiveStable
      (Eventually.of_forall fun _ =>
        contDiff_replicatorIncentive_hawkDove.continuous.continuousAt)).2

example : ∃ δ > 0, ∀ x₀ : Fin 2 → ℝ, (∀ i, 0 ≤ x₀ i) → ∑ i, x₀ i = 1 →
    ‖x₀ - hawkDoveESS‖ < δ →
      ∃ x : ℝ → Fin 2 → ℝ, x 0 = x₀ ∧ IsForwardSolution (field (replicatorIncentive hawkDove)) x :=
  (relEntropy_isLocalLyapunovFunction_iff hawkDove_isIncentiveStable.1
    hawkDove_isIncentiveStable.2.1).2.2.2 hawkDove_isIncentiveStable
      (Eventually.of_forall fun _ => contDiff_replicatorIncentive_hawkDove.contDiffAt)

theorem contDiff_field_replicatorIncentive_hawkDove :
    ContDiff ℝ 1 (field (replicatorIncentive hawkDove)) := by
  refine contDiff_pi.2 fun i => ?_
  simp only [field, replicatorIncentive, mulVec, dotProduct]
  fun_prop

/-- The linearization of the Hawk–Dove replicator field at `p` is nontrivial: in the direction
`(1, -1)` its first coordinate is `-1/2`. -/
theorem fderiv_field_hawkDove_ne_zero :
    fderiv ℝ (field (replicatorIncentive hawkDove)) hawkDoveESS ![1, -1] ≠ 0 := by
  set F := field (replicatorIncentive hawkDove)
  set v : Fin 2 → ℝ := ![1, -1]
  have hline : HasDerivAt (fun t : ℝ => hawkDoveESS + t • v) v 0 :=
    (HasDerivAt.add (hasDerivAt_const (0 : ℝ) hawkDoveESS)
      (HasDerivAt.smul_const (hasDerivAt_id (0 : ℝ)) v)).congr_deriv (by simp)
  have hF : HasFDerivAt F (fderiv ℝ F hawkDoveESS) (hawkDoveESS + (0 : ℝ) • v) := by
    rw [zero_smul, add_zero]
    exact (contDiff_field_replicatorIncentive_hawkDove.differentiable one_ne_zero
      hawkDoveESS).hasFDerivAt
  have hcomp := hasDerivAt_pi.1 (hF.comp_hasDerivAt 0 hline) 0
  have hpoly : (fun t : ℝ => (F ∘ fun t => hawkDoveESS + t • v) t 0) =
      fun t => (1 / 2 + t) * (-t + 2 * t ^ 2) := by
    funext t
    simp [F, v, field, replicatorIncentive, hawkDove, hawkDoveESS, mulVec, dotProduct,
      Fin.sum_univ_two]
    ring
  have hexplicit : HasDerivAt (fun t : ℝ => (1 / 2 + t) * (-t + 2 * t ^ 2)) (-1 / 2) 0 :=
    (HasDerivAt.mul (HasDerivAt.add (hasDerivAt_const (0 : ℝ) (1 / 2 : ℝ)) (hasDerivAt_id (0 : ℝ)))
      (HasDerivAt.add (HasDerivAt.neg (hasDerivAt_id (0 : ℝ)))
        (HasDerivAt.const_mul (2 : ℝ) (hasDerivAt_pow 2 (0 : ℝ))))).congr_deriv (by norm_num)
  rw [hpoly] at hcomp
  have h0 := hcomp.unique hexplicit
  intro hzero
  rw [hzero] at h0
  norm_num at h0

-- The hypotheses of the wanted ESS theorem all hold together for the Hawk–Dove replicator
-- incentive: an interior ESS, payoff positivity, a continuously differentiable incentive and a
-- nontrivial linearization at `p` along the vectors with coordinate sum `0`.
example : IsESS hawkDove hawkDoveESS ∧ (∀ i, 0 < hawkDoveESS i) ∧
    IsPayoffPositive hawkDove (replicatorIncentive hawkDove) ∧
    (∀ᶠ y in 𝓝 hawkDoveESS, ContDiffAt ℝ 1 (replicatorIncentive hawkDove) y) ∧
    ∃ v : Fin 2 → ℝ, ∑ i, v i = 0 ∧
      fderiv ℝ (field (replicatorIncentive hawkDove)) hawkDoveESS v ≠ 0 :=
  ⟨hawkDove_isESS, hawkDove_isIncentiveStable.1, replicatorIncentive_isPayoffPositive hawkDove,
    Eventually.of_forall fun _ => contDiff_replicatorIncentive_hawkDove.contDiffAt,
    ![1, -1], by simp [Fin.sum_univ_two], fderiv_field_hawkDove_ne_zero⟩

end DomainsTest.Biology.Dynamics.IncentiveDynamics
