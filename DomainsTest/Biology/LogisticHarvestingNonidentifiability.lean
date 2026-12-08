/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.LogisticHarvestingNonidentifiability

/-!
# Tests for structural non-identifiability of logistic growth with harvesting

The vector-field identity, the closed form, the harvested equation, uniqueness, dependence
only on `(Λ, κ)`, constancy on the non-identifiability curve, a non-identifiability
witness, identification of `(Λ, κ)` from observations at `t = 0, 1, 2`, and the long-time
limit `κ`, on the non-degenerate instance `λ = 3`, `d = 1`, `K = 10`, `C₀ = 2` (so
`Λ = 2`, `κ = 20/3`), plus the `λ < d` long-time limit `0` on `λ = 1`, `d = 3`, `K = 10`,
`C₀ = 2`.
-/

@[expose] public section

open Filter
open scoped Topology
open WantedExt.Biology.LogisticHarvestingNonidentifiabilityWanted
open MathlibExt.Biology.Dynamics.Logistic (logistic)

namespace DomainsTest.Biology.LogisticHarvestingNonidentifiability

/-- The harvested and logistic vector fields agree for `λ = 3`, `d = 1`, `K = 10`. -/
example : (3 : ℝ) * 4 * (1 - 4 / 10) - 1 * 4 = 2 * 4 * (1 - 4 / (20 / 3)) :=
  (logistic_harvesting_nonidentifiable 3 1 10 2 2 (20/3) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1 4

/-- The closed form starts at `C₀ = 2`. -/
example : harvestTraj 3 1 10 2 0 = 2 := by
  have h := (logistic_harvesting_nonidentifiable 3 1 10 2 2 (20/3) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)).2.1 0
  rw [h]
  simp only [mul_zero, neg_zero, Real.exp_zero]
  norm_num

/-- The trajectory solves the harvested equation at `t = 0`. -/
example : HasDerivAt (harvestTraj 3 1 10 2) (3 * 2 * (1 - 2 / 10) - 1 * 2) 0 := by
  have hthm := logistic_harvesting_nonidentifiable 3 1 10 2 2 (20/3) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h0 : harvestTraj 3 1 10 2 0 = 2 := by
    have h := hthm.2.1 0
    rw [h]
    simp only [mul_zero, neg_zero, Real.exp_zero]
    norm_num
  have h := hthm.2.2.1 0 le_rfl
  rw [h0] at h
  exact h

/-- Uniqueness: every forward solution with `C 0 = 2` is the trajectory. -/
example {C : ℝ → ℝ} (h0 : C 0 = 2)
    (hC : ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt C (3 * C t * (1 - C t / 10) - 1 * C t)
      (Set.Ici 0) t) :
    ∀ t : ℝ, 0 ≤ t → C t = harvestTraj 3 1 10 2 t :=
  (logistic_harvesting_nonidentifiable 3 1 10 2 2 (20/3) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2.2.2.1 C h0
    hC

/-- `(λ, d, K) = (4, 2, 40/3)` has the same `(Λ, κ) = (2, 20/3)` and trajectory. -/
example : harvestTraj 4 2 (40/3) 2 = harvestTraj 3 1 10 2 :=
  (logistic_harvesting_nonidentifiable 3 1 10 2 2 (20/3) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2.2.2.2.1
    4 2 (40/3) (by norm_num) (by norm_num)

/-- The curve point `μ = 5` has positive parameters and the same trajectory. -/
example : 0 < (5 : ℝ) ∧ 0 < (5 : ℝ) - 2 ∧ 0 < (20/3 : ℝ) * 5 / 2 ∧
    harvestTraj 5 (5 - 2) ((20/3) * 5 / 2) 2 = harvestTraj 3 1 10 2 :=
  (logistic_harvesting_nonidentifiable 3 1 10 2 2 (20/3) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2.2.2.2.2.1
    5 (by norm_num)

/-- Non-identifiability: some distinct positive triple gives the same trajectory. -/
example : ∃ lam' d' K' : ℝ, 0 < lam' ∧ 0 < d' ∧ 0 < K' ∧
    (lam', d', K') ≠ (3, 1, 10) ∧ harvestTraj lam' d' K' 2 = harvestTraj 3 1 10 2 :=
  (logistic_harvesting_nonidentifiable 3 1 10 2 2 (20/3) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2.2.2.2.2.2.1

/-- `(Λ, κ)` is identified by observations at `t = 0, 1, 2`: the trajectory is not
constant since `C 0 = 2 < C 1`. -/
example (Λ' κ' : ℝ) (hΛ' : Λ' ≠ 0) (hκ' : κ' ≠ 0)
    (e0 : logistic Λ' κ' 2 0 = logistic 2 (20/3) 2 0)
    (e1 : logistic Λ' κ' 2 1 = logistic 2 (20/3) 2 1)
    (e2 : logistic Λ' κ' 2 2 = logistic 2 (20/3) 2 2) :
    Λ' = 2 ∧ κ' = 20/3 := by
  have h0 : logistic 2 (20/3) 2 0 = 2 :=
    MathlibExt.Biology.Dynamics.Logistic.logistic_zero 2 (by norm_num)
  have he : (1 : ℝ) < Real.exp (2 * 1) := by
    calc (1 : ℝ) = Real.exp 0 := Real.exp_zero.symm
      _ < Real.exp (2 * 1) := Real.exp_lt_exp.mpr (by norm_num)
  have hden : (0 : ℝ) < 20/3 + 2 * (Real.exp (2*1) - 1) := by
    generalize Real.exp (2*1) = e at he ⊢
    linarith
  have hgt : (2 : ℝ) < logistic 2 (20/3) 2 1 := by
    unfold logistic
    rw [lt_div_iff₀ hden]
    generalize Real.exp (2*1) = e at he ⊢
    linarith
  have h1 : logistic 2 (20/3) 2 1 ≠ 2 := ne_of_gt hgt
  have h01 : logistic 2 (20/3) 2 0 ≠ logistic 2 (20/3) 2 1 := by
    rw [h0]
    exact Ne.symm h1
  exact (logistic_harvesting_nonidentifiable 3 1 10 2 2 (20/3) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)).2.2.2.2.2.2.2.1 Λ' κ' 0 1 2 (by norm_num) (by norm_num) (by norm_num)
    hΛ' hκ' (by norm_num) (by norm_num) (by norm_num) e0 e1 e2 ⟨0, 1, h01⟩

/-- With `λ = 3 > 1 = d`, the trajectory tends to `κ = 20/3`. -/
example : Tendsto (harvestTraj 3 1 10 2) atTop (𝓝 (20/3 : ℝ)) :=
  (logistic_harvesting_nonidentifiable 3 1 10 2 2 (20/3) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2.2.2.2.2.2.2.2.1
    (by norm_num)

/-- With `λ = 1 < 3 = d`, the trajectory tends to `0`. -/
example : Tendsto (harvestTraj 1 3 10 2) atTop (𝓝 0) :=
  (logistic_harvesting_nonidentifiable 1 3 10 2 (-2) (-20) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)).2.2.2.2.2.2.2.2.2 (by norm_num)

end DomainsTest.Biology.LogisticHarvestingNonidentifiability
