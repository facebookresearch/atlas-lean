/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.LSVIUCB
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for LSVI-UCB

One state, two actions `true` and `false`, `λ = 1` and the bonus multiplier `β_k = β`.

* In dimension `1` the features of `true` and `false` are `3/4` and `1/2`, the rewards are `1`
  for `true` and `0` for `false`, the horizon is `2`, and the first episode took `true` at both
  stages.
  - First episode: `Λ = 1`, `w = 0`, and the values are the bonus alone: `3/4` and `1/2` for
    `β = 1` (the cap `2` does not bind), `2` and `2` for `β = 4` (it binds).
  - Second episode: `Λ = 1 + (3/4)² = 25/16`; for `β = 1` the weights are `12/25` at stage `1`
    and `588/625` at stage `0`, with values `24/25`, `16/25` at stage `1` and `816/625`,
    `544/625` at stage `0`, so the greedy action is `true`; for `β = 3` the stage-`1` values
    are `2` (cap binding) and `36/25` (not binding). The ridge objective at the weight
    `12/25` is `16/25`.
  - With the reward `-1` for `true` and `β = 0`, the stage-`1` value of `true` is `-9/25`: the
    cap does not make the values nonnegative.
* In dimension `2`, after one episode with the feature `(3/4, 0)` and reward `1` (horizon `1`),
  the features `(3/4, 0)` of `true` and `(0, 1)` of `false` have the values `9/25` and `0` for
  `β = 0` but `24/25` and `1` for `β = 1`: the bonus turns the greedy action from `true` to the
  unexplored direction `false`.
* The features `1` and `-1` give first-episode values that are not linear in the features.
* For `d = 1`, two actions and horizon `2`, the program performs `73` operations in one episode
  and `172` in two.
-/

@[expose] public section

set_option autoImplicit false

open Matrix Finset
open scoped InnerProductSpace

namespace Cslib.MachineLearning.LSVIUCBTests

open Cslib.MachineLearning.LSVIUCB Cslib.MachineLearning.LeastSquares
  Cslib.MachineLearning.RecursiveLeastSquares

theorem sqrt_four : √(4 : ℝ) = 2 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

theorem sqrt_nine : √(9 : ℝ) = 3 := by
  rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

theorem sqrt_sixteen : √(16 : ℝ) = 4 := by
  rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

theorem sqrt_twentyfive : √(25 : ℝ) = 5 := by
  rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

-- The supremum of two real numbers indexed by `Bool`.
theorem ciSup_bool (f : Bool → ℝ) : ⨆ b, f b = max (f true) (f false) :=
  le_antisymm (ciSup_le fun b => by cases b <;> simp)
    (max_le (le_ciSup (Finite.bddAbove_range f) true) (le_ciSup (Finite.bddAbove_range f) false))

/-! ### Dimension one -/

-- Features `3/4` for `true` and `1/2` for `false`.
noncomputable def φ₁ : Unit × Bool → EuclideanSpace ℝ (Fin 1) :=
  fun z => WithLp.toLp 2 ![if z.2 then 3 / 4 else 1 / 2]

-- Rewards `1` for `true` and `0` for `false`, at both stages.
noncomputable def r₁ : Fin 2 → Unit × Bool → ℝ := fun _ z => if z.2 then 1 else 0

-- The first episode took `true` at every stage.
def ω₁ : ℕ → ℕ → Unit × Bool := fun _ _ => ((), true)

theorem gram₁_zero (h : ℕ) : gramMatrix φ₁ 1 ω₁ 0 h = 1 := by
  simp [gramMatrix]

theorem weight₁_zero (h : Fin 2) : weight φ₁ r₁ 1 (fun _ => 1) ω₁ 0 h = 0 :=
  ((sweep_spec φ₁ r₁ 1 (fun _ => 1) ω₁).1 h).2

-- First episode, `β = 1`: the values `3/4` and `1/2` are the bonus alone; the cap does not bind.
theorem qValue₁_zero (h : Fin 2) (b : Bool) :
    qValue φ₁ r₁ 1 (fun _ => 1) ω₁ 0 h ((), b) = if b then 3 / 4 else 1 / 2 := by
  rw [qValue_eq, weight₁_zero, gram₁_zero, inv_one, one_mulVec, zero_dotProduct, zero_add]
  cases b <;> simp [φ₁, dotProduct] <;>
    norm_num [sqrt_four, sqrt_nine, sqrt_sixteen, sqrt_twentyfive]

-- First episode, `β = 4`: the cap `2` binds for both actions.
theorem qValue₁_zero_cap (h : Fin 2) (b : Bool) :
    qValue φ₁ r₁ 1 (fun _ => 4) ω₁ 0 h ((), b) = 2 := by
  rw [qValue_eq, ((sweep_spec φ₁ r₁ 1 (fun _ => 4) ω₁).1 h).2, gram₁_zero, inv_one, one_mulVec,
    zero_dotProduct, zero_add]
  cases b <;> simp [φ₁, dotProduct] <;>
    norm_num [sqrt_four, sqrt_nine, sqrt_sixteen, sqrt_twentyfive]

theorem gram₁_one (h : ℕ) : gramMatrix φ₁ 1 ω₁ 1 h = (25 / 16 : ℝ) • 1 := by
  ext i j
  fin_cases i; fin_cases j
  simp [gramMatrix, ω₁, φ₁]
  norm_num

theorem gram₁_one_inv (h : ℕ) : (gramMatrix φ₁ 1 ω₁ 1 h)⁻¹ = (16 / 25 : ℝ) • 1 := by
  rw [gram₁_one]
  apply inv_eq_right_inv
  rw [smul_mul_smul_comm, Matrix.one_mul]
  norm_num

-- The bonus terms of the second episode: `(φᵀ Λ⁻¹ φ)^{1/2}` is `3/5` for `true` and `2/5` for
-- `false`.
theorem sqrt₁ (b : Bool) : √((φ₁ ((), b)).ofLp ⬝ᵥ
    (((16 / 25 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) *ᵥ (φ₁ ((), b)).ofLp)) =
      if b then 3 / 5 else 2 / 5 := by
  have hq : (φ₁ ((), b)).ofLp ⬝ᵥ (((16 / 25 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) *ᵥ
      (φ₁ ((), b)).ofLp) = (if b then 3 / 5 else 2 / 5) ^ 2 := by
    cases b <;> simp [φ₁, dotProduct, smul_mulVec, one_mulVec] <;> norm_num
  rw [hq, Real.sqrt_sq (by cases b <;> norm_num)]

-- Second episode, stage `1`, for any `β`: the weight `12/25` and the values
-- `min (9/25 + 3β/5, 2)` and `min (6/25 + 2β/5, 2)`.
theorem weight₁_one_one (β : ℕ → ℝ) : weight φ₁ r₁ 1 β ω₁ 1 ⟨1, by norm_num⟩ = ![12 / 25] := by
  rw [weight, gram₁_one_inv, sum_range_one]
  have ht : target φ₁ r₁ 1 β ω₁ 1 ⟨1, by norm_num⟩ 0 = 1 := by
    simp [target, qValue_of_le, r₁, ω₁]
  rw [ht]
  ext i
  fin_cases i
  simp [φ₁, ω₁, mulVec, dotProduct]
  norm_num

theorem qValue₁_one_one (β : ℝ) (b : Bool) :
    qValue φ₁ r₁ 1 (fun _ => β) ω₁ 1 1 ((), b) =
      if b then min (9 / 25 + 3 / 5 * β) 2 else min (6 / 25 + 2 / 5 * β) 2 := by
  rw [qValue_of_lt φ₁ r₁ 1 _ ω₁ (by norm_num), weight₁_one_one, gram₁_one_inv, sqrt₁]
  cases b <;> simp [φ₁, dotProduct] <;> ring_nf

-- `β = 1`: the stage-`1` values `24/25` and `16/25`, below the cap.
theorem qValue₁_one_one_beta_one (b : Bool) :
    qValue φ₁ r₁ 1 (fun _ => 1) ω₁ 1 1 ((), b) = if b then 24 / 25 else 16 / 25 := by
  rw [qValue₁_one_one]
  cases b <;> norm_num

-- `β = 3`: the cap binds for `true` and not for `false`.
theorem qValue₁_one_one_beta_three :
    qValue φ₁ r₁ 1 (fun _ => 3) ω₁ 1 1 ((), true) = 2 ∧
      qValue φ₁ r₁ 1 (fun _ => 3) ω₁ 1 1 ((), false) = 36 / 25 := by
  rw [qValue₁_one_one, qValue₁_one_one]
  norm_num

-- Second episode, stage `0`, `β = 1`: the target `1 + 24/25`, the weight `588/625` and the values
-- `816/625` and `544/625`.
theorem weight₁_one_zero : weight φ₁ r₁ 1 (fun _ => 1) ω₁ 1 ⟨0, by norm_num⟩ = ![588 / 625] := by
  rw [weight, gram₁_one_inv, sum_range_one]
  have ht : target φ₁ r₁ 1 (fun _ => 1) ω₁ 1 ⟨0, by norm_num⟩ 0 = 49 / 25 := by
    simp only [target, zero_add, ω₁]
    rw [ciSup_bool, qValue₁_one_one_beta_one, qValue₁_one_one_beta_one]
    norm_num [r₁]
  rw [ht]
  ext i
  fin_cases i
  simp [φ₁, ω₁, mulVec, dotProduct]
  norm_num

theorem qValue₁_one_zero (b : Bool) :
    qValue φ₁ r₁ 1 (fun _ => 1) ω₁ 1 0 ((), b) = if b then 816 / 625 else 544 / 625 := by
  rw [qValue_of_lt φ₁ r₁ 1 _ ω₁ (by norm_num), weight₁_one_zero, gram₁_one_inv, sqrt₁]
  cases b <;> simp [φ₁, dotProduct] <;> norm_num

-- The greedy action at stage `0` of the second episode is `true`.
theorem greedy₁ : greedy (fun b => qValue φ₁ r₁ 1 (fun _ => 1) ω₁ 1 0 ((), b)) = true := by
  by_contra hne
  have h := le_greedy (fun b => qValue φ₁ r₁ 1 (fun _ => 1) ω₁ 1 0 ((), b)) true
  rw [Bool.eq_false_iff.2 hne, qValue₁_one_zero, qValue₁_one_zero] at h
  norm_num at h

-- The ridge objective of stage `1` at the weight `12/25` is `(1 - 9/25)² + (12/25)² = 16/25`.
theorem ridge₁ : ridge (designMatrix (fun τ => (φ₁ (ω₁ τ 1)).ofLp) 1)
    (fun τ : Fin 1 => target φ₁ r₁ 1 (fun _ => 1) ω₁ 1 1 τ) 1 ![12 / 25] = 16 / 25 := by
  rw [ridge_eq_sum]
  simp [target, qValue_of_le, r₁, ω₁, φ₁, dotProduct]
  norm_num

-- With the reward `-1` for `true` and `β = 0`, the stage-`1` value of `true` is `-9/25`.
-- Rewards `-1` for `true` and `0` for `false`, at both stages.
noncomputable def r₁' : Fin 2 → Unit × Bool → ℝ := fun _ z => if z.2 then -1 else 0

theorem qValue₁_negative : qValue φ₁ r₁' 1 (fun _ => 0) ω₁ 1 1 ((), true) = -9 / 25 := by
  have hw : weight φ₁ r₁' 1 (fun _ => 0) ω₁ 1 ⟨1, by norm_num⟩ = ![-12 / 25] := by
    rw [weight, gram₁_one_inv, sum_range_one]
    have ht : target φ₁ r₁' 1 (fun _ => 0) ω₁ 1 ⟨1, by norm_num⟩ 0 = -1 := by
      simp [target, qValue_of_le, ω₁, r₁']
    rw [ht]
    ext i
    fin_cases i
    simp [φ₁, ω₁, mulVec, dotProduct]
    norm_num
  rw [qValue_of_lt φ₁ r₁' 1 _ ω₁ (by norm_num), hw, gram₁_one_inv]
  simp [φ₁, dotProduct]
  norm_num

/-! ### Dimension two: the bonus explores -/

-- Features `(3/4, 0)` for `true` and `(0, 1)` for `false`.
noncomputable def φ₂ : Unit × Bool → EuclideanSpace ℝ (Fin 2) :=
  fun z => WithLp.toLp 2 (if z.2 then ![3 / 4, 0] else ![0, 1])

-- The reward `1` for every pair, horizon `1`.
noncomputable def r₂ : Fin 1 → Unit × Bool → ℝ := fun _ _ => 1

theorem gram₂_one_inv (h : ℕ) : (gramMatrix φ₂ 1 ω₁ 1 h)⁻¹ = !![16 / 25, 0; 0, 1] := by
  apply inv_eq_right_inv
  ext i j
  fin_cases i <;> fin_cases j <;> simp [gramMatrix, ω₁, φ₂, Matrix.mul_apply, Fin.sum_univ_two]
  norm_num

-- The bonus terms: `(φᵀ Λ⁻¹ φ)^{1/2}` is `3/5` for `true` and `1` for `false`.
theorem sqrt₂ (b : Bool) :
    √((φ₂ ((), b)).ofLp ⬝ᵥ ((gramMatrix φ₂ 1 ω₁ 1 0)⁻¹ *ᵥ (φ₂ ((), b)).ofLp)) =
      if b then 3 / 5 else 1 := by
  have hq : (φ₂ ((), b)).ofLp ⬝ᵥ ((gramMatrix φ₂ 1 ω₁ 1 0)⁻¹ *ᵥ (φ₂ ((), b)).ofLp) =
      (if b then 3 / 5 else 1) ^ 2 := by
    rw [gram₂_one_inv]
    cases b <;> simp [φ₂, dotProduct, mulVec, Fin.sum_univ_two]
    norm_num
  rw [hq, Real.sqrt_sq (by cases b <;> norm_num)]

theorem qValue₂ (β : ℝ) (b : Bool) :
    qValue φ₂ r₂ 1 (fun _ => β) ω₁ 1 0 ((), b) =
      if b then min (9 / 25 + 3 / 5 * β) 1 else min β 1 := by
  have hw : weight φ₂ r₂ 1 (fun _ => β) ω₁ 1 ⟨0, by norm_num⟩ = ![12 / 25, 0] := by
    rw [weight, gram₂_one_inv, sum_range_one]
    have ht : target φ₂ r₂ 1 (fun _ => β) ω₁ 1 ⟨0, by norm_num⟩ 0 = 1 := by
      simp [target, qValue_of_le, r₂]
    rw [ht]
    ext i
    fin_cases i <;> simp [φ₂, ω₁, mulVec, dotProduct, Fin.sum_univ_two]
    norm_num
  rw [qValue_of_lt φ₂ r₂ 1 _ ω₁ (by norm_num), hw, sqrt₂]
  cases b
  · simp [φ₂, dotProduct, Fin.sum_univ_two]
  · simp [φ₂, dotProduct, Fin.sum_univ_two]
    ring_nf

-- Without the bonus the greedy action is `true` (`9/25 > 0`); with `β = 1` it is `false`
-- (`1 > 24/25`).
theorem greedy₂ :
    greedy (fun b => qValue φ₂ r₂ 1 (fun _ => 0) ω₁ 1 0 ((), b)) = true ∧
      greedy (fun b => qValue φ₂ r₂ 1 (fun _ => 1) ω₁ 1 0 ((), b)) = false := by
  constructor
  · by_contra hne
    have h := le_greedy (fun b => qValue φ₂ r₂ 1 (fun _ => 0) ω₁ 1 0 ((), b)) true
    rw [Bool.eq_false_iff.2 hne, qValue₂, qValue₂] at h
    norm_num at h
  · by_contra hne
    have h := le_greedy (fun b => qValue φ₂ r₂ 1 (fun _ => 1) ω₁ 1 0 ((), b)) false
    rw [Bool.not_eq_false] at hne
    rw [hne, qValue₂, qValue₂] at h
    norm_num at h

/-! ### Values that are not linear in the features -/

theorem not_linear :
    ¬ ∃ θ : EuclideanSpace ℝ (Fin 1), ∀ z,
      qValue (fun z : Unit × Bool => WithLp.toLp 2 ![if z.2 then (1 : ℝ) else -1]) r₁ 1
        (fun _ => 1) ω₁ 0 0 z = ⟪WithLp.toLp 2 ![if z.2 then (1 : ℝ) else -1], θ⟫_ℝ := by
  refine (sweep_spec _ r₁ 1 (fun _ => 1) ω₁).2.2.1 one_pos one_pos 0 ((), true) ((), false)
    ?_ ?_
  · intro h
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 1) => v 0) h
    simp at this
  · ext i
    fin_cases i
    simp

/-! ### Operation counts -/

-- For `d = 1`, two actions and horizon `2`, a step of the first episode costs `36`; the steps of
-- the second episode cost `60` (stage `0`) and `39` (stage `1`).
theorem stepCost_values :
    stepCost 1 2 2 0 0 = 36 ∧ stepCost 1 2 2 0 1 = 36 ∧ stepCost 1 2 2 1 0 = 60 ∧
      stepCost 1 2 2 1 1 = 39 := by
  decide

theorem runT_time_values :
    (runT φ₁ r₁ 1 (fun _ => 1) ω₁ 1).time = 73 ∧ (runT φ₁ r₁ 1 (fun _ => 1) ω₁ 2).time = 172 := by
  rw [(runT_spec φ₁ r₁ 1 (fun _ => 1) ω₁ 1).1, (runT_spec φ₁ r₁ 1 (fun _ => 1) ω₁ 2).1]
  decide

-- The program chooses `true` at stage `0` of the second episode, as LSVI-UCB does.
theorem runT_action : (runT φ₁ r₁ 1 (fun _ => 1) ω₁ 2).ret.2 1 0 = true := by
  rw [((runT_spec φ₁ r₁ 1 (fun _ => 1) ω₁ 2).2.2.2.1 one_pos).2.1 1 (by norm_num) 0 (by norm_num)]
  exact greedy₁

end Cslib.MachineLearning.LSVIUCBTests
