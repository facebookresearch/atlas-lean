/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.ProductMomentWeibullTail
import Mathlib.Tactic.NormNum

open MathlibExt.Complexity Finset
open scoped BigOperators

example {I : Type*} [Fintype I] (p y : I → ℝ) (hp : ∀ i, 0 ≤ p i) (hy : ∀ i, 0 ≤ y i)
    (mom : ∀ q : ℝ, 2 ≤ q → (∑ i,p i*(y i)^q) ≤ (q-1)^q) :
    (∑ i,p i*(if 1≤y i then 1 else 0)) ≤ (2:ℝ)^2 := by
  have z := product_moment_weibull_tail p y hp hy 2 1 1 (by norm_num) (by norm_num)
    (by norm_num) (fun q hq => by simpa using mom q hq)
  obtain ⟨h,_,_,e⟩ := z
  have a : (1:ℝ)*(1:ℝ)^(2/(2:ℝ))/Real.exp 1≤2 := by
    simp only [Real.one_rpow,one_mul]; apply (div_le_iff₀ (Real.exp_pos _)).mpr
    linarith [Real.add_one_le_exp (1:ℝ)]
  exact h.trans_eq (by simpa using e a)

/-! With `k = 4` and `λ = 2` the prefactor is `λ^k = 16`. A zero weight makes the moment
hypothesis trivial, so the theorem's formulas for the optimized envelope can be read off. -/

private theorem mom0 (k lam : ℝ) (hl : 0 < lam) : ∀ q : ℝ, 2 ≤ q →
    (∑ _i : Unit, (0:ℝ)*(0:ℝ)^q) ≤ lam^k*((q-1)/lam)^(k*q/2) := by
  intro q hq; simp only [zero_mul, sum_const_zero]
  exact mul_nonneg (Real.rpow_nonneg hl.le _) (Real.rpow_nonneg (div_nonneg (by linarith) hl.le) _)

private theorem two_rpow_four : (2:ℝ)^(4:ℝ) = 16 := by
  rw [show (4:ℝ) = ((4:ℕ):ℝ) by norm_num, Real.rpow_natCast]; norm_num

/-- At the switch `u = 2` (threshold `t = e²`) both branch formulas apply and give
`16 exp(-4)`; the order `q = 3` gives a value at least as large. -/
example :
    let G := fun q : ℝ => (2:ℝ)^(4:ℝ)*Real.exp (4/2*(q*Real.log (q/2)-q))
    G (max 2 2) = 16*Real.exp (-4) ∧ G (max 2 2) = 16*(2/(Real.exp 1*2))^(4:ℝ) ∧
      G (max 2 2) ≤ G 3 := by
  intro G; simp only [G]
  have hu : (2:ℝ)*(Real.exp 2)^(2/(4:ℝ))/Real.exp 1 = 2 := by
    rw [← Real.exp_mul]; norm_num
  have h := product_moment_weibull_tail (fun _ : Unit => (0:ℝ)) (fun _ => 0) (by simp) (by simp)
    4 2 (Real.exp 2) (by norm_num) (by norm_num) (Real.exp_pos 2) (mom0 4 2 (by norm_num))
  dsimp only at h; rw [hu] at h
  obtain ⟨-, hmin, hw, he⟩ := h
  refine ⟨?_, ?_, hmin 3 (by norm_num)⟩
  · rw [hw le_rfl, two_rpow_four]; norm_num
  · rw [he le_rfl, two_rpow_four]

/-- Above the switch, at `u = 3` (threshold `t = (3e/2)²`), the Weibull branch gives
`16 exp(-6)`, the minimum over all orders `q ≥ 2`; the order `q = 2` gives at least as much. -/
example :
    let G := fun q : ℝ => (2:ℝ)^(4:ℝ)*Real.exp (4/2*(q*Real.log (q/3)-q))
    G (max 2 3) = 16*Real.exp (-6) ∧ G (max 2 3) ≤ G 2 := by
  intro G; simp only [G]
  have hu : (2:ℝ)*((3*Real.exp 1/2)^2)^(2/(4:ℝ))/Real.exp 1 = 3 := by
    rw [show (2:ℝ)/4 = 1/2 by norm_num, ← Real.sqrt_eq_rpow, Real.sqrt_sq (by positivity)]
    field_simp
  have h := product_moment_weibull_tail (fun _ : Unit => (0:ℝ)) (fun _ => 0) (by simp) (by simp)
    4 2 ((3*Real.exp 1/2)^2) (by norm_num) (by norm_num) (by positivity) (mom0 4 2 (by norm_num))
  dsimp only at h; rw [hu] at h
  obtain ⟨-, hmin, hw, -⟩ := h
  refine ⟨?_, hmin 2 le_rfl⟩
  rw [hw (by norm_num), two_rpow_four]; norm_num
