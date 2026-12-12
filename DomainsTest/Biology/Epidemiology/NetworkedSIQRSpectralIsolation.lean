/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.NetworkedSIQRSpectralIsolation
public import Mathlib.Analysis.Calculus.TangentCone.Real
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Tactic

/-!
# Tests for the networked SIQR model with isolation controls

* The entries of `M(σ, q | β)` for `A = !![1, 2; 3, 4]`, `σ = (1/2, 1/5)`, rates `ε = 5`,
  `r_a = 7`, `r_s = 11`, `β_a = 2`, `β_s = 3` and isolation rates `q_a = (1, 2)`,
  `q_s = (3, 4)`: `σ` scales the rows of `A`, and the isolation rates add to the diagonals of
  the two diagonal blocks. At these data the matrix is Metzler and entrywise nondecreasing
  in `σ`.
* One explicit solution of the model with a single region and no infection flow (`A = 0`),
  where isolation raises the decay rates: `ε = 2`, `r_a = r_s = r_q = 1`, `q_a = 1`, `q_s = 2`,
  `s = 1/2`, `x_a = e^{-4t}`, `x_s = 2(e^{-3t} - e^{-4t})` and
  `k = e^{-t} - 2e^{-3t} + e^{-4t}`. Leaving the isolation rate out of the asymptomatic decay,
  `x_a = e^{-3t}`, is not a solution. Along that solution the stacked infected state has the
  right derivative `M(s, q | β)` applied to it.
* A solution whose isolation rate jumps from `1` to `2` at `t = 1`, with `x_a = e^{-t}` before
  the jump, continued at the faster rate afterwards, and `k = 1 - x_a`. Its asymptomatic
  proportion has no two-sided derivative at `t = 1`, so only a solution notion with right
  derivatives admits a control that switches.
-/

@[expose] public section

open Real Matrix
open scoped Matrix
open Domains.Biology.Epidemiology.NetworkedSIQRSpectralIsolation

namespace DomainsTest.Biology.Epidemiology.NetworkedSIQRSpectralIsolation

/-! ### The infected-subsystem matrix -/

/-- An asymmetric infection-flow matrix of two regions. -/
abbrev A₄ : Matrix (Fin 2) (Fin 2) ℝ := !![1, 2; 3, 4]

-- `σ` scales the rows of `A`, `ε + r_a + q_a` sits on the asymptomatic diagonal and
-- `r_s + q_s` on the symptomatic one.
theorem infectedMatrix_value :
    infectedMatrix A₄ 5 7 11 2 3 ![1, 2] ![3, 4] ![1/2, 1/5] =
      fromBlocks !![-12, 2; 6/5, -62/5] !![3/2, 3; 9/5, 12/5] !![5, 0; 0, 5]
        !![-14, 0; 0, -15] := by
  ext p q
  rcases p with i | i <;> rcases q with j | j <;> fin_cases i <;> fin_cases j <;>
    simp [infectedMatrix, diagonal_mul] <;> norm_num

-- Scaling the columns of `A` instead would give `3 · 3 · 1/2 = 9/2` at this entry.
example : infectedMatrix A₄ 5 7 11 2 3 ![1, 2] ![3, 4] ![1/2, 1/5] (.inl 1) (.inr 0) ≠ 9 / 2 := by
  rw [infectedMatrix_value]
  norm_num

-- Without the isolation rate the asymptomatic diagonal entry would be `2 · 1/2 · 1 - 12 = -11`.
example : infectedMatrix A₄ 5 7 11 2 3 ![1, 2] ![3, 4] ![1/2, 1/5] (.inl 0) (.inl 0) ≠ -11 := by
  rw [infectedMatrix_value]
  norm_num

-- The matrix is Metzler at these data.
example (p q : Fin 2 ⊕ Fin 2) (hpq : p ≠ q) :
    0 ≤ infectedMatrix A₄ 5 7 11 2 3 ![1, 2] ![3, 4] ![1/2, 1/5] p q :=
  infectedMatrix_offDiag_nonneg (fun i j => by fin_cases i <;> fin_cases j <;> norm_num)
    (by norm_num) (by norm_num) (by norm_num) (fun i => by fin_cases i <;> norm_num) p q hpq

-- Raising the susceptible proportions raises no entry of the matrix.
example (p q : Fin 2 ⊕ Fin 2) :
    infectedMatrix A₄ 5 7 11 2 3 ![1, 2] ![3, 4] ![1/2, 1/5] p q ≤
      infectedMatrix A₄ 5 7 11 2 3 ![1, 2] ![3, 4] ![1, 1] p q :=
  infectedMatrix_le (fun i j => by fin_cases i <;> fin_cases j <;> norm_num) (by norm_num)
    (by norm_num) (fun i => by fin_cases i <;> norm_num) p q

/-! ### A solution with constant isolation rates -/

-- A one-region state is continuous exactly when its single entry is.
theorem continuous_cons {f : ℝ → ℝ} (hf : Continuous f) :
    Continuous (fun t => (![f t] : Fin 1 → ℝ)) :=
  continuous_pi fun i => by fin_cases i; simpa using hf

/-- The susceptible proportion of a single region with no infection flow. -/
noncomputable abbrev s₁ : ℝ → Fin 1 → ℝ := fun _ => ![1/2]

/-- The asymptomatic proportion, decaying at `ε + r_a + q_a = 4`. -/
noncomputable abbrev xa₁ : ℝ → Fin 1 → ℝ := fun t => ![exp (-4 * t)]

/-- The symptomatic proportion, fed at rate `ε = 2` and decaying at `r_s + q_s = 3`. -/
noncomputable abbrev xs₁ : ℝ → Fin 1 → ℝ := fun t => ![2 * (exp (-3 * t) - exp (-4 * t))]

/-- The isolated proportion, fed by both infected classes and recovering at `r_q = 1`. -/
noncomputable abbrev k₁ : ℝ → Fin 1 → ℝ :=
  fun t => ![exp (-t) - 2 * exp (-3 * t) + exp (-4 * t)]

theorem isSolution_one_region :
    IsSolution (0 : Matrix (Fin 1) (Fin 1) ℝ) 2 1 1 1 (fun _ => 1) (fun _ => 1)
      (fun _ => ![1]) (fun _ => ![2]) s₁ xa₁ xs₁ k₁ where
  continuousOn_s := (continuous_cons continuous_const).continuousOn
  continuousOn_xa := (continuous_cons (by fun_prop)).continuousOn
  continuousOn_xs := (continuous_cons (by fun_prop)).continuousOn
  continuousOn_k := (continuous_cons (by fun_prop)).continuousOn
  hasDerivWithinAt_s t _ := by
    refine ((hasDerivAt_const t (![1/2] : Fin 1 → ℝ)).congr_deriv ?_).hasDerivWithinAt
    ext i
    simp
  hasDerivWithinAt_xa t _ := by
    rw [hasDerivWithinAt_pi]
    intro i
    fin_cases i
    refine (((hasDerivAt_id t).const_mul (-4 : ℝ)).exp.congr_deriv ?_).hasDerivWithinAt
    simp
    ring
  hasDerivWithinAt_xs t _ := by
    rw [hasDerivWithinAt_pi]
    intro i
    fin_cases i
    have h3 := ((hasDerivAt_id t).const_mul (-3 : ℝ)).exp
    have h4 := ((hasDerivAt_id t).const_mul (-4 : ℝ)).exp
    refine (((h3.sub h4).const_mul (2 : ℝ)).congr_deriv ?_).hasDerivWithinAt
    simp
    ring
  hasDerivWithinAt_k t _ := by
    rw [hasDerivWithinAt_pi]
    intro i
    fin_cases i
    have h1 := (hasDerivAt_neg t).exp
    have h3 := ((hasDerivAt_id t).const_mul (-3 : ℝ)).exp
    have h4 := ((hasDerivAt_id t).const_mul (-4 : ℝ)).exp
    refine (((h1.sub (h3.const_mul (2 : ℝ))).add h4).congr_deriv ?_).hasDerivWithinAt
    simp
    ring

-- The isolation rate `q_a = 1` belongs to the asymptomatic decay rate, so `e^{-3t}` is no
-- solution: the asymptomatic class must fall at rate `ε + r_a + q_a = 4`.
example : ¬ IsSolution (0 : Matrix (Fin 1) (Fin 1) ℝ) 2 1 1 1 (fun _ => 1) (fun _ => 1)
    (fun _ => ![1]) (fun _ => ![2]) s₁ (fun t => ![exp (-3 * t)]) xs₁ k₁ := by
  intro h
  have hx : HasDerivWithinAt (fun t : ℝ => (![exp (-3 * t)] : Fin 1 → ℝ)) ![-3]
      (Set.Ici 0) 0 := by
    rw [hasDerivWithinAt_pi]
    intro i
    fin_cases i
    simpa using (((hasDerivAt_id (0 : ℝ)).const_mul (-3 : ℝ)).exp).hasDerivWithinAt
  have h2 := congrFun ((uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv _
    (h.hasDerivWithinAt_xa 0 le_rfl) hx) 0
  simp at h2
  norm_num at h2

-- Along the solution the stacked infected state has the right derivative `M(s, q | β)`
-- applied to it.
example (t : ℝ) (ht : 0 ≤ t) :
    HasDerivWithinAt (fun τ => Sum.elim (xa₁ τ) (xs₁ τ))
      (infectedMatrix (0 : Matrix (Fin 1) (Fin 1) ℝ) 2 1 1 1 1 ![1] ![2] (s₁ t) *ᵥ
        Sum.elim (xa₁ t) (xs₁ t)) (Set.Ici t) t :=
  isSolution_one_region.hasDerivWithinAt_infected t ht

/-! ### A solution whose isolation rate switches -/

/-- An isolation rate that jumps from `1` to `2` at `t = 1`. -/
noncomputable def rate₂ : ℝ → ℝ := fun t => if 1 ≤ t then 2 else 1

/-- The asymptomatic proportion under `rate₂`: `e^{-t}` before the jump, continued at the
faster rate from the jump on. -/
noncomputable def decay₂ : ℝ → ℝ :=
  fun t => if 1 ≤ t then exp (-1) * exp (-2 * (t - 1)) else exp (-t)

theorem rate₂_of_one_le {t : ℝ} (ht : 1 ≤ t) : rate₂ t = 2 := by simp [rate₂, ht]

theorem rate₂_of_lt_one {t : ℝ} (ht : t < 1) : rate₂ t = 1 := by simp [rate₂, not_le.2 ht]

theorem decay₂_of_one_le {t : ℝ} (ht : 1 ≤ t) :
    decay₂ t = exp (-1) * exp (-2 * (t - 1)) := by simp [decay₂, ht]

theorem decay₂_of_le_one {t : ℝ} (ht : t ≤ 1) : decay₂ t = exp (-t) := by
  rcases eq_or_lt_of_le ht with h | h
  · subst h
    simp [decay₂]
  · simp [decay₂, not_le.2 h]

theorem continuous_decay₂ : Continuous decay₂ := by
  refine Continuous.if_le (by fun_prop) (by fun_prop) continuous_const continuous_id ?_
  intro x hx
  rw [← hx]
  simp

theorem hasDerivWithinAt_decay₂ (t : ℝ) :
    HasDerivWithinAt decay₂ (-(rate₂ t * decay₂ t)) (Set.Ici t) t := by
  rcases le_or_gt 1 t with ht | ht
  · have hb : HasDerivAt (fun τ : ℝ => exp (-1) * exp (-2 * (τ - 1)))
        (exp (-1) * (exp (-2 * (t - 1)) * (-2 * 1))) t :=
      ((((hasDerivAt_id t).sub_const 1).const_mul (-2 : ℝ)).exp).const_mul (exp (-1))
    refine (hb.hasDerivWithinAt.congr (fun τ hτ => ?_) ?_).congr_deriv ?_
    · exact decay₂_of_one_le (ht.trans hτ)
    · exact decay₂_of_one_le ht
    · rw [rate₂_of_one_le ht, decay₂_of_one_le ht]
      ring
  · have hb : HasDerivAt (fun τ : ℝ => exp (-τ)) (exp (-t) * -1) t :=
      (hasDerivAt_neg t).exp
    refine ((hb.congr_of_eventuallyEq ?_).hasDerivWithinAt).congr_deriv ?_
    · filter_upwards [Iio_mem_nhds ht] with τ hτ
      exact decay₂_of_le_one hτ.le
    · rw [rate₂_of_lt_one ht, decay₂_of_le_one ht.le]
      ring

theorem isSolution_switching :
    IsSolution (0 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 0 0 (fun _ => 1) (fun _ => 1)
      (fun t => ![rate₂ t]) (fun _ => ![0]) s₁ (fun t => ![decay₂ t]) (fun _ => ![0])
      (fun t => ![1 - decay₂ t]) where
  continuousOn_s := (continuous_cons continuous_const).continuousOn
  continuousOn_xa := (continuous_cons continuous_decay₂).continuousOn
  continuousOn_xs := (continuous_cons continuous_const).continuousOn
  continuousOn_k := (continuous_cons (continuous_const.sub continuous_decay₂)).continuousOn
  hasDerivWithinAt_s t _ := by
    refine ((hasDerivAt_const t (![1/2] : Fin 1 → ℝ)).congr_deriv ?_).hasDerivWithinAt
    ext i
    simp
  hasDerivWithinAt_xa t _ := by
    rw [hasDerivWithinAt_pi]
    intro i
    fin_cases i
    refine (hasDerivWithinAt_decay₂ t).congr_deriv ?_
    simp
  hasDerivWithinAt_xs t _ := by
    refine ((hasDerivAt_const t (![0] : Fin 1 → ℝ)).congr_deriv ?_).hasDerivWithinAt
    ext i
    fin_cases i
    simp
  hasDerivWithinAt_k t _ := by
    rw [hasDerivWithinAt_pi]
    intro i
    fin_cases i
    refine ((hasDerivWithinAt_decay₂ t).const_sub (1 : ℝ)).congr_deriv ?_
    simp

-- The asymptomatic proportion of that solution has no two-sided derivative at the jump: its
-- left derivative is `-e^{-1}` and its right derivative `-2 e^{-1}`.
example : ¬ ∃ d : ℝ, HasDerivAt decay₂ d 1 := by
  rintro ⟨d, hd⟩
  have hleft : HasDerivWithinAt decay₂ (exp (-1) * -1) (Set.Iic 1) 1 := by
    have hb : HasDerivAt (fun τ : ℝ => exp (-τ)) (exp (-(1 : ℝ)) * -1) 1 :=
      (hasDerivAt_neg (1 : ℝ)).exp
    exact hb.hasDerivWithinAt.congr (fun τ hτ => decay₂_of_le_one hτ) (decay₂_of_le_one le_rfl)
  have h1 : d = exp (-1) * -1 :=
    (uniqueDiffWithinAt_Iic (1 : ℝ)).eq_deriv _ hd.hasDerivWithinAt hleft
  have h2 : d = -(rate₂ 1 * decay₂ 1) :=
    (uniqueDiffWithinAt_Ici (1 : ℝ)).eq_deriv _ hd.hasDerivWithinAt (hasDerivWithinAt_decay₂ 1)
  rw [h1, rate₂_of_one_le le_rfl, decay₂_of_le_one le_rfl] at h2
  linarith [exp_pos (-1 : ℝ)]

end DomainsTest.Biology.Epidemiology.NetworkedSIQRSpectralIsolation
