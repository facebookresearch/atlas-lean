/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.ODE.DiscreteDelay
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! Tests for delay differential equations with discrete delays: the first two steps of the
method of steps for `y'(t) = -y(t - 1)` with history `1`, the exponential solution of
`y' = -y` (a vanishing delay), the sign lemma, the exponential bounds for a concrete
quasi-periodic function, and the characteristic equation determining the exponent of a
quasi-periodic solution, with and without a delay. -/

open Set Real

namespace MathlibExtTest.Analysis.ODE.DiscreteDelay

open MathlibExt.Analysis.ODE.DiscreteDelay

/-- The right-hand side of `y'(t) = -y(t - 1)`, with one delay. -/
def negDelayed : ℝ → ℝ → (Unit → ℝ) → ℝ := fun _ _ w => -w ()

theorem lipschitzWith_negDelayed (t : ℝ) :
    LipschitzWith 1 fun q : ℝ × (Unit → ℝ) => negDelayed t q.1 q.2 := by
  refine LipschitzWith.of_dist_le_mul fun q₁ q₂ => ?_
  simp only [negDelayed, NNReal.coe_one, one_mul, dist_neg_neg]
  exact (dist_le_pi_dist q₁.2 q₂.2 ()).trans (le_max_right _ _)

theorem continuous_negDelayed :
    Continuous fun q : ℝ × ℝ × (Unit → ℝ) => negDelayed q.1 q.2.1 q.2.2 := by
  simp only [negDelayed]
  fun_prop

/-- A solution exists for the history `1` on `[-1, 0]`. -/
theorem exists_negDelayed :
    ∃ y, IsDelaySolution negDelayed (fun _ => 1) 1 (fun _ => 1) y :=
  (exists_isDelaySolution zero_le_one (fun _ => ⟨zero_le_one, le_rfl⟩) continuous_negDelayed
    lipschitzWith_negDelayed continuousOn_const).imp fun _ h => h.2

-- On a step where `y` has right derivative `g`, with `g` the derivative of `G`, `y - G` is
-- constant.
theorem eq_of_hasDerivWithinAt {y G g : ℝ → ℝ} {a b : ℝ} (hy : ContinuousOn y (Icc a b))
    (hG : ∀ t, HasDerivAt G (g t) t)
    (hd : ∀ t ∈ Ico a b, HasDerivWithinAt y (g t) (Ici t) t) {t : ℝ} (ht : t ∈ Icc a b) :
    y t = y a + (G t - G a) := by
  have hc : ContinuousOn (fun s => y s - G s) (Icc a b) :=
    hy.sub (continuous_iff_continuousAt.2 fun s => (hG s).continuousAt).continuousOn
  have h := constant_of_has_deriv_right_zero hc (fun s hs => by
    have := (hd s hs).sub (hG s).hasDerivWithinAt
    rwa [sub_self] at this) t ht
  linarith

/-- **The first step.** Every solution with history `1` is `1 - t` on `[0, 1]`. -/
theorem negDelayed_first_step {y : ℝ → ℝ}
    (hy : IsDelaySolution negDelayed (fun _ => 1) 1 (fun _ => 1) y) {t : ℝ} (ht : t ∈ Icc 0 1) :
    y t = 1 - t := by
  have h0 : y 0 = 1 := hy.eqOn_history ⟨by norm_num, le_rfl⟩
  have := eq_of_hasDerivWithinAt (G := fun s => -s) (g := fun _ => -1)
    (hy.continuousOn.mono fun s hs => mem_Ici.2 (by linarith [hs.1]))
    (fun s => hasDerivAt_neg s)
    (fun s hs => by
      have := hy.hasDerivWithinAt s hs.1
      rwa [negDelayed, hy.eqOn_history ⟨by linarith [hs.1], by linarith [hs.2]⟩] at this) ht
  rw [this, h0]
  ring

/-- **The second step.** Every solution with history `1` is `t² / 2 - 2 t + 3 / 2` on `[1, 2]`;
in particular `y(2) = -1/2`. -/
theorem negDelayed_second_step {y : ℝ → ℝ}
    (hy : IsDelaySolution negDelayed (fun _ => 1) 1 (fun _ => 1) y) {t : ℝ} (ht : t ∈ Icc 1 2) :
    y t = t ^ 2 / 2 - 2 * t + 3 / 2 := by
  have h1 : y 1 = 0 := by rw [negDelayed_first_step hy ⟨zero_le_one, le_rfl⟩]; ring
  have := eq_of_hasDerivWithinAt (G := fun s => s ^ 2 / 2 - 2 * s) (g := fun s => s - 2)
    (hy.continuousOn.mono fun s hs => mem_Ici.2 (by linarith [hs.1]))
    (fun s => (((hasDerivAt_pow 2 s).div_const 2).sub ((hasDerivAt_id' s).const_mul 2)).congr_deriv
      (by norm_num))
    (fun s hs => by
      have := hy.hasDerivWithinAt s (by linarith [hs.1])
      rw [negDelayed, negDelayed_first_step hy ⟨by linarith [hs.1], by linarith [hs.2]⟩]
        at this
      convert this using 1
      ring) ht
  rw [this, h1]
  ring

example {y : ℝ → ℝ} (hy : IsDelaySolution negDelayed (fun _ => 1) 1 (fun _ => 1) y) :
    y 2 = -1 / 2 := by
  rw [negDelayed_second_step hy ⟨by norm_num, le_rfl⟩]
  norm_num

/-- With a vanishing delay the equation `y'(t) = -y(t - 0)` is the ordinary equation `y' = -y`;
`e^{-t}` solves it with history `1` on `[0, 0]`, and is its only solution. -/
theorem isDelaySolution_exp :
    IsDelaySolution negDelayed (fun _ => 0) 0 (fun _ => 1) fun t => exp (-t) where
  eqOn_history t ht := by
    have : t = 0 := le_antisymm ht.2 (by simpa using ht.1)
    simp [this]
  continuousOn := by fun_prop
  hasDerivWithinAt t _ := by
    simpa [negDelayed] using ((hasDerivAt_neg t).exp).hasDerivWithinAt

example {y : ℝ → ℝ} (hy : IsDelaySolution negDelayed (fun _ => 0) 0 (fun _ => 1) y) {t : ℝ}
    (ht : 0 ≤ t) : y t = exp (-t) :=
  hy.eqOn le_rfl (fun _ => ⟨le_rfl, le_rfl⟩) lipschitzWith_negDelayed isDelaySolution_exp
    (mem_Ici.2 (by linarith))

/-- The sign lemma for `u = 1 - e^{-t}`, which has `u' = -u + 1`. -/
example {t : ℝ} (ht : 0 ≤ t) : 0 ≤ 1 - exp (-t) := by
  refine nonneg_of_hasDerivWithinAt_eq_mul_add (u := fun s => 1 - exp (-s)) (c := fun _ => -1)
    (A := fun _ => 1) continuous_const (by fun_prop) (fun s _ => ?_) (fun _ _ => zero_le_one)
    (by simp) t ⟨ht, le_rfl⟩
  convert ((hasDerivAt_neg s).exp.const_sub 1).hasDerivWithinAt using 1
  ring

/-- The exponential bounds for `p(t) = (2 + sin (2 π t)) e^{t}`, with period `1`. -/
example : ∃ m M, 0 < m ∧ ∀ t, 0 ≤ t →
    m * exp (1 * t) ≤ (2 + sin (2 * π * t)) * exp t ∧
      (2 + sin (2 * π * t)) * exp t ≤ M * exp (1 * t) := by
  refine exists_mul_exp_le_of_add_period one_pos
    ((continuous_const.add (continuous_sin.comp (continuous_const.mul continuous_id))).mul
      continuous_exp).continuousOn (fun s _ => ?_) (fun s _ => ?_)
  · have h1 : 0 < 2 + sin (2 * π * s) := by linarith [neg_one_le_sin (2 * π * s)]
    exact mul_pos h1 (exp_pos s)
  · have hsin : sin (2 * π * (s + 1)) = sin (2 * π * s) := by
      rw [show 2 * π * (s + 1) = 2 * π * s + 2 * π by ring, sin_add_two_pi]
    rw [hsin, exp_add, one_mul]
    ring

/-- **The exponent is determined.** A nowhere-zero solution of `p'(t) = -p(t) + 2 p(t - 0)` with
`p(s + 1) = e^γ p(s)` has `γ = 1` (as `p(t) = e^t` does). -/
example {p : ℝ → ℝ} {γ : ℝ} (hp : ContinuousOn p (Ici 0)) (hne : ∀ s, 0 ≤ s → p s ≠ 0)
    (hper : ∀ s, 0 ≤ s → p (s + 1) = exp (γ * 1) * p s)
    (hd : ∀ t, 0 ≤ t → HasDerivWithinAt p (-p t + 2 * p (t - 0)) (Ici t) t) : γ = 1 := by
  have h := add_one_eq_mul_exp_of_add_period one_pos le_rfl hp hne hper hd
  simp only [mul_zero, neg_zero, exp_zero, mul_one] at h
  linarith

/-- **With a positive delay.** A nowhere-zero solution of `p'(t) = -p(t) + p(t - 1)` with
`p(s + 1) = e^γ p(s)` has `γ = 0`, the only real root of `γ + 1 = e^{-γ}` (as a nonzero constant
does). -/
example {p : ℝ → ℝ} {γ : ℝ} (hp : ContinuousOn p (Ici 0)) (hne : ∀ s, 0 ≤ s → p s ≠ 0)
    (hper : ∀ s, 0 ≤ s → p (s + 1) = exp (γ * 1) * p s)
    (hd : ∀ t, 1 ≤ t → HasDerivWithinAt p (-p t + 1 * p (t - 1)) (Ici t) t) : γ = 0 := by
  have h := add_one_eq_mul_exp_of_add_period one_pos zero_le_one hp hne hper hd
  rw [one_mul, mul_one] at h
  rcases lt_trichotomy γ 0 with hγ | hγ | hγ
  · have : 1 < exp (-γ) := Real.one_lt_exp_iff.2 (by linarith)
    linarith
  · exact hγ
  · have : exp (-γ) < 1 := Real.exp_lt_one_iff.2 (by linarith)
    linarith

/-- The hypotheses of the previous example hold for the constant `1`. -/
example : ContinuousOn (fun _ : ℝ => (1 : ℝ)) (Ici 0) ∧
    (∀ s : ℝ, 0 ≤ s → (fun _ : ℝ => (1 : ℝ)) (s + 1) = exp (0 * 1) * (fun _ : ℝ => (1 : ℝ)) s) ∧
    ∀ t : ℝ, 1 ≤ t → HasDerivWithinAt (fun _ : ℝ => (1 : ℝ)) (-1 + 1 * 1) (Ici t) t :=
  ⟨continuousOn_const, fun _ _ => by simp, fun t _ => by
    simpa using hasDerivWithinAt_const t (Ici t) (1 : ℝ)⟩

end MathlibExtTest.Analysis.ODE.DiscreteDelay
