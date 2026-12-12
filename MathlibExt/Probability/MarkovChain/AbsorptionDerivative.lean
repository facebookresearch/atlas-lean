/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.MarkovChain.AbsorptionProbability
public import Mathlib.Analysis.Calculus.Deriv.Basic
import MathlibExt.Analysis.Matrix.DeterminantDerivative
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.Linarith

/-!
# Absorption probabilities depend differentiably on the transition probabilities

Let `t ↦ P t` be a family of stochastic matrices on a finite state space `X`, `B` a set of
states that absorb under every `P t`, `z ∈ B`, and `h_t(x) = limUnder atTop fun n => (P t)ⁿ(x, z)`
the probability that the chain with transition matrix `P t` started at `x` is absorbed at `z`.
When every state outside `B` reaches `B`, `h_t` is the unique solution of the first-step equations
outside `B` with boundary values `1` at `z` and `0` on the rest of `B`
(`Matrix.limUnder_pow_apply_eq_of_harmonic`), so it is the solution of a nonsingular linear system
whose coefficients are entries of `P t`. By the adjugate formula for the inverse, if the entries
of `P t` are
differentiable at `t₀` and the hypotheses hold for every `t` near `t₀`, then `t ↦ h_t(x)` is
differentiable at `t₀`, and differentiating the first-step equations shows that the derivatives
`h'(x)` vanish on `B` and solve `h'(x) = ∑_y P'(x, y) h_{t₀}(y) + ∑_y P_{t₀}(x, y) h'(y)` outside
`B`, where `P'` is the derivative of `P` at `t₀`.

## Main results

* `Matrix.hasDerivAt_limUnder_pow_apply`: the differentiability of absorption probabilities and
  the equations their derivatives solve.

## References

* D. A. Levin, Y. Peres and E. L. Wilmer, *Markov Chains and Mixing Times*, 2nd ed., American
  Mathematical Society (2017), Section 9.2 (absorption probabilities and the first-step
  equations).
-/

@[expose] public section

open Finset Filter Topology

namespace Matrix

variable {X : Type*} [Fintype X] [DecidableEq X]

-- The matrix of the absorption equations: the identity on the rows of `B`, and `I - P` restricted
-- to the columns outside `B` on the other rows.
noncomputable def absorptionSystem (B : Set X) [DecidablePred (· ∈ B)] (P : Matrix X X ℝ) :
    Matrix X X ℝ := fun x y =>
  if x ∈ B then (if x = y then 1 else 0)
  else (if x = y then 1 else 0) - (if y ∈ B then 0 else P x y)

-- The absorption system applied to a vector that vanishes on `B`.
theorem absorptionSystem_mulVec (B : Set X) [DecidablePred (· ∈ B)] (P : Matrix X X ℝ)
    {v : X → ℝ} (hv : ∀ b ∈ B, v b = 0) (x : X) :
    (absorptionSystem B P *ᵥ v) x = if x ∈ B then v x else v x - ∑ y, P x y * v y := by
  have hsum : ∑ y, (if y ∈ B then 0 else P x y * v y) = ∑ y, P x y * v y :=
    sum_congr rfl fun y _ => by
      by_cases hy : y ∈ B
      · simp [hy, hv y hy]
      · simp [hy]
  by_cases hx : x ∈ B
  · simp [mulVec, dotProduct, absorptionSystem, hx]
  · simp [mulVec, dotProduct, absorptionSystem, hx, sub_mul, sum_sub_distrib, ite_mul, hsum]

-- Under the reachability hypothesis the absorption system is nonsingular.
theorem det_absorptionSystem_ne_zero {P : Matrix X X ℝ} (hP : P ∈ rowStochastic ℝ X)
    {B : Set X} [DecidablePred (· ∈ B)] (hB : ∀ x ∉ B, ∃ n, ∃ b ∈ B, 0 < (P ^ n) x b) :
    (absorptionSystem B P).det ≠ 0 := by
  intro h0
  obtain ⟨v, hv0, hv⟩ := exists_mulVec_eq_zero_iff.mpr h0
  apply hv0
  have hrow : ∀ x, (absorptionSystem B P *ᵥ v) x =
      if x ∈ B then v x else v x - ∑ y, (if y ∈ B then 0 else P x y * v y) := by
    intro x
    by_cases hx : x ∈ B
    · simp [mulVec, dotProduct, absorptionSystem, hx]
    · simp [mulVec, dotProduct, absorptionSystem, hx, sub_mul, sum_sub_distrib, ite_mul]
  have hvB : ∀ b ∈ B, v b = 0 := fun b hb => by
    have := congrFun hv b
    rwa [hrow, ite_eq_left hb] at this
  have hvh : ∀ x ∉ B, v x = ∑ y, P x y * v y := by
    intro x hx
    have h1 := congrFun hv x
    rw [hrow, ite_eq_right hx] at h1
    have h2 : ∑ y, P x y * v y = ∑ y, (if y ∈ B then 0 else P x y * v y) :=
      sum_congr rfl fun y _ => by
        by_cases hy : y ∈ B
        · simp [hy, hvB y hy]
        · simp [hy]
    simp only [Pi.zero_apply] at h1
    linarith
  funext x
  exact eq_of_harmonic hP hB hvh (g := fun _ => 0) (fun _ _ => by simp) hvB x

/-- **Absorption probabilities depend differentiably on the transition matrix.** Let
`P : ℝ → Matrix X X ℝ` be a family of matrices on a finite state space `X`, `B` a set of states,
`z ∈ B` and `t₀ : ℝ`, such that for every `t` near `t₀` the matrix `P t` is stochastic, every
`b ∈ B` is absorbing (`P t b b = 1`), and every state `x ∉ B` reaches `B` (`(P t)ⁿ(x, b) > 0` for
some `n ∈ ℕ` and `b ∈ B`). Let `h_t(x) = limUnder atTop fun n => (P t)ⁿ(x, z)`, and suppose that
every entry `t ↦ P t x y` has derivative `P' x y` at `t₀`. Then there is `h' : X → ℝ` such that
`t ↦ h_t(x)` has derivative `h'(x)` at `t₀` for every state `x`, `h'(b) = 0` for `b ∈ B`, and
`h'(x) = ∑_y P'(x, y) h_{t₀}(y) + ∑_y P_{t₀}(x, y) h'(y)` for every `x ∉ B`.

Source: derived here. The absorption probabilities solve a nonsingular linear system
(D. A. Levin, Y. Peres and E. L. Wilmer, *Markov Chains and Mixing Times*, 2nd ed. (2017),
Section 9.2), so the adjugate formula for the inverse (`Matrix.inv_def`) writes them as quotients
of determinants of matrices with differentiable entries, which are differentiable
(`DifferentiableAt.matrix_det`); the equations for `h'` come from differentiating the first-step
equations. -/
theorem hasDerivAt_limUnder_pow_apply {P : ℝ → Matrix X X ℝ} {t₀ : ℝ} {B : Set X} {z : X}
    (hz : z ∈ B)
    (hev : ∀ᶠ t in 𝓝 t₀, P t ∈ rowStochastic ℝ X ∧ (∀ b ∈ B, P t b b = 1) ∧
      ∀ x ∉ B, ∃ n, ∃ b ∈ B, 0 < (P t ^ n) x b)
    {P' : Matrix X X ℝ} (hP' : ∀ x y, HasDerivAt (fun t => P t x y) (P' x y) t₀) :
    ∃ h' : X → ℝ,
      (∀ x, HasDerivAt (fun t => limUnder atTop fun n => (P t ^ n) x z) (h' x) t₀) ∧
      (∀ b ∈ B, h' b = 0) ∧
      ∀ x ∉ B, h' x = ∑ y, P' x y * (limUnder atTop fun n => (P t₀ ^ n) y z) +
        ∑ y, P t₀ x y * h' y := by
  classical
  -- the absorption probabilities and the linear system they solve
  set hf : ℝ → X → ℝ := fun t x => limUnder atTop fun n => (P t ^ n) x z with hhf
  set A : ℝ → Matrix X X ℝ := fun t => absorptionSystem B (P t) with hA
  set r : ℝ → X → ℝ := fun t x => if x ∈ B then (if x = z then 1 else 0) else P t x z with hr
  -- on `B`, the absorption probabilities are the indicator of `z`
  have hB1 : ∀ t, P t ∈ rowStochastic ℝ X → (∀ b ∈ B, P t b b = 1) →
      ∀ b ∈ B, hf t b = if b = z then 1 else 0 := by
    intro t hP habs b hb
    by_cases hbz : b = z
    · subst hbz
      simp only [hhf, ite_true]
      exact limUnder_pow_apply_self_of_absorbing hP (habs b hb)
    · simp only [hhf, hbz, ite_false]
      exact limUnder_pow_apply_eq_zero_of_absorbing hP (habs b hb) hbz
  -- at every good `t`, the system is nonsingular and solved by `hf t`
  have hgood : ∀ t, (P t ∈ rowStochastic ℝ X ∧ (∀ b ∈ B, P t b b = 1) ∧
      ∀ x ∉ B, ∃ n, ∃ b ∈ B, 0 < (P t ^ n) x b) →
      (A t).det ≠ 0 ∧ (A t) *ᵥ hf t = r t := by
    rintro t ⟨hP, habs, hB⟩
    refine ⟨det_absorptionSystem_ne_zero hP hB, ?_⟩
    funext x
    have hfe := limUnder_pow_apply_eq_sum_of_absorbing hP (habs z hz) x
    by_cases hx : x ∈ B
    · simp [mulVec, dotProduct, hA, absorptionSystem, hr, hx, hB1 t hP habs x hx]
    · have hsplit : ∀ y, P t x y * hf t y =
          (if y ∈ B then P t x y * hf t y else 0) + (if y ∈ B then 0 else P t x y * hf t y) :=
        fun y => by by_cases hy : y ∈ B <;> simp [hy]
      have hBpart : ∑ y, (if y ∈ B then P t x y * hf t y else 0) = P t x z := by
        rw [Fintype.sum_eq_single z fun y hy => by
          by_cases hyB : y ∈ B
          · simp [hyB, hB1 t hP habs y hyB, hy]
          · simp [hyB]]
        simp [hz, hB1 t hP habs z hz]
      have htot : ∑ y, P t x y * hf t y =
          P t x z + ∑ y, (if y ∈ B then 0 else P t x y * hf t y) := by
        rw [← hBpart, ← sum_add_distrib]
        exact sum_congr rfl fun y _ => hsplit y
      have hlhs : ((A t) *ᵥ hf t) x = hf t x - ∑ y, (if y ∈ B then 0 else P t x y * hf t y) := by
        simp [mulVec, dotProduct, hA, absorptionSystem, hx, sub_mul, sum_sub_distrib, ite_mul]
      rw [hlhs]
      simp only [hr, hx, ite_false]
      have : hf t x = ∑ y, P t x y * hf t y := hfe
      linarith
  -- Cramer's rule: near `t₀`, `hf t x = ∑_y (det A)⁻¹ adj(A)(x, y) r(y)`
  set F : ℝ → X → ℝ := fun t x => ∑ y, ((A t).det)⁻¹ * (A t).adjugate x y * r t y with hF
  have hgoodF : ∀ t, (P t ∈ rowStochastic ℝ X ∧ (∀ b ∈ B, P t b b = 1) ∧
      ∀ x ∉ B, ∃ n, ∃ b ∈ B, 0 < (P t ^ n) x b) → ∀ x, hf t x = F t x := by
    intro t ht x
    obtain ⟨hdet, hsys⟩ := hgood t ht
    have hunit : IsUnit (A t).det := isUnit_iff_ne_zero.mpr hdet
    have hsol : hf t = (A t)⁻¹ *ᵥ r t := by
      rw [← hsys, mulVec_mulVec, nonsing_inv_mul _ hunit, one_mulVec]
    rw [hsol]
    simp only [hF, mulVec, dotProduct, inv_def, Ring.inverse_eq_inv', Matrix.smul_apply,
      smul_eq_mul]
  have hevF : ∀ x, (fun t => hf t x) =ᶠ[𝓝 t₀] fun t => F t x := fun x =>
    hev.mono fun t ht => hgoodF t ht x
  -- the entries of `A`, of the adjugate and of `r` are differentiable at `t₀`
  have hAd : ∀ x y, DifferentiableAt ℝ (fun t => A t x y) t₀ := by
    intro x y
    by_cases hx : x ∈ B
    · simp only [hA, absorptionSystem, hx, ite_true]
      exact differentiableAt_const _
    · by_cases hy : y ∈ B
      · simp only [hA, absorptionSystem, hx, hy, ite_true, ite_false]
        exact differentiableAt_const _
      · simp only [hA, absorptionSystem, hx, hy, ite_false]
        exact (differentiableAt_const _).sub (hP' x y).differentiableAt
  have hadj : ∀ x y, DifferentiableAt ℝ (fun t => (A t).adjugate x y) t₀ := by
    intro x y
    simp only [adjugate_apply]
    refine DifferentiableAt.matrix_det fun i j => ?_
    simp only [updateRow_apply]
    by_cases hi : i = y
    · simp only [hi, ite_true]
      exact differentiableAt_const _
    · simp only [hi, ite_false]
      exact hAd i j
  have hrd : ∀ x, DifferentiableAt ℝ (fun t => r t x) t₀ := by
    intro x
    by_cases hx : x ∈ B
    · simp only [hr, hx, ite_true]
      exact differentiableAt_const _
    · simp only [hr, hx, ite_false]
      exact (hP' x z).differentiableAt
  have hdet₀ : (A t₀).det ≠ 0 := (hgood t₀ hev.self_of_nhds).1
  have hFd : ∀ x, DifferentiableAt ℝ (fun t => F t x) t₀ := fun x =>
    DifferentiableAt.fun_sum fun y _ =>
      (((DifferentiableAt.matrix_det hAd).inv hdet₀).mul (hadj x y)).mul (hrd y)
  -- the derivatives and the equations they solve
  refine ⟨fun x => deriv (fun t => F t x) t₀, fun x => ?_, fun b hb => ?_, fun x hx => ?_⟩
  · exact (hFd x).hasDerivAt.congr_of_eventuallyEq (hevF x)
  · have hconst : (fun t => hf t b) =ᶠ[𝓝 t₀] fun _ => if b = z then 1 else 0 :=
      hev.mono fun t ht => hB1 t ht.1 ht.2.1 b hb
    exact ((hFd b).hasDerivAt.congr_of_eventuallyEq (hevF b)).unique
      ((hasDerivAt_const t₀ _).congr_of_eventuallyEq hconst)
  · have hderiv : ∀ y, HasDerivAt (fun t => hf t y) (deriv (fun t => F t y) t₀) t₀ := fun y =>
      (hFd y).hasDerivAt.congr_of_eventuallyEq (hevF y)
    have hsum : HasDerivAt (fun t => ∑ y, P t x y * hf t y)
        (∑ y, (P' x y * hf t₀ y + P t₀ x y * deriv (fun t => F t y) t₀)) t₀ :=
      HasDerivAt.fun_sum fun y _ => (hP' x y).mul (hderiv y)
    have heq : (fun t => hf t x) =ᶠ[𝓝 t₀] fun t => ∑ y, P t x y * hf t y :=
      hev.mono fun t ht => limUnder_pow_apply_eq_sum_of_absorbing ht.1 (ht.2.1 z hz) x
    beta_reduce
    rw [(hderiv x).unique (hsum.congr_of_eventuallyEq heq), sum_add_distrib]

end Matrix
