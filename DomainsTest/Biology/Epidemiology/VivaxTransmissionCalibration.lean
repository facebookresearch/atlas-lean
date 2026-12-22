/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.VivaxTransmissionCalibration
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Tests for the calibration of a *Plasmodium vivax* model from observed incidence -/

open Polynomial Matrix Domains.Biology.Epidemiology.VivaxTransmissionCalibration

namespace DomainsTest.Biology.Epidemiology.VivaxTransmissionCalibration

/-! ### A calibrated equilibrium with every rate positive

With $r = 5/4$, $\gamma_L = 1$, $f = 10$, $\alpha = 2/5$, $\beta = 3/5$, $\lambda = 5/3$ and
$\delta = 1/4$, the state $(I_L, I_0, S_L, S_0) = (7/20, 3/20, 1/20, 9/20)$ is an equilibrium,
with $I = 1/2$, observed incidence $h = 25/24$ (for $\rho = 1$) and imported proportion
$p = 3/25$. -/

private noncomputable def θ₁ : Params := ⟨5 / 4, 1, 10, 2 / 5, 3 / 5⟩

private noncomputable def x₁ : State := ⟨7 / 20, 3 / 20, 1 / 20, 9 / 20⟩

example : IsCalibratedEquilibrium θ₁ 1 (25 / 24) (3 / 25) (5 / 3) (1 / 4) x₁ where
  isEquilibrium := by
    simp only [IsEquilibrium, field, force, State.infected, θ₁, x₁, State.mk.injEq]
    norm_num
  total_eq_one := by norm_num [State.total, x₁]
  observedIncidence_eq := by norm_num [observedIncidence, force, State.infected, θ₁, x₁]
  imported_eq := by norm_num [State.infected, x₁]

example : calibratedPrevalence θ₁ 1 (25 / 24) = 1 / 2 := by
  norm_num [calibratedPrevalence, θ₁]

example : calibratedImportation θ₁ 1 (25 / 24) (3 / 25) = 1 / 4 := by
  norm_num [calibratedImportation, calibratedPrevalence, θ₁]

-- The equilibrium's transmission rate is a root of the polynomial, checked directly.
example : (calibrationPoly θ₁ (1 / 2) (1 / 4)).eval (5 / 3) = 0 := by
  norm_num [calibrationPoly, θ₁]

/-! ### The second clause of the source's Theorem 1 fails for $f = 0$

With $r = 1$, $\gamma_L = f = 0$, $\alpha = \beta = 1/2$, $\rho = 1$, $h = 1/5$ and $p = 0$,
$I^* = 1/10$, $\delta = 0$ and
$P(\lambda) = (\lambda/10)(\lambda/10 + 1)(9\lambda/100 - 1/5)$, with the two nonnegative roots
$0$ and $20/9$ although $\alpha\beta = 1/4 \ne 0$ (but $\alpha\beta f = 0$). -/

private noncomputable def θ₂ : Params := ⟨1, 0, 0, 1 / 2, 1 / 2⟩

example : calibratedPrevalence θ₂ 1 (1 / 5) = 1 / 10 := by
  norm_num [calibratedPrevalence, θ₂]

example : calibratedImportation θ₂ 1 (1 / 5) 0 = 0 := by
  simp [calibratedImportation]

example (lam : ℝ) : (calibrationPoly θ₂ (1 / 10) 0).eval lam =
    lam / 10 * (lam / 10 + 1) * (9 * lam / 100 - 1 / 5) := by
  simp only [calibrationPoly, θ₂, eval_add, eval_mul, eval_C, eval_pow, eval_X]
  ring

example : (calibrationPoly θ₂ (1 / 10) 0).eval 0 = 0 ∧
    (calibrationPoly θ₂ (1 / 10) 0).eval (20 / 9) = 0 := by
  norm_num [calibrationPoly, θ₂]

/-! ### Without $h < \rho r/(1 - \alpha)$ the uniqueness fails

With $r = 1$, $\gamma_L = f = \alpha = 0$, $\rho = 1$, $h = 2$ and $p = 1$, $I^* = 2$ and
$\delta = -2$, and $P(\lambda) = -4\lambda(2\lambda - 1)(\lambda - 1)$ has the two positive roots
$1/2$ and $1$. -/

private noncomputable def θ₃ : Params := ⟨1, 0, 0, 0, 1 / 2⟩

example : calibratedPrevalence θ₃ 1 2 = 2 ∧ calibratedImportation θ₃ 1 2 1 = -2 := by
  norm_num [calibratedImportation, calibratedPrevalence, θ₃]

example : (calibrationPoly θ₃ 2 (-2)).eval (1 / 2) = 0 ∧
    (calibrationPoly θ₃ 2 (-2)).eval 1 = 0 := by
  norm_num [calibrationPoly, θ₃]

/-! ### The sign conditions on $\gamma_L$, $f$, $\beta$ and $\alpha$ are needed

With $\rho = 1$ and $p = 0$ (so $\delta = 0$), the polynomial has two positive roots in each
case below. -/

-- $r = 1$, $\gamma_L = -1/2$, $f = \alpha = \beta = 0$, $h = 1/4$: roots $2$ and $4/3$.
example : calibratedPrevalence ⟨1, -1 / 2, 0, 0, 0⟩ 1 (1 / 4) = 1 / 4 ∧
    (calibrationPoly ⟨1, -1 / 2, 0, 0, 0⟩ (1 / 4) 0).eval 2 = 0 ∧
    (calibrationPoly ⟨1, -1 / 2, 0, 0, 0⟩ (1 / 4) 0).eval (4 / 3) = 0 := by
  norm_num [calibratedPrevalence, calibrationPoly]

-- $r = 1$, $\gamma_L = 0$, $f = -1/2$, $\alpha = 1/2$, $\beta = 1$, $h = 1/2$: roots $4$ and
-- $2/3$.
example : calibratedPrevalence ⟨1, 0, -1 / 2, 1 / 2, 1⟩ 1 (1 / 2) = 1 / 4 ∧
    (calibrationPoly ⟨1, 0, -1 / 2, 1 / 2, 1⟩ (1 / 4) 0).eval 4 = 0 ∧
    (calibrationPoly ⟨1, 0, -1 / 2, 1 / 2, 1⟩ (1 / 4) 0).eval (2 / 3) = 0 := by
  norm_num [calibratedPrevalence, calibrationPoly]

-- $r = 2$, $\gamma_L = 0$, $f = 1/2$, $\alpha = 3/4$, $\beta = -1$, $h = 2$: roots $6$ and $8/3$.
example : calibratedPrevalence ⟨2, 0, 1 / 2, 3 / 4, -1⟩ 1 2 = 1 / 4 ∧
    (calibrationPoly ⟨2, 0, 1 / 2, 3 / 4, -1⟩ (1 / 4) 0).eval 6 = 0 ∧
    (calibrationPoly ⟨2, 0, 1 / 2, 3 / 4, -1⟩ (1 / 4) 0).eval (8 / 3) = 0 := by
  norm_num [calibratedPrevalence, calibrationPoly]

-- $r = 3$, $\gamma_L = 0$, $f = 1/2$, $\alpha = -1/2$, $\beta = 1$, $h = 1$ (so $I^* = 1/2$):
-- roots $1$ and $2$.
example : calibratedPrevalence ⟨3, 0, 1 / 2, -1 / 2, 1⟩ 1 1 = 1 / 2 ∧
    (calibrationPoly ⟨3, 0, 1 / 2, -1 / 2, 1⟩ (1 / 2) 0).eval 1 = 0 ∧
    (calibrationPoly ⟨3, 0, 1 / 2, -1 / 2, 1⟩ (1 / 2) 0).eval 2 = 0 := by
  norm_num [calibratedPrevalence, calibrationPoly]

/-! ### Uniqueness over nonnegative rates needs nonnegative states

With $r = f = \rho = 1$, $\gamma_L = \alpha = \beta = 0$, $h = 3/4$ and $p = 0$, both
$\lambda = 0$ with the state $(3/4, 0, 3/4, -1/2)$, where $S_0 < 0$, and $\lambda = 8/3$ with the
state $(3/4, 0, 1/4, 0)$ are calibrated equilibria. -/

private noncomputable def θ₄ : Params := ⟨1, 0, 1, 0, 0⟩

example : IsCalibratedEquilibrium θ₄ 1 (3 / 4) 0 0 0 ⟨3 / 4, 0, 3 / 4, -1 / 2⟩ where
  isEquilibrium := by
    simp only [IsEquilibrium, field, force, State.infected, θ₄, State.mk.injEq]
    norm_num
  total_eq_one := by norm_num [State.total]
  observedIncidence_eq := by norm_num [observedIncidence, force, State.infected, θ₄]
  imported_eq := by norm_num

example : IsCalibratedEquilibrium θ₄ 1 (3 / 4) 0 (8 / 3) 0 ⟨3 / 4, 0, 1 / 4, 0⟩ where
  isEquilibrium := by
    simp only [IsEquilibrium, field, force, State.infected, θ₄, State.mk.injEq]
    norm_num
  total_eq_one := by norm_num [State.total]
  observedIncidence_eq := by norm_num [observedIncidence, force, State.infected, θ₄]
  imported_eq := by norm_num

/-! ### A calibrated equilibrium with transmission rate $0$ and positive proportions

With $r = \gamma_L = f = 1$, $\alpha = \beta = \rho = 1/2$ and $\delta = 1$, the state
$(12, 6, 7, 22)/47$ is an equilibrium at $\lambda = 0$, with $h = 18/47$ and $p = 29/36$. -/

private noncomputable def θ₅ : Params := ⟨1, 1, 1, 1 / 2, 1 / 2⟩

example : IsCalibratedEquilibrium θ₅ (1 / 2) (18 / 47) (29 / 36) 0 1
    ⟨12 / 47, 6 / 47, 7 / 47, 22 / 47⟩ where
  isEquilibrium := by
    simp only [IsEquilibrium, field, force, State.infected, θ₅, State.mk.injEq]
    norm_num
  total_eq_one := by norm_num [State.total]
  observedIncidence_eq := by norm_num [observedIncidence, force, State.infected, θ₅]
  imported_eq := by norm_num [State.infected]

/-! ### The uniqueness of the calibrated rate follows from the two clauses of Theorem 1 -/

example (θ : Params) {ρ h p : ℝ} (hr : 0 < θ.r) (hα : θ.α < 1) (hf : 0 ≤ θ.f) (hh : 0 < h)
    (hhρ : h < ρ * θ.r / (1 - θ.α))
    (hP₁ : ((calibrationPoly θ (calibratedPrevalence θ ρ h)
      (calibratedImportation θ ρ h p)).roots.filter (0 < ·)).card ≤ 1)
    (hP₂ : 2 ≤ ((calibrationPoly θ (calibratedPrevalence θ ρ h)
        (calibratedImportation θ ρ h p)).roots.filter (0 ≤ ·)).card →
      θ.α * θ.β * θ.f = 0 ∧ θ.γL = 0 ∧ calibratedImportation θ ρ h p = 0) :
    ∀ (lam₁ lam₂ δ₁ δ₂ : ℝ) (x₁ x₂ : State), IsCalibratedEquilibrium θ ρ h p lam₁ δ₁ x₁ →
      IsCalibratedEquilibrium θ ρ h p lam₂ δ₂ x₂ →
        (0 ≤ lam₁ → 0 ≤ lam₂ → x₁.Nonneg → x₂.Nonneg → lam₁ = lam₂) ∧
          (0 < lam₁ → 0 < lam₂ → lam₁ = lam₂) :=
  fun _ _ _ _ _ _ h₁ h₂ =>
    ⟨fun hl₁ hl₂ hx₁ hx₂ =>
      h₁.lam_eq_of_nonneg hr hα hf hh hhρ hP₁ hP₂ h₂ hl₁ hl₂ hx₁.2.2.2 hx₂.2.2.2,
      fun hl₁ hl₂ => h₁.lam_eq_of_pos hr hα hh hhρ hP₁ h₂ hl₁ hl₂⟩

/-! ### The next-generation matrices linearize the model at the disease-free state

Without importation, along the direction $y = (y_0, y_1, y_2)$ of $(I_L, I_0, S_L)$ from the
disease-free state $(0, 0, 0, 1)$, the infected components of the model's right-hand side are
$t (F - V) y$ up to terms of order $t^2$. -/

example (θ : Params) (lam t y₀ y₁ y₂ : ℝ) :
    let x : State := ⟨t * y₀, t * y₁, t * y₂, 1 - t * (y₀ + y₁ + y₂)⟩
    let z := (nextGenF θ lam - nextGenV θ) *ᵥ ![y₀, y₁, y₂]
    (field θ lam 0 x).IL = t * z 0 + t ^ 2 * (lam * (y₀ + y₁) * (y₁ - (1 - θ.α) * (y₀ + y₁))) ∧
      (field θ lam 0 x).I0 = t * z 1 - t ^ 2 * (lam * (y₀ + y₁) * y₁) ∧
      (field θ lam 0 x).SL = t * z 2 - t ^ 2 * (lam * (y₀ + y₁) *
        ((1 - θ.α * (1 - θ.β)) * y₂ + θ.α * (1 - θ.β) * (y₀ + y₁ + y₂))) := by
  simp only [field, force, State.infected, nextGenF, nextGenV, mulVec, dotProduct,
    Fin.sum_univ_three]
  simp
  refine ⟨by ring, by ring, by ring⟩

/-! ### Reproduction numbers -/

-- With $r = \gamma_L = f = 1$ and no treatment, $R_c = R_0 = \lambda \cdot 2 \cdot 2/3$.
example : reproductionNumberControl ⟨1, 1, 1, 0, 0⟩ 1 = 4 / 3 := by
  rw [reproductionNumberControl_eq _ zero_le_one (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)]
  norm_num

-- Treatment lowers $R_c$: with $\alpha = 1/2$ and $\beta = 1$, $R_c = 2/(3 + 1/2)$.
example : reproductionNumberControl ⟨1, 1, 1, 1 / 2, 1⟩ 1 = 4 / 7 := by
  rw [reproductionNumberControl_eq _ zero_le_one (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)]
  norm_num

example : basicReproductionNumber ⟨1, 1, 1, 1 / 2, 1⟩ 1 = 4 / 3 := by
  rw [basicReproductionNumber_eq _ zero_le_one (by norm_num) (by norm_num) (by norm_num)]
  norm_num

end DomainsTest.Biology.Epidemiology.VivaxTransmissionCalibration
