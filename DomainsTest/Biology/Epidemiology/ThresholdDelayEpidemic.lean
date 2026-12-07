/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.ThresholdDelayEpidemic
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Tests for the threshold-delay COVID-19 model

Four parameter sets, each satisfying the standing assumptions (`Params.Admissible`):

* `ex1` (constant delay, `η = 0`): `k = 3/2`, `κ = 4`, `R_c = 3`, `W = 3`; the disease-free
  equilibrium `(2, 0, 0)` and the endemic equilibrium `(2/3, 2/3, 1/3)`, which is the only one,
  both as equilibria and as constant solutions.
* `ex2` (constant delay, `η = 0`): `R_c = 1` and `W = 2 > 0`, the hypotheses of the
  near-threshold uniqueness and of the forward-bifurcation clause; no endemic equilibrium.
* `ex3` (`τ(x) = 6 / (1 + x²)`, `η = 1`): `R_c = 1/2 < 1` and `χ(1/2) = e³ > 4 = κ`, so two
  endemic equilibria exist (the hypotheses of Proposition 2 (iii)).
* `ex4` (the same `τ`): the endemic equilibrium `(e³, 1/2, 1/2)` with `W(1/2) = -10 < 0`, the
  hypothesis of the instability clause, and `R_c = 2 e^{-3} < 1`.
-/

@[expose] public section

open Real Set
open Domains.Biology.Epidemiology.ThresholdDelayEpidemic

namespace DomainsTest.Biology.Epidemiology.ThresholdDelayEpidemic

/-! ### A constant delay with `R_c = 3` -/

/-- Constant delay `τ = 0`, no death during latency, `R_c = 3`. -/
noncomputable def ex1 : Params where
  piS := 2
  dS := 1
  α := 2
  N := 1
  δ := 1
  δ₁ := 1
  μ := 1
  d := 0
  η := 0
  τ := fun _ => 0

theorem ex1_admissible : ex1.Admissible where
  piS_pos := by norm_num [ex1]
  dS_pos := by norm_num [ex1]
  α_pos := by norm_num [ex1]
  N_pos := by norm_num [ex1]
  δ_nonneg := by norm_num [ex1]
  δ₁_nonneg := by norm_num [ex1]
  μ_nonneg := by norm_num [ex1]
  d_nonneg := by norm_num [ex1]
  η_nonneg := by norm_num [ex1]
  τ_nonneg := fun _ => by norm_num [ex1]
  contDiff_τ := contDiff_const

theorem ex1_k : ex1.k = 3 / 2 := by norm_num [Params.k, ex1]

example : ex1.kappa = 4 := by norm_num [Params.kappa, ex1]

theorem ex1_R : ex1.controlReproductionNumber = 3 := by
  norm_num [Params.controlReproductionNumber, ex1]

/-- With a constant delay and `η = 0`, `W = α k / N = 3`. -/
theorem ex1_W (y : ℝ) : ex1.W y = 3 := by
  unfold Params.W
  rw [ex1_k]
  norm_num [ex1]

example (y : ℝ) : ex1.chi y = 12 / (3 * y + 1) := by
  simp only [Params.chi, ex1_k]
  norm_num [ex1]

example : ex1.IsEquilibrium 2 0 0 := by
  simpa [ex1] using Params.isEquilibrium_diseaseFree ex1_admissible

theorem ex1_endemic : ex1.IsEquilibrium (2 / 3) (2 / 3) (1 / 3) := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num [ex1]

/-- The endemic equilibrium is a constant solution. -/
example : ex1.IsSolution (fun _ => 2 / 3) (fun _ => 2 / 3) (fun _ => 1 / 3) :=
  (Params.isSolution_const_iff _ _ _).2 ex1_endemic

/-- The endemic equilibrium seen through `isEquilibrium_iff`: `χ(2/3) = κ`. -/
example : ex1.chi (2 / 3) = ex1.kappa :=
  ((Params.isEquilibrium_iff ex1_admissible (by norm_num)).1 ex1_endemic).2.2

/-- `W > 0` and `R_c > 1`: the endemic equilibrium `(2/3, 2/3, 1/3)` is the only one. -/
example : ∀ E : ℝ × ℝ × ℝ, 0 < E.2.1 ∧ ex1.IsEquilibrium E.1 E.2.1 E.2.2 →
    E = (2 / 3, 2 / 3, 1 / 3) := by
  intro E hE
  obtain ⟨E₀, -, hE₀⟩ := Params.existsUnique_endemic_of_one_lt ex1_admissible
    (fun y _ => by rw [ex1_W]; norm_num) (by rw [ex1_R]; norm_num)
  rw [hE₀ E hE, hE₀ (2 / 3, 2 / 3, 1 / 3) ⟨by norm_num, ex1_endemic⟩]

/-! ### A constant delay at the threshold `R_c = 1` -/

/-- Constant delay `τ = 0`, no death during latency, `R_c = 1`. -/
noncomputable def ex2 : Params where
  piS := 1
  dS := 1
  α := 1
  N := 1
  δ := 1
  δ₁ := 2
  μ := 1
  d := 0
  η := 0
  τ := fun _ => 0

theorem ex2_admissible : ex2.Admissible where
  piS_pos := by norm_num [ex2]
  dS_pos := by norm_num [ex2]
  α_pos := by norm_num [ex2]
  N_pos := by norm_num [ex2]
  δ_nonneg := by norm_num [ex2]
  δ₁_nonneg := by norm_num [ex2]
  μ_nonneg := by norm_num [ex2]
  d_nonneg := by norm_num [ex2]
  η_nonneg := by norm_num [ex2]
  τ_nonneg := fun _ => by norm_num [ex2]
  contDiff_τ := contDiff_const

theorem ex2_R : ex2.controlReproductionNumber = 1 := by
  norm_num [Params.controlReproductionNumber, ex2]

theorem ex2_W (y : ℝ) : ex2.W y = 2 := by
  simp only [Params.W, ex2, zero_mul, zero_add]
  norm_num [Params.k, ex2]

/-- The hypotheses of the near-threshold uniqueness (and of the forward-bifurcation clause) hold
together. -/
example : ∃ ε > 0, ∀ a, ex2.α < a → a < ex2.α + ε →
    ∃! E : ℝ × ℝ × ℝ, 0 < E.2.1 ∧ ({ ex2 with α := a } : Params).IsEquilibrium E.1 E.2.1 E.2.2 :=
  Params.existsUnique_endemic_near_threshold ex2_admissible ex2_R
    (fun y _ => by rw [ex2_W]; norm_num)

/-- At the threshold, with `W > 0`, there is no endemic equilibrium. -/
example : ¬ ∃ S A I, 0 < A ∧ ex2.IsEquilibrium S A I :=
  Params.not_exists_endemic_of_le_one ex2_admissible (fun y _ => by rw [ex2_W]; norm_num)
    ex2_R.le

/-! ### A decreasing threshold delay -/

/-- The threshold-delay function `τ(x) = 6 / (1 + x²)`. -/
noncomputable def τ₀ (x : ℝ) : ℝ := 6 / (1 + x ^ 2)

theorem contDiff_τ₀ : ContDiff ℝ 1 τ₀ :=
  contDiff_const.div (contDiff_const.add (contDiff_id.pow 2)) fun x => by positivity

theorem τ₀_nonneg (x : ℝ) : 0 ≤ τ₀ x := by unfold τ₀; positivity

/-- `τ₀(2 z) = 6 / (1 + 4 z²)` has derivative `-48 z / (1 + 4 z²)²`. -/
theorem hasDerivAt_τ₀_two_mul (z : ℝ) :
    HasDerivAt (fun z => τ₀ (2 * z)) (-(48 * z) / (1 + 4 * z ^ 2) ^ 2) z := by
  have h2 : HasDerivAt (fun z : ℝ => 1 + 4 * z ^ 2) (8 * z) z := by
    refine HasDerivAt.congr_deriv (((hasDerivAt_pow 2 z).const_mul (4 : ℝ)).const_add (1 : ℝ)) ?_
    norm_num
    ring
  have h3 : HasDerivAt (fun z : ℝ => 6 / (1 + 4 * z ^ 2))
      ((0 * (1 + 4 * z ^ 2) - 6 * (8 * z)) / (1 + 4 * z ^ 2) ^ 2) z :=
    (hasDerivAt_const z (6 : ℝ)).div h2 (by positivity)
  have hfun : (fun z => τ₀ (2 * z)) = fun z : ℝ => 6 / (1 + 4 * z ^ 2) := by
    funext z; unfold τ₀; ring_nf
  rw [hfun]
  exact h3.congr_deriv (by ring)

/-- Parameters with the decreasing delay `τ₀`, `η = 1` and `π_S = e⁶ / 2`. -/
noncomputable def ex3 : Params where
  piS := exp 6 / 2
  dS := 1
  α := 1
  N := 1
  δ := 1
  δ₁ := 2
  μ := 1
  d := 0
  η := 1
  τ := τ₀

theorem ex3_admissible : ex3.Admissible where
  piS_pos := by simp only [ex3]; positivity
  dS_pos := by norm_num [ex3]
  α_pos := by norm_num [ex3]
  N_pos := by norm_num [ex3]
  δ_nonneg := by norm_num [ex3]
  δ₁_nonneg := by norm_num [ex3]
  μ_nonneg := by norm_num [ex3]
  d_nonneg := by norm_num [ex3]
  η_nonneg := by norm_num [ex3]
  τ_nonneg := τ₀_nonneg
  contDiff_τ := contDiff_τ₀

theorem ex3_k : ex3.k = 2 := by norm_num [Params.k, ex3]

theorem ex3_kappa : ex3.kappa = 4 := by norm_num [Params.kappa, ex3]

theorem ex3_R : ex3.controlReproductionNumber = 1 / 2 := by
  have h : exp 6 * exp (-6) = 1 := by rw [← exp_add]; norm_num
  simp only [Params.controlReproductionNumber, ex3, τ₀]
  norm_num
  linear_combination (1 / 2 : ℝ) * h

theorem ex3_chi : ex3.chi (1 / 2) = exp 3 := by
  have h : exp 6 * exp (-3) = exp 3 := by rw [← exp_add]; norm_num
  simp only [Params.chi, ex3_k]
  simp only [ex3, τ₀]
  norm_num
  linear_combination h

/-- Proposition 2 (iii) applies: `R_c < 1` and `χ(1/2) = e³ > 4 = κ`, so there are two endemic
equilibria, one on each side of `1/2`. -/
example : ∃ A₁ A₂, 0 < A₁ ∧ A₁ < 1 / 2 ∧ 1 / 2 < A₂ ∧ (∃ S I, ex3.IsEquilibrium S A₁ I) ∧
    ∃ S I, ex3.IsEquilibrium S A₂ I := by
  refine Params.exists_two_endemic ex3_admissible (by rw [ex3_R]; norm_num) (by norm_num) ?_
  rw [ex3_chi, ex3_kappa]
  have := add_one_lt_exp (x := 3) (by norm_num)
  linarith

/-- The same delay with `π_S = 2 e³`, so that `A = 1/2` is an endemic equilibrium. -/
noncomputable def ex4 : Params := { ex3 with piS := 2 * exp 3 }

theorem ex4_admissible : ex4.Admissible :=
  { ex3_admissible with piS_pos := by simp only [ex4]; positivity }

theorem ex4_k : ex4.k = 2 := by norm_num [Params.k, ex4, ex3]

/-- `(e³, 1/2, 1/2)` is an endemic equilibrium of `ex4`. -/
theorem ex4_endemic : ex4.IsEquilibrium (exp 3) (1 / 2) (1 / 2) := by
  have h : exp (-3) * exp 3 = 1 := by rw [← exp_add]; norm_num
  refine ⟨?_, ?_, ?_⟩
  · norm_num [ex4, ex3]; ring
  · simp only [ex4, ex3, τ₀]
    norm_num
    linear_combination h
  · norm_num [ex4, ex3]

/-- At that equilibrium `W(1/2) = -10 < 0`: the hypothesis of the instability clause. -/
theorem ex4_W : ex4.W (1 / 2) = -10 := by
  have hd : deriv (fun z => ex4.τ (ex4.k * z)) (1 / 2) = -6 := by
    rw [ex4_k]
    show deriv (fun z => τ₀ (2 * z)) (1 / 2) = -6
    rw [(hasDerivAt_τ₀_two_mul (1 / 2)).deriv]
    norm_num
  unfold Params.W
  rw [hd, ex4_k]
  norm_num [ex4, ex3]

example : ∃ S A I, ex4.IsEquilibrium S A I ∧ 0 < A ∧ ex4.W A < 0 :=
  ⟨exp 3, 1 / 2, 1 / 2, ex4_endemic, by norm_num, by rw [ex4_W]; norm_num⟩

/-- `R_c = 2 e^{-3} < 1` for `ex4`, the hypothesis of the stability half of the disease-free
clause. -/
example : ex4.controlReproductionNumber < 1 := by
  have h : exp 3 * exp (-6) = exp (-3) := by rw [← exp_add]; norm_num
  have h' : ex4.controlReproductionNumber = 2 * exp (-3) := by
    simp only [Params.controlReproductionNumber, ex4, ex3, τ₀]
    norm_num
    linear_combination 2 * h
  rw [h', exp_neg]
  have := add_one_lt_exp (x := 3) (by norm_num)
  rw [mul_inv_lt_iff₀ (exp_pos 3)]
  linarith

end DomainsTest.Biology.Epidemiology.ThresholdDelayEpidemic
