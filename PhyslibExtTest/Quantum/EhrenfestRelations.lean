/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.Quantum.EhrenfestRelations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv

/-! # Ehrenfest relations tests

## i. Overview

Corollaries of `WantedExt.Physics.ehrenfest_relations`, exported as
`PhyslibExt.Physics.ehrenfest_relations`, for arbitrary admissible solutions,
and a concrete nonzero stationary Gaussian with potential `V(x) = 2x²`,
unit mass and unit Planck constant.

## ii. Key results

* `PhyslibExtTest.Quantum.EhrenfestRelations.norm_is_const`: the unnormalized
  norm integral is constant in time for any solution.
* `PhyslibExtTest.Quantum.EhrenfestRelations.momentum_is_real`: the momentum
  integral equals the coercion of its real part.
* `PhyslibExtTest.Quantum.EhrenfestRelations.free_particle_motion`: momentum is
  constant and position moves linearly for any free-particle solution.
* `PhyslibExtTest.Quantum.EhrenfestRelations.position_is_real`: the position-operator
  integral has zero imaginary part for any solution.
* `PhyslibExtTest.Quantum.EhrenfestRelations.zero_solution`: the statement
  applies to the zero solution with zero potential.
* `PhyslibExtTest.Quantum.EhrenfestRelations.stationary_gaussian`: a nonzero
  Schwartz solution satisfies all hypotheses and conclusions, with positive
  constant norm, zero momentum and zero mean force.

## iii. Table of contents

* Corollaries for admissible solutions and the zero solution.
* A Gaussian Schwartz function and its stationary Schrödinger evolution.
* Positive norm and the Ehrenfest relations for the stationary Gaussian.

## iv. References

* R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on
  Physics*, Vol. III, New Millennium Edition, California Institute of Technology,
  §20-7 with §7-4, https://www.feynmanlectures.caltech.edu/III_20.html#Ch20-S7.
-/

public section

namespace PhyslibExtTest.Quantum.EhrenfestRelations

open MeasureTheory Quantum.FiniteState

theorem norm_is_const (m ℏ : ℝ) (hm : 0 < m) (hℏ : 0 < ℏ)
    (V : ℝ → ℝ) (hV : Function.HasTemperateGrowth V)
    (ψ : ℝ → SchwartzMap ℝ ℂ) (hψ : Differentiable ℝ ψ)
    (hSchrodinger : ∀ t x : ℝ,
      Complex.I * (ℏ : ℂ) * (deriv ψ t) x =
        -((ℏ ^ 2 / (2 * m) : ℝ) : ℂ) *
          deriv (deriv (fun y : ℝ => ψ t y)) x + (V x : ℂ) * ψ t x)
    (t₁ t₂ : ℝ) :
    (∫ x : ℝ, ‖ψ t₁ x‖ ^ 2) = ∫ x : ℝ, ‖ψ t₂ x‖ ^ 2 := by
  obtain ⟨hN, -, -, hPt⟩ :=
    WantedExt.Physics.ehrenfest_relations m ℏ hm hℏ V hV ψ hψ hSchrodinger
  have hN' : Differentiable ℝ (fun t => ∫ x : ℝ, ‖ψ t x‖ ^ 2) := hN
  have hderiv : ∀ t, deriv (fun t => ∫ x : ℝ, ‖ψ t x‖ ^ 2) t = 0 := by
    intro t
    exact (hPt t).2.2.1.deriv
  exact is_const_of_deriv_eq_zero hN' hderiv t₁ t₂

theorem momentum_is_real (m ℏ : ℝ) (hm : 0 < m) (hℏ : 0 < ℏ)
    (V : ℝ → ℝ) (hV : Function.HasTemperateGrowth V)
    (ψ : ℝ → SchwartzMap ℝ ℂ) (hψ : Differentiable ℝ ψ)
    (hSchrodinger : ∀ t x : ℝ,
      Complex.I * (ℏ : ℂ) * (deriv ψ t) x =
        -((ℏ ^ 2 / (2 * m) : ℝ) : ℂ) *
          deriv (deriv (fun y : ℝ => ψ t y)) x + (V x : ℂ) * ψ t x)
    (t : ℝ) :
    (∫ x : ℝ, star (ψ t x) *
      ((ℏ : ℂ) * momentumOperator.op
        ⟨(ψ t : ℝ → ℂ), (ψ t).differentiable⟩ x)) =
      ((((∫ x : ℝ, star (ψ t x) *
        ((ℏ : ℂ) * momentumOperator.op
          ⟨(ψ t : ℝ → ℂ), (ψ t).differentiable⟩ x)).re : ℝ)) : ℂ) := by
  obtain ⟨-, -, -, hPt⟩ :=
    WantedExt.Physics.ehrenfest_relations m ℏ hm hℏ V hV ψ hψ hSchrodinger
  have him := (hPt t).1
  apply Complex.ext
  · exact (Complex.ofReal_re _).symm
  · rw [Complex.ofReal_im]
    exact him

theorem free_particle_motion (m ℏ : ℝ) (hm : 0 < m) (hℏ : 0 < ℏ)
    (ψ : ℝ → SchwartzMap ℝ ℂ) (hψ : Differentiable ℝ ψ)
    (hSchrodinger : ∀ t x : ℝ,
      Complex.I * (ℏ : ℂ) * (deriv ψ t) x =
        -((ℏ ^ 2 / (2 * m) : ℝ) : ℂ) *
          deriv (deriv (fun y : ℝ => ψ t y)) x)
    (t : ℝ) :
    let X : ℝ → ℝ := fun s => ∫ x : ℝ, x * ‖ψ s x‖ ^ 2
    let P : ℝ → ℂ := fun s => ∫ x : ℝ, star (ψ s x) *
      ((ℏ : ℂ) * momentumOperator.op
        ⟨(ψ s : ℝ → ℂ), (ψ s).differentiable⟩ x)
    P t = P 0 ∧ X t = X 0 + t * (P 0).re / m := by
  dsimp only
  let X : ℝ → ℝ := fun s => ∫ x : ℝ, x * ‖ψ s x‖ ^ 2
  let P : ℝ → ℂ := fun s => ∫ x : ℝ, star (ψ s x) *
    ((ℏ : ℂ) * momentumOperator.op
      ⟨(ψ s : ℝ → ℂ), (ψ s).differentiable⟩ x)
  obtain ⟨-, -, hP, hPt⟩ := PhyslibExt.Physics.ehrenfest_relations m ℏ hm hℏ
    (fun _ => 0) (Function.HasTemperateGrowth.const 0) ψ hψ
    (fun s x => by simpa using hSchrodinger s x)
  have hPzero : ∀ s, HasDerivAt P 0 s := by
    intro s
    simpa [P] using (hPt s).2.2.2.2
  have hPconst : ∀ s, P s = P 0 :=
    fun s => is_const_of_deriv_eq_zero hP (fun u => (hPzero u).deriv) s 0
  have hXderiv : ∀ s, HasDerivAt X ((P 0).re / m) s := by
    intro s
    have h : HasDerivAt X ((P s).re / m) s := (hPt s).2.2.2.1
    simpa only [hPconst s] using h
  have hlinear : ∀ s, HasDerivAt (fun u => X u - u * ((P 0).re / m)) 0 s := by
    intro s
    simpa using (hXderiv s).fun_sub ((hasDerivAt_id s).mul_const ((P 0).re / m))
  have hconst := is_const_of_deriv_eq_zero
    (fun s => (hlinear s).differentiableAt) (fun s => (hlinear s).deriv) t 0
  change P t = P 0 ∧ X t = X 0 + t * (P 0).re / m
  refine ⟨hPconst t, ?_⟩
  rw [zero_mul, sub_zero, ← mul_div_assoc] at hconst
  exact sub_eq_iff_eq_add.mp hconst

theorem position_is_real (m ℏ : ℝ) (hm : 0 < m) (hℏ : 0 < ℏ)
    (V : ℝ → ℝ) (hV : Function.HasTemperateGrowth V)
    (ψ : ℝ → SchwartzMap ℝ ℂ) (hψ : Differentiable ℝ ψ)
    (hSchrodinger : ∀ t x : ℝ,
      Complex.I * (ℏ : ℂ) * (deriv ψ t) x =
        -((ℏ ^ 2 / (2 * m) : ℝ) : ℂ) *
          deriv (deriv (fun y : ℝ => ψ t y)) x + (V x : ℂ) * ψ t x)
    (t : ℝ) :
    (∫ x : ℝ, star (ψ t x) * positionOperator.op
      ⟨(ψ t : ℝ → ℂ), Set.mem_univ _⟩ x).im = 0 := by
  obtain ⟨-, -, -, hPt⟩ :=
    PhyslibExt.Physics.ehrenfest_relations m ℏ hm hℏ V hV ψ hψ hSchrodinger
  rw [(hPt t).2.1, Complex.ofReal_im]

theorem zero_solution (m ℏ : ℝ) (hm : 0 < m) (hℏ : 0 < ℏ) (t : ℝ) :
    HasDerivAt (fun _ => ∫ x : ℝ, ‖((0 : SchwartzMap ℝ ℂ) : ℝ → ℂ) x‖ ^ 2) 0 t ∧
    (∫ x : ℝ, star (((0 : SchwartzMap ℝ ℂ) : ℝ → ℂ) x) *
      ((ℏ : ℂ) * momentumOperator.op
        ⟨(((0 : SchwartzMap ℝ ℂ) : ℝ → ℂ)), ((0 : SchwartzMap ℝ ℂ)).differentiable⟩ x)).im =
      0 := by
  have hV : Function.HasTemperateGrowth (fun _ : ℝ => (0 : ℝ)) :=
    Function.HasTemperateGrowth.const 0
  have hψ : Differentiable ℝ (fun _ : ℝ => (0 : SchwartzMap ℝ ℂ)) :=
    differentiable_const 0
  have hS : ∀ t x : ℝ, Complex.I * (ℏ : ℂ) *
      (deriv (fun _ : ℝ => (0 : SchwartzMap ℝ ℂ)) t) x =
        -((ℏ ^ 2 / (2 * m) : ℝ) : ℂ) *
          deriv (deriv (fun y : ℝ => (fun _ : ℝ => (0 : SchwartzMap ℝ ℂ)) t y)) x +
          ((fun _ : ℝ => (0 : ℝ)) x : ℂ) * (fun _ : ℝ => (0 : SchwartzMap ℝ ℂ)) t x := by
    intro t x
    have hderiv0 : deriv (fun _ : ℝ => (0 : SchwartzMap ℝ ℂ)) t = 0 := by
      have hF : HasFDerivAt (fun _ : ℝ => (0 : SchwartzMap ℝ ℂ)) 0 t :=
        hasFDerivAt_const (𝕜 := ℝ) 0 t
      have hfd := hF.fderiv
      change fderiv ℝ (fun _ : ℝ => (0 : SchwartzMap ℝ ℂ)) t 1 = 0
      rw [hfd]
      rfl
    rw [hderiv0]
    simp
  obtain ⟨-, -, -, hPt⟩ := WantedExt.Physics.ehrenfest_relations m ℏ hm hℏ _ hV _ hψ hS
  exact ⟨(hPt t).2.2.1, (hPt t).1⟩

private theorem gaussian_bound (k : ℕ) (x : ℝ) :
    (1 + ‖x‖) ^ k * Real.exp (-(x ^ 2)) ≤ 2 ^ k * (k.factorial : ℝ) := by
  have hf : (0 : ℝ) < (k.factorial : ℝ) := by positivity
  have he : 0 < Real.exp (-(x ^ 2)) := Real.exp_pos _
  have hsq : ‖x‖ ^ 2 = x ^ 2 := sq_abs x
  by_cases hx : ‖x‖ ≤ 1
  · calc
      _ ≤ 2 ^ k * 1 := mul_le_mul (pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 1 + ‖x‖) (by linarith : 1 + ‖x‖ ≤ (2 : ℝ)) k)
        (by simpa using Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg x))) he.le (by positivity)
      _ ≤ _ := by gcongr; exact_mod_cast Nat.factorial_pos k
  · have hx' : 1 ≤ ‖x‖ := le_of_lt (lt_of_not_ge hx)
    have hb := Real.pow_div_factorial_le_exp (x ^ 2) (sq_nonneg x) k
    have hb' : (x ^ 2) ^ k * Real.exp (-(x ^ 2)) ≤ (k.factorial : ℝ) := by
      have hb'' : (x ^ 2) ^ k ≤ Real.exp (x ^ 2) * (k.factorial : ℝ) :=
        (div_le_iff₀ hf).mp hb
      calc
        _ ≤ (Real.exp (x ^ 2) * (k.factorial : ℝ)) * Real.exp (-(x ^ 2)) :=
          mul_le_mul_of_nonneg_right hb'' he.le
        _ = _ := by rw [mul_right_comm, ← Real.exp_add]; simp
    calc
      _ ≤ (2 * ‖x‖) ^ k * Real.exp (-(x ^ 2)) := by gcongr; linarith
      _ = 2 ^ k * (‖x‖ ^ k * Real.exp (-(x ^ 2))) := by rw [mul_pow]; ring
      _ ≤ 2 ^ k * ((x ^ 2) ^ k * Real.exp (-(x ^ 2))) := by
        gcongr
        rw [← hsq]
        exact le_self_pow₀ hx' (by decide : 2 ≠ 0)
      _ ≤ _ := mul_le_mul_of_nonneg_left hb' (by positivity)
private theorem temperate_deriv (q : ℝ → ℂ) (hq : Function.HasTemperateGrowth q) :
    Function.HasTemperateGrowth (deriv q) := by
  refine ⟨(contDiff_succ_iff_deriv.mp (hq.1.of_le (by simp))).2.2, ?_⟩
  intro n
  obtain ⟨k, C, hC⟩ := hq.2 (n + 1)
  refine ⟨k, C, fun x => ?_⟩
  simpa only [norm_iteratedFDeriv_eq_norm_iteratedDeriv, ← iteratedDeriv_succ'] using hC x
private noncomputable def gaussianFun (x : ℝ) : ℂ := (Real.exp (-(x ^ 2)) : ℝ)
private theorem gaussian_deriv (x : ℝ) :
    HasDerivAt gaussianFun ((-2 * x : ℝ) * gaussianFun x) x := by
  convert (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x
    (((hasDerivAt_id x).pow 2).neg.exp)) using 1
  · rfl
  · simp [gaussianFun]; ring
private theorem gaussian_iterated (n : ℕ) :
    ∃ q : ℝ → ℂ, Function.HasTemperateGrowth q ∧
      iteratedDeriv n gaussianFun = fun x => q x * gaussianFun x := by
  induction n with
  | zero => exact ⟨fun _ => 1, Function.HasTemperateGrowth.const 1, by ext; simp⟩
  | succ n ih =>
    obtain ⟨q, hq, heq⟩ := ih
    refine ⟨fun x => deriv q x + q x * (-2 * x : ℝ), ?_, ?_⟩
    · have hd := temperate_deriv q hq
      have hx : Function.HasTemperateGrowth (fun x : ℝ => ((-2 * x : ℝ) : ℂ)) := by fun_prop
      exact hd.add (hq.mul hx)
    · rw [iteratedDeriv_succ, heq]
      ext x
      have h := ((hq.1.differentiable (by simp)).differentiableAt.hasDerivAt).mul
        (gaussian_deriv x)
      convert h.deriv using 1; ring
private noncomputable def gaussian : SchwartzMap ℝ ℂ where
  toFun := gaussianFun
  smooth' := Complex.ofRealCLM.contDiff.comp (Real.contDiff_exp.comp (contDiff_id.pow 2).neg)
  decay' := by
    intro k n
    obtain ⟨q, hq, heq⟩ := gaussian_iterated n
    obtain ⟨j, C, hC⟩ := hq.2 0
    refine ⟨C * (2 ^ (k + j) * ((k + j).factorial : ℝ)), fun x => ?_⟩
    have hqbound : ‖q x‖ ≤ C * (1 + ‖x‖) ^ j := by simpa using hC x
    have hCpos : 0 ≤ C := by have h := hC 0; simpa using h.trans' (norm_nonneg _)
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, heq, norm_mul]
    have hg : ‖gaussianFun x‖ = Real.exp (-(x ^ 2)) := by
      rw [gaussianFun, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    rw [hg]
    calc
      _ ≤ ‖x‖ ^ k * (C * (1 + ‖x‖) ^ j * Real.exp (-(x ^ 2))) := by gcongr
      _ ≤ (1 + ‖x‖) ^ k * (C * (1 + ‖x‖) ^ j * Real.exp (-(x ^ 2))) := by gcongr; linarith
      _ = C * ((1 + ‖x‖) ^ (k + j) * Real.exp (-(x ^ 2))) := by rw [pow_add]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (gaussian_bound (k + j) x) hCpos
private noncomputable def phase (t : ℝ) : ℂ := Complex.exp (-Complex.I * t)
private theorem phase_deriv (t : ℝ) :
    HasDerivAt phase (-Complex.I * phase t) t := by
  have h := (((Complex.ofRealCLM.hasFDerivAt (x := t)).hasDerivAt).const_mul (-Complex.I)).cexp
  convert h using 1
  · rfl
  · simp [phase]; ring
private noncomputable def stationary (t : ℝ) : SchwartzMap ℝ ℂ := phase t • gaussian
private theorem stationary_deriv (t : ℝ) :
    HasDerivAt stationary ((-Complex.I * phase t) • gaussian) t := by
  let L : ℂ →L[ℝ] SchwartzMap ℝ ℂ :=
    (ContinuousLinearMap.toSpanSingleton ℂ gaussian).restrictScalars ℝ
  have h := (L.hasFDerivAt.comp t (phase_deriv t).hasFDerivAt).hasDerivAt
  convert h using 1
  · rfl
  · simp only [L, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.toSpanSingleton_apply, one_smul]
    exact congrArg (fun c : ℂ => c • gaussian) rfl
private theorem gaussian_second_deriv (x : ℝ) :
    deriv (deriv gaussianFun) x = (4 * x ^ 2 - 2 : ℝ) * gaussianFun x := by
  have hg : deriv gaussianFun = fun y => (-2 * y : ℝ) * gaussianFun y :=
    funext fun y => (gaussian_deriv y).deriv
  rw [hg]
  have h := ((Complex.ofRealCLM.hasFDerivAt.hasDerivAt).const_mul (-2 : ℂ)).mul
    (gaussian_deriv x)
  convert h.deriv using 1
  · simp only [Complex.ofRealCLM_apply]; norm_cast
  · simp only [Complex.ofRealCLM_apply, Complex.ofReal_one]; push_cast; ring
private theorem stationary_schrodinger (t x : ℝ) :
    Complex.I * (1 : ℂ) * (deriv stationary t) x =
      -((1 ^ 2 / (2 * 1) : ℝ) : ℂ) *
        deriv (deriv (fun y : ℝ => stationary t y)) x +
          ((2 * x ^ 2 : ℝ) : ℂ) * stationary t x := by
  have h1 : deriv (fun y : ℝ => stationary t y) =
      fun y => phase t * deriv gaussianFun y := by
    ext y
    exact (deriv_const_mul (phase t) ((gaussian_deriv y).differentiableAt))
  have h2 : deriv (deriv (fun y : ℝ => stationary t y)) x =
      phase t * deriv (deriv gaussianFun) x := by
    rw [h1]
    have hd : DifferentiableAt ℝ (deriv gaussianFun) x := by
      rw [show deriv gaussianFun = (fun y => (-2 * y : ℝ) * gaussianFun y) from
        funext fun y => (gaussian_deriv y).deriv]
      convert (((Complex.ofRealCLM.differentiableAt).const_mul (-2 : ℂ))).mul
        (gaussian_deriv x).differentiableAt using 1
      ext y
      simp only [Pi.mul_apply, Complex.ofRealCLM_apply, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_ofNat]
    exact deriv_const_mul (phase t) hd
  have ht : deriv stationary t = (-Complex.I * phase t) • gaussian := by
    change fderiv ℝ stationary t 1 = _
    rw [(stationary_deriv t).hasFDerivAt.fderiv]
    simp
  rw [ht, h2, gaussian_second_deriv]
  simp only [stationary, smul_apply, smul_eq_mul]
  change Complex.I * 1 * ((-Complex.I * phase t) * gaussianFun x) =
    -((1 ^ 2 / (2 * 1) : ℝ) : ℂ) * (phase t * ((4 * x ^ 2 - 2 : ℝ) * gaussianFun x)) +
      ((2 * x ^ 2 : ℝ) : ℂ) * (phase t * gaussianFun x)
  push_cast
  norm_num
  ring_nf
  simp [Complex.I_sq]
private theorem phase_norm (t : ℝ) : ‖phase t‖ = 1 := by
  simp [phase, Complex.norm_exp]
private theorem stationary_norm (t x : ℝ) :
    ‖stationary t x‖ = Real.exp (-(x ^ 2)) := by
  rw [stationary, smul_apply, norm_smul, phase_norm, one_mul]
  exact Complex.norm_real _ |>.trans (Real.norm_of_nonneg (Real.exp_pos _).le)
private theorem gaussian_norm_positive : 0 < ∫ x : ℝ, ‖gaussian x‖ ^ 2 := by
  have hi : Integrable (fun x : ℝ => ‖gaussian x‖ ^ 2) :=
    (memLp_two_iff_integrable_sq_norm (gaussian.memLp 2).aestronglyMeasurable).mp
      (gaussian.memLp 2)
  apply (integral_pos_iff_support_of_nonneg (fun x => sq_nonneg _) hi).mpr
  have hs : Function.support (fun x : ℝ => ‖gaussian x‖ ^ 2) = Set.univ := by
    ext x
    simp only [Function.mem_support, Set.mem_univ, iff_true]
    change ‖((Real.exp (-(x ^ 2)) : ℝ) : ℂ)‖ ^ 2 ≠ 0
    exact pow_ne_zero 2 (norm_ne_zero_iff.mpr (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'))
  rw [hs]
  simp
theorem stationary_gaussian (t : ℝ) :
    ∃ ψ : ℝ → SchwartzMap ℝ ℂ,
      (∀ s x : ℝ, ψ s x = Complex.exp (-Complex.I * s) * (Real.exp (-(x ^ 2)) : ℂ)) ∧
      Differentiable ℝ ψ ∧
      (∀ s x : ℝ, Complex.I * (1 : ℂ) * (deriv ψ s) x =
        -((1 ^ 2 / (2 * 1) : ℝ) : ℂ) * deriv (deriv (fun y : ℝ => ψ s y)) x +
          ((2 * x ^ 2 : ℝ) : ℂ) * ψ s x) ∧
    let N : ℝ → ℝ := fun s => ∫ x : ℝ, ‖ψ s x‖ ^ 2
    let X : ℝ → ℝ := fun s => ∫ x : ℝ, x * ‖ψ s x‖ ^ 2
    let P : ℝ → ℂ := fun s => ∫ x : ℝ, star (ψ s x) *
      momentumOperator.op ⟨(ψ s : ℝ → ℂ), (ψ s).differentiable⟩ x
    0 < N t ∧ N t = N 0 ∧ P t = 0 ∧
      (∫ x : ℝ, star (ψ t x) * positionOperator.op
        ⟨(ψ t : ℝ → ℂ), Set.mem_univ _⟩ x) = (X t : ℂ) ∧
      HasDerivAt N 0 t ∧ HasDerivAt X ((P t).re / 1) t ∧
      HasDerivAt P (-((∫ x : ℝ, deriv (fun y : ℝ => 2 * y ^ 2) x *
        ‖ψ t x‖ ^ 2) : ℝ) : ℂ) t ∧
      (∫ x : ℝ, deriv (fun y : ℝ => 2 * y ^ 2) x * ‖ψ t x‖ ^ 2) = 0 := by
  refine ⟨stationary, fun _ _ => rfl,
    fun s => (stationary_deriv s).hasFDerivAt.differentiableAt, stationary_schrodinger, ?_⟩
  dsimp only
  let N : ℝ → ℝ := fun s => ∫ x : ℝ, ‖stationary s x‖ ^ 2
  let X : ℝ → ℝ := fun s => ∫ x : ℝ, x * ‖stationary s x‖ ^ 2
  let P : ℝ → ℂ := fun s => ∫ x : ℝ, star (stationary s x) *
    momentumOperator.op ⟨(stationary s : ℝ → ℂ), (stationary s).differentiable⟩ x
  have hψ : Differentiable ℝ stationary := fun s => (stationary_deriv s).hasFDerivAt.differentiableAt
  have hV : Function.HasTemperateGrowth (fun x : ℝ => 2 * x ^ 2) := by fun_prop
  obtain ⟨-, -, -, hPt⟩ := WantedExt.Physics.ehrenfest_relations 1 1 (by norm_num)
    (by norm_num) _ hV stationary hψ stationary_schrodinger
  have hN : ∀ s, N s = ∫ x : ℝ, ‖gaussian x‖ ^ 2 := by
    intro s
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun x => by
      simp only [stationary, smul_apply, norm_smul, phase_norm, one_mul])
  have hX : ∀ s, X s = X 0 := by
    intro s
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun x => by dsimp only; rw [stationary_norm, stationary_norm])
  have hXzero : ∀ s, HasDerivAt X 0 s := by
    intro s
    convert hasDerivAt_const s (X 0) using 1
    exact funext hX
  have hPzero : ∀ s, P s = 0 := by
    intro s
    have hd : HasDerivAt X (P s).re s := by simpa [P, X] using (hPt s).2.2.2.1
    have hre := hd.unique (hXzero s)
    apply Complex.ext
    · simpa using hre
    · simpa [P] using (hPt s).1
  have hPderiv : HasDerivAt P 0 t := by
    convert hasDerivAt_const t (0 : ℂ) using 1
    exact funext hPzero
  have hd : HasDerivAt P (-((∫ x : ℝ, deriv (fun y : ℝ => 2 * y ^ 2) x *
      ‖stationary t x‖ ^ 2) : ℝ) : ℂ) t := by simpa [P] using (hPt t).2.2.2.2
  have hforce := hd.unique hPderiv
  have hforce' : (∫ x : ℝ, deriv (fun y : ℝ => 2 * y ^ 2) x *
      ‖stationary t x‖ ^ 2) = 0 := by
    exact_mod_cast neg_eq_zero.mp hforce
  refine ⟨by change 0 < N t; rw [hN]; exact gaussian_norm_positive, by change N t = N 0; rw [hN t, hN 0], hPzero t,
    ?_, ?_, ?_, ?_, hforce'⟩
  · simpa [X] using (hPt t).2.1
  · exact (hPt t).2.2.1
  · simpa [X, P] using (hPt t).2.2.2.1
  · simpa [P] using (hPt t).2.2.2.2

end PhyslibExtTest.Quantum.EhrenfestRelations
