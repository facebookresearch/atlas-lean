/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Ecology.FearRefugeAdditionalFood
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Tests for the predator–prey model with fear, prey refuge and additional food, at the
source's Table 1 parameters (where `ū = 19` and `s = 11/20`) and at two variants, one with a small
conversion coefficient `c = 1/10` and one with `A = 275`: the standing assumptions hold, `E₀` is
unstable, `E₁` is unstable at Table 1 but locally exponentially stable with `c = 1/10`, no
prey-free equilibrium exists at Table 1 since `μ₁ s = 11/200` exceeds `c a η A = 81/2500`, and
with `A = 275` the prey-free state is `E₂ = (0, 10)`, which is locally exponentially stable.

For the spatial and nonlocal models: the top-hat kernel of range `2` is a kernel of nonlocal fear
of range `2` but not of range `1`, and functions that break only the integral or only the sign
condition are not; at parameters with fourteen distinct values, none of them `1`, the nonlocal
reaction terms put the fear density only in the fear term; explicit solutions pin the fear density
in the nonlocal model (with the zero kernel, prey grow at the rate `r`, not `r / (1 + ω v)`) and
each diffusion coefficient in both models (`e^{λ t} cos (2 x)` profiles with `d₁ = 1/3 ≠ d₂ = 5`);
at Table 1 the constant densities `E₁ = (19, 0)` solve both models while `(1, 1)` solves neither;
the fear density reads the kernel at `x - y`; and the periodicity of each species is pinned in
both models: with the period `1` in place of `π` the profiles solve neither model, and on `ℝ²` a
profile in the second coordinate solves the spatial model with the periods `(3, π)` but not with
`(π, 1)`. -/

@[expose] public section

namespace DomainsTest.Biology.Ecology.FearRefugeAdditionalFood

open Domains.Biology.Ecology.FearRefugeAdditionalFood MathlibExt.Analysis.ODE

/-- **Table 1 parameters.** `r = 1`, `ω = 10`, `a = 0.36`, `m = 0.42`, `b = 0.5`, `α = 0.5`,
`η = 0.05`, `A = 2`, `d = 0.05`, `p = 0.05`, `c = 0.9`, `l = 0.005`, `μ₁ = 0.1`, `μ₂ = 0.05`.

Source: S. Saha, S. Pal and R. Melnik, arXiv:2310.01392v3, Table 1. -/
noncomputable def table1 : Params :=
  { r := 1, d := 0.05, p := 0.05, a := 0.36, m := 0.42, b := 0.5, α := 0.5, η := 0.05, A := 2,
    c := 0.9, μ₁ := 0.1, μ₂ := 0.05, ω := 10, l := 0.005 }

private theorem table1_admissible : table1.Admissible := by
  constructor <;> norm_num [table1]

private theorem table1_uBar : table1.uBar = 19 := by norm_num [Params.uBar, table1]

private theorem table1_s : table1.s = 11 / 20 := by norm_num [Params.s, table1]

example : ¬ IsLyapunovStable table1.field Params.e₀ :=
  Params.not_isLyapunovStable_e₀ table1_admissible

-- At Table 1 the predator invades the predator-free state: `μ₁ s - c a η A = 0.0226` is less
-- than `(c a - μ₁) (1 - m) ū = 2.46848`, and `a = 0.36` exceeds `a_TC₁`.
example : ¬ IsLyapunovStable table1.field table1.e₁ :=
  (Params.e₁_stability table1_admissible).2.1 (by
    rw [table1_uBar, table1_s]
    norm_num [table1])

example : table1.aTC₁ < table1.a := by
  have h := (Params.e₁_stability table1_admissible).2.2.1
  by_contra hle
  rcases (not_lt.1 hle).lt_or_eq with hlt | heq
  · have := h.1 hlt
    rw [table1_uBar, table1_s] at this
    norm_num [table1] at this
  · rw [Params.aTC₁, table1_uBar, table1_s] at heq
    norm_num [table1] at heq

-- No prey-free equilibrium at Table 1: `μ₁ s = 0.055` is not below `c a η A = 0.0324`.
example : ¬ ∃ v, 0 < v ∧ table1.field ![0, v] = 0 := by
  rw [(Params.preyFree table1_admissible).1, table1_s]
  norm_num [table1]

/-- Table 1 with `c = 0.1`, so that `c a = 0.036 < μ₁`. -/
noncomputable def lowConversion : Params := { table1 with c := 0.1 }

-- With `c = 0.1`, `(c a - μ₁) (1 - m) ū < 0 < μ₁ s - c a η A`, so `E₁` is locally exponentially
-- stable.
example : IsLocallyExponentiallyStable lowConversion.field lowConversion.e₁ := by
  have hP : lowConversion.Admissible := by
    constructor <;> norm_num [lowConversion, table1]
  refine (Params.e₁_stability hP).1 ?_
  have hu : lowConversion.uBar = 19 := by norm_num [Params.uBar, lowConversion, table1]
  have hs : lowConversion.s = 11 / 20 := by norm_num [Params.s, lowConversion, table1]
  rw [hu, hs]
  norm_num [lowConversion, table1]

/-- Table 1 with `A = 275`, so that `μ₁ s = 0.7375 < c a η A = 4.455`. -/
noncomputable def moreFood : Params := { table1 with A := 275 }

private theorem moreFood_admissible : moreFood.Admissible := by
  constructor <;> norm_num [moreFood, table1]

private theorem moreFood_exists :
    moreFood.μ₁ * moreFood.s < moreFood.c * moreFood.a * moreFood.η * moreFood.A := by
  norm_num [Params.s, moreFood, table1]

-- With `A = 275`, a prey-free equilibrium exists.
example : ∃ v, 0 < v ∧ moreFood.field ![0, v] = 0 :=
  (Params.preyFree moreFood_admissible).1.2 moreFood_exists

-- It is `(0, 10)`: `c a η A · 10 / (s + 10 l) = 44.55 / 7.425 = 6 = 10 μ₁ + 100 μ₂`.
private theorem moreFood_field : moreFood.field ![0, 10] = 0 := by
  funext i
  fin_cases i <;> norm_num [Params.field, Params.den, Params.s, moreFood, table1]

-- So `ṽ = 10`, where the stability expression is positive and `E₂` is locally exponentially
-- stable.
example : IsLocallyExponentiallyStable moreFood.field moreFood.e₂ := by
  have hv : moreFood.vTilde = 10 :=
    (((Params.preyFree moreFood_admissible).2 moreFood_exists).2.2 10 (by norm_num)
      moreFood_field).symm
  refine (Params.e₂_stability moreFood_admissible moreFood_exists).1 ?_
  rw [hv]
  norm_num [Params.e₂Expr, Params.s, moreFood, table1]

/-! ### The spatial and nonlocal models -/

/-- **Top-hat kernel of range `δ`**, the source's kernel: `1 / (2 δ)` on `[-δ, δ]`, `0` elsewhere.
Source: S. Saha, S. Pal and R. Melnik, arXiv:2310.01392v3: §2.2 (p. 6) names the top-hat kernel,
and Appendix B (p. 25) uses its Fourier factor `sin (k δ) / (k δ)`, that of this form. -/
noncomputable def topHat (δ : ℝ) : ℝ → ℝ :=
  (Set.Icc (-δ) δ).indicator fun _ => 1 / (2 * δ)

private theorem integral_topHat {δ : ℝ} (hδ : 0 < δ) : ∫ y, topHat δ y = 1 := by
  rw [topHat, MeasureTheory.integral_indicator measurableSet_Icc, MeasureTheory.setIntegral_const,
    Real.volume_real_Icc_of_le (by linarith), smul_eq_mul]
  field_simp
  ring

private theorem topHat_nonneg {δ : ℝ} (hδ : 0 < δ) (y : ℝ) : 0 ≤ topHat δ y :=
  Set.indicator_nonneg (fun _ _ => by positivity) y

private theorem topHat_of_lt {δ y : ℝ} (hy : δ < |y|) : topHat δ y = 0 :=
  Set.indicator_of_notMem (fun h => by
    rw [Set.mem_Icc] at h
    exact absurd (abs_le.2 h) (not_le.2 hy)) _

-- The top-hat kernel of range `2` is a kernel of nonlocal fear of range `2`.
example : IsFearKernel 2 (topHat 2) :=
  ⟨topHat_nonneg two_pos, fun _ => topHat_of_lt, integral_topHat two_pos⟩

-- It is not one of range `1`: it is positive at `3/2`.
example : ¬ IsFearKernel 1 (topHat 2) := fun h => by
  have h32 := h.2.1 (3 / 2) (by norm_num [abs_of_pos])
  norm_num [topHat, Set.indicator_of_mem (show (3 / 2 : ℝ) ∈ Set.Icc (-2) 2 by norm_num)] at h32

-- Twice the top-hat kernel is nonnegative and vanishes outside `[-2, 2]`, but has integral `2`.
example : ¬ IsFearKernel 2 (fun y => 2 * topHat 2 y) := fun h => by
  have h2 := h.2.2
  rw [MeasureTheory.integral_const_mul, integral_topHat two_pos] at h2
  norm_num at h2

-- `2 φ₁ - φ₂`, with `φ_δ` the top-hat kernel of range `δ`, vanishes outside `[-2, 2]` and has
-- integral `1`, but it is `-1/4` at `3/2`.
private theorem integral_sub_topHat : ∫ y, (2 * topHat 1 y - topHat 2 y) = 1 := by
  have hi : ∀ {δ : ℝ}, 0 < δ → MeasureTheory.Integrable (topHat δ) := fun hδ =>
    MeasureTheory.Integrable.of_integral_ne_zero (by rw [integral_topHat hδ]; norm_num)
  rw [MeasureTheory.integral_sub ((hi one_pos).const_mul 2) (hi two_pos),
    MeasureTheory.integral_const_mul, integral_topHat one_pos, integral_topHat two_pos]
  norm_num

example : (∀ y, 2 < |y| → 2 * topHat 1 y - topHat 2 y = 0) ∧
    ∫ y, (2 * topHat 1 y - topHat 2 y) = 1 :=
  ⟨fun y hy => by rw [topHat_of_lt (by linarith), topHat_of_lt hy]; ring, integral_sub_topHat⟩

example : ¬ IsFearKernel 2 (fun y => 2 * topHat 1 y - topHat 2 y) := fun h => by
  have h32 := h.1 (3 / 2)
  dsimp only at h32
  rw [topHat_of_lt (by norm_num [abs_of_pos]),
    topHat, Set.indicator_of_mem (show (3 / 2 : ℝ) ∈ Set.Icc (-2) 2 by norm_num)] at h32
  norm_num at h32

/-- Parameters with fourteen distinct values, none of them `1`: `r = 2`, `d = 1/10`, `p = 1/5`,
`a = 3/10`, `m = 2/5`, `b = 1/2`, `α = 3/4`, `η = 1/20`, `A = 4`, `c = 9/10`, `μ₁ = 1/7`,
`μ₂ = 1/9`, `ω = 3`, `l = 1/50`; then `s = 13/20`. -/
noncomputable def distinct : Params :=
  { r := 2, d := 1 / 10, p := 1 / 5, a := 3 / 10, m := 2 / 5, b := 1 / 2, α := 3 / 4,
    η := 1 / 20, A := 4, c := 9 / 10, μ₁ := 1 / 7, μ₂ := 1 / 9, ω := 3, l := 1 / 50 }

-- At the state `(3, 2)`, where `D = s + (1 - m) 3 + 2 l = 249/100`, the prey's reaction term is
-- `6/16 - 3/10 - 9/5 - 36/83 = -7167/3320` when the prey responds to the predator density `5`,
-- while the predation term keeps the local density `2`; the predator's reaction term is
-- `36/83 - 2/7 - 4/9`.
example : distinct.nonlocalField ![3, 2] 5 = ![-7167 / 3320, -1550 / 5229] := by
  funext i
  fin_cases i <;> norm_num [Params.nonlocalField, Params.field, Params.den, Params.s, distinct]

-- With the local density `2` the prey's reaction term is the kinetics' `6/7 - 3/10 - 9/5 - 36/83`.
example : distinct.nonlocalField ![3, 2] 2 0 = -9741 / 5810 ∧
    distinct.field ![3, 2] 0 = -9741 / 5810 := by
  constructor <;> norm_num [Params.nonlocalField, Params.field, Params.den, Params.s, distinct]

-- The second derivative of `c cos (k x)` in `x`.
private theorem iteratedDeriv_two_cos (c k x : ℝ) :
    iteratedDeriv 2 (fun y => c * Real.cos (k * y)) x = -(k ^ 2) * (c * Real.cos (k * x)) := by
  have h1 : deriv (fun y => c * Real.cos (k * y)) = fun y => -(c * k) * Real.sin (k * y) := by
    funext y
    rw [(((hasDerivAt_id' y).const_mul k).cos.const_mul c).deriv]
    ring
  have h2 : deriv (fun y => -(c * k) * Real.sin (k * y)) x = -(k ^ 2) * (c * Real.cos (k * x)) := by
    rw [(((hasDerivAt_id' x).const_mul k).sin.const_mul (-(c * k))).deriv]
    ring
  rw [iteratedDeriv_succ, iteratedDeriv_one, h1, h2]

-- The predator density `0` has fear density `0`.
private theorem fearDensity_zero (φ : ℝ → ℝ) (x : ℝ) : fearDensity φ (fun _ => 0) x = 0 := by
  simp [fearDensity_apply]

/-- `distinct` without predation, prey deaths and competition, and predator deaths: `a = d = p =
μ₁ = μ₂ = 0`. -/
noncomputable def growthOnly : Params :=
  { distinct with a := 0, d := 0, p := 0, μ₁ := 0, μ₂ := 0 }

-- With the zero kernel the prey responds to the predator density `0`, so with predators fixed at
-- `2` the prey grow as `e^{2 t}`, at the rate `r = 2`, not at `r / (1 + 2 ω) = 2/7`.
example : growthOnly.IsNonlocalSolution (1 / 3) 5 1 0 (fun t _ => Real.exp (2 * t))
    (fun _ _ => 2) := by
  refine ⟨fun _ _ => ⟨fun _ => rfl, fun _ => rfl⟩,
    (Real.contDiff_exp.comp (contDiff_const.mul contDiff_fst)).contDiffOn, contDiffOn_const,
    fun _ _ => ⟨contDiff_const, contDiff_const⟩, fun t _ x => ⟨?_, ?_⟩⟩
  · have hw : fearDensity 0 (fun _ => (2 : ℝ)) x = 0 := by simp [fearDensity_apply]
    convert ((hasDerivAt_id' t).const_mul 2).exp using 1
    simp only [iteratedDeriv_const, hw]
    norm_num [Params.nonlocalField, growthOnly, distinct]
    ring
  · convert hasDerivAt_const t (2 : ℝ) using 1
    norm_num [iteratedDeriv_const, Params.nonlocalField, Params.field, growthOnly, distinct]

/-- `distinct` without prey competition, `p = 0`. -/
noncomputable def noCompetition : Params := { distinct with p := 0 }

-- Without predators and prey competition the prey equation is `u_t = d₁ u_xx + (r - d) u`, so
-- `u = e^{λ t} cos (2 x)` with `λ = r - d - 4 d₁ = 17/30` solves the nonlocal model with
-- `d₁ = 1/3` (and would not with `d₂ = 5` in its place).
example : noCompetition.IsNonlocalSolution (1 / 3) 5 Real.pi (topHat 2)
    (fun t x => Real.exp (17 / 30 * t) * Real.cos (2 * x)) (fun _ _ => 0) := by
  refine ⟨fun _ _ => ⟨fun x => ?_, fun _ => rfl⟩,
    ((Real.contDiff_exp.comp (contDiff_const.mul contDiff_fst)).mul
      (Real.contDiff_cos.comp (contDiff_const.mul contDiff_snd))).contDiffOn, contDiffOn_const,
    fun _ _ => ⟨contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)),
      contDiff_const⟩, fun t _ x => ⟨?_, ?_⟩⟩
  · simp only
    rw [show 2 * (x + Real.pi) = 2 * x + 2 * Real.pi by ring, Real.cos_add_two_pi]
  · convert (((hasDerivAt_id' t).const_mul (17 / 30)).exp.mul_const (Real.cos (2 * x))) using 1
    simp only [iteratedDeriv_two_cos, fearDensity_zero]
    norm_num [Params.nonlocalField, Params.den, Params.s, noCompetition, distinct]
    ring
  · convert hasDerivAt_const t (0 : ℝ) using 1
    norm_num [iteratedDeriv_const, Params.nonlocalField, Params.field, Params.den, Params.s,
      noCompetition, distinct]

/-- `distinct` without predator interference and competition, `l = μ₂ = 0`. -/
noncomputable def noInterference : Params := { distinct with l := 0, μ₂ := 0 }

-- Without prey the predator equation is `v_t = d₂ v_xx + (c a η A / s - μ₁) v`, with
-- `c a η A / s - μ₁ = 27/325 - 1/7 = -136/2275`, so `v = e^{κ t} cos (2 x)` with
-- `κ = -136/2275 - 4 d₂` solves the nonlocal model with `d₂ = 5` (and would not with `d₁ = 1/3`).
example : noInterference.IsNonlocalSolution (1 / 3) 5 Real.pi (topHat 2) (fun _ _ => 0)
    (fun t x => Real.exp ((-136 / 2275 - 20) * t) * Real.cos (2 * x)) := by
  refine ⟨fun _ _ => ⟨fun _ => rfl, fun x => ?_⟩, contDiffOn_const,
    ((Real.contDiff_exp.comp (contDiff_const.mul contDiff_fst)).mul
      (Real.contDiff_cos.comp (contDiff_const.mul contDiff_snd))).contDiffOn,
    fun _ _ => ⟨contDiff_const,
      contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))⟩,
    fun t _ x => ⟨?_, ?_⟩⟩
  · simp only
    rw [show 2 * (x + Real.pi) = 2 * x + 2 * Real.pi by ring, Real.cos_add_two_pi]
  · convert hasDerivAt_const t (0 : ℝ) using 1
    norm_num [iteratedDeriv_const, Params.nonlocalField, Params.den, Params.s, noInterference,
      distinct]
  · convert (((hasDerivAt_id' t).const_mul (-136 / 2275 - 20)).exp.mul_const
      (Real.cos (2 * x))) using 1
    simp only [iteratedDeriv_two_cos]
    norm_num [Params.nonlocalField, Params.field, Params.den, Params.s, noInterference, distinct]
    ring

-- On `EuclideanSpace ℝ (Fin n)`, the Laplacian of `x ↦ g (x j)` is `g''` at `x j`.
private theorem laplacian_comp_apply {n : ℕ} (j : Fin n) {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g)
    (x : EuclideanSpace ℝ (Fin n)) :
    Laplacian.laplacian (fun y : EuclideanSpace ℝ (Fin n) => g (y j)) x =
      iteratedDeriv 2 g (x j) := by
  have hf : (fun y : EuclideanSpace ℝ (Fin n) => g (y j)) =
      g ∘ (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) := rfl
  rw [hf, InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _
    (EuclideanSpace.basisFun (Fin n) ℝ)]
  simp only [(EuclideanSpace.proj j).iteratedFDeriv_comp_right hg x le_rfl,
    ContinuousMultilinearMap.compContinuousLinearMap_apply,
    iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod]
  simp [PiLp.single_apply, Fin.prod_univ_two]

private theorem cos_two_mul_add_pi (x : ℝ) : Real.cos (2 * (x + Real.pi)) = Real.cos (2 * x) := by
  rw [show 2 * (x + Real.pi) = 2 * x + 2 * Real.pi by ring, Real.cos_add_two_pi]

-- In the spatial model on `ℝ¹`, with predators absent and `p = 0`, `u = e^{λ t} cos (2 x₀)` with
-- `λ = r - d - 4 d₁ = 17/30` is a solution with `d₁ = 1/3` and period `π`.
example : noCompetition.IsSpatialSolution (n := 1) (1 / 3) 5 ![Real.pi]
    (fun t x => Real.exp (17 / 30 * t) * Real.cos (2 * x 0)) (fun _ _ => 0) := by
  have hproj : ∀ {k : WithTop ℕ∞}, ContDiff ℝ k (fun y : EuclideanSpace ℝ (Fin 1) => y 0) :=
    contDiff_piLp_apply 2
  refine ⟨fun _ _ x i => ⟨?_, rfl⟩,
    ((Real.contDiff_exp.comp (contDiff_const.mul contDiff_fst)).mul
      (Real.contDiff_cos.comp (contDiff_const.mul
        (hproj.comp contDiff_snd)))).contDiffOn,
    contDiffOn_const,
    fun _ _ => ⟨contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul hproj)),
      contDiff_const⟩, fun t _ x => ⟨?_, ?_⟩⟩
  · fin_cases i
    simp [cos_two_mul_add_pi]
  · have hL : Laplacian.laplacian
        (fun y : EuclideanSpace ℝ (Fin 1) => Real.exp (17 / 30 * t) * Real.cos (2 * y 0)) x =
        -(2 ^ 2) * (Real.exp (17 / 30 * t) * Real.cos (2 * x 0)) := by
      rw [laplacian_comp_apply 0 (g := fun y => Real.exp (17 / 30 * t) * Real.cos (2 * y))
        (contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))),
        iteratedDeriv_two_cos]
    convert (((hasDerivAt_id' t).const_mul (17 / 30)).exp.mul_const (Real.cos (2 * x 0))) using 1
    simp only [hL]
    norm_num [Params.field, Params.den, Params.s, noCompetition, distinct]
    ring
  · convert hasDerivAt_const t (0 : ℝ) using 1
    norm_num [InnerProductSpace.laplacian_const, Params.field, Params.den, Params.s, noCompetition,
      distinct]

-- In the spatial model on `ℝ¹`, without prey, `v = e^{κ t} cos (2 x₀)` with
-- `κ = -136/2275 - 4 d₂` is a solution with `d₂ = 5`.
example : noInterference.IsSpatialSolution (n := 1) (1 / 3) 5 ![Real.pi] (fun _ _ => 0)
    (fun t x => Real.exp ((-136 / 2275 - 20) * t) * Real.cos (2 * x 0)) := by
  have hproj : ∀ {k : WithTop ℕ∞}, ContDiff ℝ k (fun y : EuclideanSpace ℝ (Fin 1) => y 0) :=
    contDiff_piLp_apply 2
  refine ⟨fun _ _ x i => ⟨rfl, ?_⟩, contDiffOn_const,
    ((Real.contDiff_exp.comp (contDiff_const.mul contDiff_fst)).mul
      (Real.contDiff_cos.comp (contDiff_const.mul
        (hproj.comp contDiff_snd)))).contDiffOn,
    fun _ _ => ⟨contDiff_const,
      contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul hproj))⟩,
    fun t _ x => ⟨?_, ?_⟩⟩
  · fin_cases i
    simp [cos_two_mul_add_pi]
  · convert hasDerivAt_const t (0 : ℝ) using 1
    norm_num [InnerProductSpace.laplacian_const, Params.field, Params.den, Params.s,
      noInterference, distinct]
  · have hL : Laplacian.laplacian (fun y : EuclideanSpace ℝ (Fin 1) =>
          Real.exp ((-136 / 2275 - 20) * t) * Real.cos (2 * y 0)) x =
        -(2 ^ 2) * (Real.exp ((-136 / 2275 - 20) * t) * Real.cos (2 * x 0)) := by
      rw [laplacian_comp_apply 0
          (g := fun y => Real.exp ((-136 / 2275 - 20) * t) * Real.cos (2 * y))
          (contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))),
        iteratedDeriv_two_cos]
    convert (((hasDerivAt_id' t).const_mul (-136 / 2275 - 20)).exp.mul_const
      (Real.cos (2 * x 0))) using 1
    simp only [hL]
    norm_num [Params.field, Params.den, Params.s, noInterference, distinct]
    ring

private theorem table1_field_e₁ : table1.field ![19, 0] = 0 := by
  funext i
  fin_cases i <;> norm_num [Params.field, Params.den, Params.s, table1]

-- At Table 1, `E₁ = (19, 0)` is an equilibrium of the kinetics, so the constant densities
-- `(19, 0)` solve the spatial model on `ℝ²` and the nonlocal model with the top-hat kernel of
-- range `2`.
example : table1.IsSpatialSolution (n := 2) (1 / 100) 1 ![10, 20] (fun _ _ => 19)
    (fun _ _ => 0) :=
  ((Params.homogeneous_steadyState_iff (integral_topHat two_pos) 19 0).1 2 _ _ _).2
    table1_field_e₁

example : table1.IsNonlocalSolution (1 / 100) 1 10 (topHat 2) (fun _ _ => 19) (fun _ _ => 0) :=
  ((Params.homogeneous_steadyState_iff (integral_topHat two_pos) 19 0).2 _ _ _).2 table1_field_e₁

-- At `(1, 1)` the prey's reaction term is `1/11 - 1/20 - 1/20 - 0.2088/1.1450 = -24103/124850`, so
-- the constant densities `(1, 1)` solve neither model.
private theorem table1_field_one : table1.field ![1, 1] 0 = -24103 / 124850 := by
  norm_num [Params.field, Params.den, Params.s, table1]

example : ¬ table1.IsSpatialSolution (n := 2) (1 / 100) 1 ![10, 20] (fun _ _ => 1)
    (fun _ _ => 1) := by
  rw [(Params.homogeneous_steadyState_iff (integral_topHat two_pos) 1 1).1 2 _ _ _]
  intro h
  have h0 := congrFun h 0
  rw [table1_field_one] at h0
  norm_num at h0

example : ¬ table1.IsNonlocalSolution (1 / 100) 1 10 (topHat 2) (fun _ _ => 1) (fun _ _ => 1) := by
  rw [(Params.homogeneous_steadyState_iff (integral_topHat two_pos) 1 1).2 _ _ _]
  intro h
  have h0 := congrFun h 0
  rw [table1_field_one] at h0
  norm_num at h0

-- The fear density reads the kernel at `x - y`: with `φ` the indicator of `[0, 1]` and the
-- predator density `w(y) = y`, the density at `0` is `∫_{-1}^{0} y dy = -1/2`, where reading
-- `φ (y - x)` would give `∫_0^1 y dy = 1/2`.
example : fearDensity ((Set.Icc 0 1).indicator 1) (fun y => y) 0 = -1 / 2 := by
  have h : (fun y : ℝ => (Set.Icc (0 : ℝ) 1).indicator 1 (0 - y) * y) =
      (Set.Icc (-1 : ℝ) 0).indicator fun y => y := by
    funext y
    by_cases hy : y ∈ Set.Icc (-1 : ℝ) 0
    · have hy' : 0 - y ∈ Set.Icc (0 : ℝ) 1 := by
        rw [Set.mem_Icc] at hy ⊢
        constructor <;> linarith
      rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy', Pi.one_apply, one_mul]
    · have hy' : 0 - y ∉ Set.Icc (0 : ℝ) 1 := fun h' => hy (by
        rw [Set.mem_Icc] at h' ⊢
        constructor <;> linarith)
      rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy', zero_mul]
  rw [fearDensity_apply, h, MeasureTheory.integral_indicator measurableSet_Icc,
    MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num),
    integral_id]
  norm_num

-- `cos 2 ≠ 1`, so `1` is no period of `cos (2 x)`.
private theorem cos_two_ne_one : Real.cos 2 ≠ 1 := by
  rw [Ne, Real.cos_eq_one_iff_of_lt_of_lt (by linarith [Real.two_le_pi])
    (by linarith [Real.two_le_pi])]
  norm_num

-- Periodicity: with the period `1` in place of `π`, the profiles above solve neither model.
example : ¬ noCompetition.IsSpatialSolution (n := 1) (1 / 3) 5 ![1]
    (fun t x => Real.exp (17 / 30 * t) * Real.cos (2 * x 0)) (fun _ _ => 0) := fun h => by
  have h1 := (h.1 1 one_pos 0 0).1
  simp at h1
  exact cos_two_ne_one h1

example : ¬ noInterference.IsSpatialSolution (n := 1) (1 / 3) 5 ![1] (fun _ _ => 0)
    (fun t x => Real.exp ((-136 / 2275 - 20) * t) * Real.cos (2 * x 0)) := fun h => by
  have h1 := (h.1 1 one_pos 0 0).2
  simp at h1
  exact cos_two_ne_one h1

example : ¬ noCompetition.IsNonlocalSolution (1 / 3) 5 1 (topHat 2)
    (fun t x => Real.exp (17 / 30 * t) * Real.cos (2 * x)) (fun _ _ => 0) := fun h => by
  have h1 := (h.1 1 one_pos).1 0
  simp at h1
  exact cos_two_ne_one h1

example : ¬ noInterference.IsNonlocalSolution (1 / 3) 5 1 (topHat 2) (fun _ _ => 0)
    (fun t x => Real.exp ((-136 / 2275 - 20) * t) * Real.cos (2 * x)) := fun h => by
  have h1 := (h.1 1 one_pos).2 0
  simp at h1
  exact cos_two_ne_one h1

-- On `ℝ²`, the prey profile `e^{λ t} cos (2 x₁)`, which depends only on the second coordinate, is a
-- solution with the periods `(3, π)`, but not with `(π, 1)`: the period of the `i`-th coordinate is
-- `L i`.
example : noCompetition.IsSpatialSolution (n := 2) (1 / 3) 5 ![3, Real.pi]
    (fun t x => Real.exp (17 / 30 * t) * Real.cos (2 * x 1)) (fun _ _ => 0) := by
  have hproj : ∀ {k : WithTop ℕ∞}, ContDiff ℝ k (fun y : EuclideanSpace ℝ (Fin 2) => y 1) :=
    contDiff_piLp_apply 2
  refine ⟨fun _ _ x i => ⟨?_, rfl⟩,
    ((Real.contDiff_exp.comp (contDiff_const.mul contDiff_fst)).mul
      (Real.contDiff_cos.comp (contDiff_const.mul (hproj.comp contDiff_snd)))).contDiffOn,
    contDiffOn_const,
    fun _ _ => ⟨contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul hproj)),
      contDiff_const⟩, fun t _ x => ⟨?_, ?_⟩⟩
  · fin_cases i
    · simp
    · simp [cos_two_mul_add_pi]
  · have hL : Laplacian.laplacian
        (fun y : EuclideanSpace ℝ (Fin 2) => Real.exp (17 / 30 * t) * Real.cos (2 * y 1)) x =
        -(2 ^ 2) * (Real.exp (17 / 30 * t) * Real.cos (2 * x 1)) := by
      rw [laplacian_comp_apply 1 (g := fun y => Real.exp (17 / 30 * t) * Real.cos (2 * y))
        (contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))),
        iteratedDeriv_two_cos]
    convert (((hasDerivAt_id' t).const_mul (17 / 30)).exp.mul_const (Real.cos (2 * x 1))) using 1
    simp only [hL]
    norm_num [Params.field, Params.den, Params.s, noCompetition, distinct]
    ring
  · convert hasDerivAt_const t (0 : ℝ) using 1
    norm_num [InnerProductSpace.laplacian_const, Params.field, Params.den, Params.s, noCompetition,
      distinct]

example : ¬ noCompetition.IsSpatialSolution (n := 2) (1 / 3) 5 ![Real.pi, 1]
    (fun t x => Real.exp (17 / 30 * t) * Real.cos (2 * x 1)) (fun _ _ => 0) := fun h => by
  have h1 := (h.1 1 one_pos 0 1).1
  simp at h1
  exact cos_two_ne_one h1

end DomainsTest.Biology.Ecology.FearRefugeAdditionalFood
