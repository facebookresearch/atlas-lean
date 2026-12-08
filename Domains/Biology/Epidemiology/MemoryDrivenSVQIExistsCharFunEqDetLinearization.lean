/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.MemoryDrivenSVQI
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Notation.Pi.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Ext
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Characteristic function of the linearization at an endemic equilibrium

This module proves
`WantedExt.Biology.Epidemiology.MemoryDrivenSVQIWanted.exists_charFun_eq_det_linearization`:
for admissible parameters and an endemic equilibrium, there are real coefficients `c`,
independent of the window `L` and delay `T`, with `charFun c L T ζ = det (ζ - J - k(ζ) b e₃ᵀ)`
for all `L`, `T` and `ζ`. The proof shows the infected component of the memory derivative
vanishes (`b 3 = 0`, since the `I`-component of `field` is independent of the memory) and
expands the 4×4 determinant along its last column into 3×3 determinants, collecting the
monic quartic part and the quadratic delayed part with explicit real coefficients in the
Jacobian entries and `b`.

Source: M. Bouziane, S. Bercisse, A. Chekroun and S. Girel, *How delay, isolation and vaccination
shape epidemic waves: a bifurcation approach in mathematical epidemiology*, arXiv:2603.24107v1
(2026), Section 6, (6) with the kernel (7).
-/

@[expose] public section

namespace Domains.Biology.Epidemiology.MemoryDrivenSVQIExistsCharFunEqDetLinearization

open Domains.Biology.Epidemiology.MemoryDrivenSVQI

private theorem b3_eq_zero (P : Params) (hP : P.Admissible) (x : Fin 4 → ℝ)
    (hx : IsEndemicEquilibrium P x) :
    deriv (fun m => field P m x) (x 3) 3 = 0 := by
  have hα : 0 < P.α := hP.α_pos
  have hx3 : 0 < x 3 := hx.2
  have hdiff : ∀ i, DifferentiableAt ℝ (fun m => (field P m x) i) (x 3) := by
    intro i
    fin_cases i
    · change DifferentiableAt ℝ (fun m => (field P m x) 0) (x 3)
      simp only [field, Matrix.cons_val_zero]
      fun_prop (discharger := positivity)
    · change DifferentiableAt ℝ (fun m => (field P m x) 1) (x 3)
      simp only [field, Matrix.cons_val_one, Matrix.cons_val_zero]
      fun_prop (discharger := positivity)
    · change DifferentiableAt ℝ (fun m => (field P m x) 2) (x 3)
      simp only [field, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
      fun_prop (discharger := positivity)
    · change DifferentiableAt ℝ (fun m => (field P m x) 3) (x 3)
      have hconst : (fun m => (field P m x) 3) =
          fun _ => P.β * x 0 * x 3 + P.σ * P.β * x 2 * x 3 - (P.γ + P.μ) * x 3 := by
        ext m
        simp [field]
      rw [hconst]
      exact differentiableAt_const _
  have hpi := deriv_pi hdiff
  have h3 : deriv (fun m => (field P m x) 3) (x 3) = 0 := by
    have hconst : (fun m => (field P m x) 3) =
        fun _ => P.β * x 0 * x 3 + P.σ * P.β * x 2 * x 3 - (P.γ + P.μ) * x 3 := by
      ext m
      simp [field]
    rw [hconst]
    exact deriv_const _ _
  calc deriv (fun m => field P m x) (x 3) 3
      = (fun i => deriv (fun m => (field P m x) i) (x 3)) 3 := by rw [hpi]
    _ = deriv (fun m => (field P m x) 3) (x 3) := rfl
    _ = 0 := h3

private noncomputable def mkCoeffs (J : Matrix (Fin 4) (Fin 4) ℝ) (b : Fin 4 → ℝ) :
    CharCoeffs where
  A₀ :=
    (J 0 3) * (J 1 2) * (J 2 1) * (J 3 0)
    - (J 0 3) * (J 1 2) * (J 2 0) * (J 3 1)
    - (J 0 3) * (J 1 1) * (J 2 2) * (J 3 0)
    + (J 0 3) * (J 1 1) * (J 2 0) * (J 3 2)
    + (J 0 3) * (J 1 0) * (J 2 2) * (J 3 1)
    - (J 0 3) * (J 1 0) * (J 2 1) * (J 3 2)
    - (J 0 2) * (J 1 3) * (J 2 1) * (J 3 0)
    + (J 0 2) * (J 1 3) * (J 2 0) * (J 3 1)
    + (J 0 2) * (J 1 1) * (J 2 3) * (J 3 0)
    - (J 0 2) * (J 1 1) * (J 2 0) * (J 3 3)
    - (J 0 2) * (J 1 0) * (J 2 3) * (J 3 1)
    + (J 0 2) * (J 1 0) * (J 2 1) * (J 3 3)
    + (J 0 1) * (J 1 3) * (J 2 2) * (J 3 0)
    - (J 0 1) * (J 1 3) * (J 2 0) * (J 3 2)
    - (J 0 1) * (J 1 2) * (J 2 3) * (J 3 0)
    + (J 0 1) * (J 1 2) * (J 2 0) * (J 3 3)
    + (J 0 1) * (J 1 0) * (J 2 3) * (J 3 2)
    - (J 0 1) * (J 1 0) * (J 2 2) * (J 3 3)
    - (J 0 0) * (J 1 3) * (J 2 2) * (J 3 1)
    + (J 0 0) * (J 1 3) * (J 2 1) * (J 3 2)
    + (J 0 0) * (J 1 2) * (J 2 3) * (J 3 1)
    - (J 0 0) * (J 1 2) * (J 2 1) * (J 3 3)
    - (J 0 0) * (J 1 1) * (J 2 3) * (J 3 2)
    + (J 0 0) * (J 1 1) * (J 2 2) * (J 3 3)
  A₁ :=
    (J 1 3) * (J 2 2) * (J 3 1)
    - (J 1 3) * (J 2 1) * (J 3 2)
    - (J 1 2) * (J 2 3) * (J 3 1)
    + (J 1 2) * (J 2 1) * (J 3 3)
    + (J 1 1) * (J 2 3) * (J 3 2)
    - (J 1 1) * (J 2 2) * (J 3 3)
    + (J 0 3) * (J 2 2) * (J 3 0)
    - (J 0 3) * (J 2 0) * (J 3 2)
    + (J 0 3) * (J 1 1) * (J 3 0)
    - (J 0 3) * (J 1 0) * (J 3 1)
    - (J 0 2) * (J 2 3) * (J 3 0)
    + (J 0 2) * (J 2 0) * (J 3 3)
    + (J 0 2) * (J 1 1) * (J 2 0)
    - (J 0 2) * (J 1 0) * (J 2 1)
    - (J 0 1) * (J 1 3) * (J 3 0)
    - (J 0 1) * (J 1 2) * (J 2 0)
    + (J 0 1) * (J 1 0) * (J 3 3)
    + (J 0 1) * (J 1 0) * (J 2 2)
    + (J 0 0) * (J 2 3) * (J 3 2)
    - (J 0 0) * (J 2 2) * (J 3 3)
    + (J 0 0) * (J 1 3) * (J 3 1)
    + (J 0 0) * (J 1 2) * (J 2 1)
    - (J 0 0) * (J 1 1) * (J 3 3)
    - (J 0 0) * (J 1 1) * (J 2 2)
  A₂ :=
    -(J 2 3) * (J 3 2)
    + (J 2 2) * (J 3 3)
    - (J 1 3) * (J 3 1)
    - (J 1 2) * (J 2 1)
    + (J 1 1) * (J 3 3)
    + (J 1 1) * (J 2 2)
    - (J 0 3) * (J 3 0)
    - (J 0 2) * (J 2 0)
    - (J 0 1) * (J 1 0)
    + (J 0 0) * (J 3 3)
    + (J 0 0) * (J 2 2)
    + (J 0 0) * (J 1 1)
  A₃ :=
    -(J 3 3)
    - (J 2 2)
    - (J 1 1)
    - (J 0 0)
  B₀ :=
    (J 1 2) * (J 2 1) * (J 3 0) * (b 0)
    - (J 1 2) * (J 2 0) * (J 3 1) * (b 0)
    - (J 1 1) * (J 2 2) * (J 3 0) * (b 0)
    + (J 1 1) * (J 2 0) * (J 3 2) * (b 0)
    + (J 1 0) * (J 2 2) * (J 3 1) * (b 0)
    - (J 1 0) * (J 2 1) * (J 3 2) * (b 0)
    - (J 0 2) * (J 2 1) * (J 3 0) * (b 1)
    + (J 0 2) * (J 2 0) * (J 3 1) * (b 1)
    + (J 0 2) * (J 1 1) * (J 3 0) * (b 2)
    - (J 0 2) * (J 1 0) * (J 3 1) * (b 2)
    + (J 0 1) * (J 2 2) * (J 3 0) * (b 1)
    - (J 0 1) * (J 2 0) * (J 3 2) * (b 1)
    - (J 0 1) * (J 1 2) * (J 3 0) * (b 2)
    + (J 0 1) * (J 1 0) * (J 3 2) * (b 2)
    - (J 0 0) * (J 2 2) * (J 3 1) * (b 1)
    + (J 0 0) * (J 2 1) * (J 3 2) * (b 1)
    + (J 0 0) * (J 1 2) * (J 3 1) * (b 2)
    - (J 0 0) * (J 1 1) * (J 3 2) * (b 2)
  B₁ :=
    (J 2 2) * (J 3 1) * (b 1)
    + (J 2 2) * (J 3 0) * (b 0)
    - (J 2 1) * (J 3 2) * (b 1)
    - (J 2 0) * (J 3 2) * (b 0)
    - (J 1 2) * (J 3 1) * (b 2)
    + (J 1 1) * (J 3 2) * (b 2)
    + (J 1 1) * (J 3 0) * (b 0)
    - (J 1 0) * (J 3 1) * (b 0)
    - (J 0 2) * (J 3 0) * (b 2)
    - (J 0 1) * (J 3 0) * (b 1)
    + (J 0 0) * (J 3 2) * (b 2)
    + (J 0 0) * (J 3 1) * (b 1)
  B₂ :=
    -(J 3 2) * (b 2)
    - (J 3 1) * (b 1)
    - (J 3 0) * (b 0)

private theorem det_eq (J : Matrix (Fin 4) (Fin 4) ℝ) (b : Fin 4 → ℝ) (hb : b 3 = 0)
    (ζ k : ℂ) :
    Matrix.det (ζ • (1 : Matrix (Fin 4) (Fin 4) ℂ) - J.map Complex.ofReal -
      k • Matrix.of (fun i j : Fin 4 => if j = 3 then ((b i : ℝ) : ℂ) else (0 : ℂ))) =
    ζ ^ 4 + ((mkCoeffs J b).A₃ : ℂ) * ζ ^ 3 + ((mkCoeffs J b).A₂ : ℂ) * ζ ^ 2 +
      ((mkCoeffs J b).A₁ : ℂ) * ζ + ((mkCoeffs J b).A₀ : ℂ) +
      (((mkCoeffs J b).B₂ : ℂ) * ζ ^ 2 + ((mkCoeffs J b).B₁ : ℂ) * ζ +
        ((mkCoeffs J b).B₀ : ℂ)) * k := by
  set N : Matrix (Fin 4) (Fin 4) ℂ :=
    ζ • (1 : Matrix (Fin 4) (Fin 4) ℂ) - J.map Complex.ofReal -
      k • Matrix.of (fun i j : Fin 4 => if j = 3 then ((b i : ℝ) : ℂ) else (0 : ℂ))
    with hNdef
  have hC0 : Fin.succAbove (3 : Fin 4) (0 : Fin 3) = 0 := by decide
  have hC1 : Fin.succAbove (3 : Fin 4) (1 : Fin 3) = 1 := by decide
  have hC2 : Fin.succAbove (3 : Fin 4) (2 : Fin 3) = 2 := by decide
  have h00 : Fin.succAbove (0 : Fin 4) (0 : Fin 3) = 1 := by decide
  have h01 : Fin.succAbove (0 : Fin 4) (1 : Fin 3) = 2 := by decide
  have h02 : Fin.succAbove (0 : Fin 4) (2 : Fin 3) = 3 := by decide
  have h10 : Fin.succAbove (1 : Fin 4) (0 : Fin 3) = 0 := by decide
  have h11 : Fin.succAbove (1 : Fin 4) (1 : Fin 3) = 2 := by decide
  have h12 : Fin.succAbove (1 : Fin 4) (2 : Fin 3) = 3 := by decide
  have h20 : Fin.succAbove (2 : Fin 4) (0 : Fin 3) = 0 := by decide
  have h21 : Fin.succAbove (2 : Fin 4) (1 : Fin 3) = 1 := by decide
  have h22 : Fin.succAbove (2 : Fin 4) (2 : Fin 3) = 3 := by decide
  have hN00 : N 0 0 = ζ - ((J 0 0 : ℝ) : ℂ) := by
    simp [hNdef, Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply, Matrix.of_apply]
  have hN01 : N 0 1 = -((J 0 1 : ℝ) : ℂ) := by
    simp [hNdef, Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply, Matrix.of_apply]
  have hN02 : N 0 2 = -((J 0 2 : ℝ) : ℂ) := by
    simp [hNdef, Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply, Matrix.of_apply]
  have hN03 : N 0 3 = -((J 0 3 : ℝ) : ℂ) - k * ((b 0 : ℝ) : ℂ) := by
    simp [hNdef, Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply, Matrix.of_apply]
  have hN10 : N 1 0 = -((J 1 0 : ℝ) : ℂ) := by
    simp [hNdef, Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply, Matrix.of_apply]
  have hN11 : N 1 1 = ζ - ((J 1 1 : ℝ) : ℂ) := by
    simp [hNdef, Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply, Matrix.of_apply]
  have hN12 : N 1 2 = -((J 1 2 : ℝ) : ℂ) := by
    simp [hNdef, Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply, Matrix.of_apply]
  have hN13 : N 1 3 = -((J 1 3 : ℝ) : ℂ) - k * ((b 1 : ℝ) : ℂ) := by
    simp [hNdef, Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply, Matrix.of_apply]
  have hN20 : N 2 0 = -((J 2 0 : ℝ) : ℂ) := by
    simp [hNdef, Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply, Matrix.of_apply]
  have hN21 : N 2 1 = -((J 2 1 : ℝ) : ℂ) := by
    simp [hNdef, Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply, Matrix.of_apply]
  have hN22 : N 2 2 = ζ - ((J 2 2 : ℝ) : ℂ) := by
    simp [hNdef, Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply, Matrix.of_apply]
  have hN23 : N 2 3 = -((J 2 3 : ℝ) : ℂ) - k * ((b 2 : ℝ) : ℂ) := by
    simp [hNdef, Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply, Matrix.of_apply]
  have hN30 : N 3 0 = -((J 3 0 : ℝ) : ℂ) := by
    simp [hNdef, Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply, Matrix.of_apply]
  have hN31 : N 3 1 = -((J 3 1 : ℝ) : ℂ) := by
    simp [hNdef, Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply, Matrix.of_apply]
  have hN32 : N 3 2 = -((J 3 2 : ℝ) : ℂ) := by
    simp [hNdef, Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply, Matrix.of_apply]
  have hN33 : N 3 3 = ζ - ((J 3 3 : ℝ) : ℂ) := by
    simp [hNdef, hb, Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply,
      Matrix.of_apply]
  have s0 : ((-1 : ℂ) ^ (((0 : Fin 4).val) + ((3 : Fin 4).val))) = -1 := by norm_num
  have s1 : ((-1 : ℂ) ^ (((1 : Fin 4).val) + ((3 : Fin 4).val))) = 1 := by norm_num
  have s2 : ((-1 : ℂ) ^ (((2 : Fin 4).val) + ((3 : Fin 4).val))) = -1 := by norm_num
  have s3 : ((-1 : ℂ) ^ (((3 : Fin 4).val) + ((3 : Fin 4).val))) = 1 := by norm_num
  have hdet := Matrix.det_succ_column N (3 : Fin 4)
  rw [hdet, Fin.sum_univ_four]
  simp only [s0, s1, s2, s3]
  simp only [Matrix.det_fin_three]
  simp only [Matrix.submatrix_apply, hC0, hC1, hC2, h00, h01, h02, h10, h11, h12, h20,
    h21, h22]
  simp only [hN00, hN01, hN02, hN03, hN10, hN11, hN12, hN13, hN20, hN21, hN22, hN23,
    hN30, hN31, hN32, hN33]
  simp only [mkCoeffs, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_neg,
    Complex.ofReal_sub]
  ring

/-- **The characteristic function of the linearization at an endemic equilibrium.** For admissible
parameters and an endemic equilibrium `x`, let `J` be the Jacobian of `field P (x 3)` at `x` and
`b = ∂ field P m x / ∂ m` at `m = x 3`. There are real coefficients `c`, independent of `L` and
`T`, such that `charFun c L T ζ = det (ζ - J - k(ζ) b e₃ᵀ)` for all `L`, `T` and `ζ`, where
`k(ζ) = (1 - e^(-ζ L)) / (ζ L) · e^(-ζ T)`, which for `L > 0`, `T ≥ 0` and `ζ ≠ 0` is the Laplace
transform of the uniform kernel, and `b e₃ᵀ` is the matrix whose prevalence column is `b` and whose
other entries vanish.

Source: Bouziane et al., arXiv:2603.24107v1 (2026), Section 6, (6) with the kernel (7). -/
public theorem exists_charFun_eq_det_linearization {P : Params} (hP : P.Admissible)
    {x : Fin 4 → ℝ} (hx : IsEndemicEquilibrium P x) :
    ∃ c : CharCoeffs, ∀ L T : ℝ, ∀ ζ : ℂ,
      charFun c L T ζ = Matrix.det (ζ • (1 : Matrix (Fin 4) (Fin 4) ℂ) -
        Matrix.of (fun i j => ((fderiv ℝ (field P (x 3)) x (Pi.single j 1) i : ℝ) : ℂ)) -
        ((1 - Complex.exp (-ζ * L)) / (ζ * L) * Complex.exp (-ζ * T)) •
          Matrix.of (fun i j => if j = 3 then ((deriv (fun m => field P m x) (x 3) i : ℝ) : ℂ)
            else 0)) := by
  set J : Matrix (Fin 4) (Fin 4) ℝ :=
    Matrix.of (fun i j => fderiv ℝ (field P (x 3)) x (Pi.single j 1) i) with hJdef
  set b : Fin 4 → ℝ := deriv (fun m => field P m x) (x 3) with hbdef
  have hb3 : b 3 = 0 := b3_eq_zero P hP x hx
  refine ⟨mkCoeffs J b, fun L T ζ => ?_⟩
  have hJeq : Matrix.of (fun i j => ((fderiv ℝ (field P (x 3)) x (Pi.single j 1) i : ℝ) : ℂ)) =
      J.map Complex.ofReal := by
    ext i j
    simp [hJdef, Matrix.map_apply]
  have hbeq : Matrix.of (fun i j => if j = 3 then ((deriv (fun m => field P m x) (x 3) i : ℝ) : ℂ)
      else 0) =
      Matrix.of (fun i j : Fin 4 => if j = 3 then ((b i : ℝ) : ℂ) else (0 : ℂ)) := by
    simp [hbdef]
  rw [hJeq, hbeq]
  have hdet := det_eq J b hb3 ζ (((1 - Complex.exp (-ζ * L)) / (ζ * L) *
    Complex.exp (-ζ * T)))
  simp only [charFun] at hdet ⊢
  rw [hdet]
  ring

end Domains.Biology.Epidemiology.MemoryDrivenSVQIExistsCharFunEqDetLinearization
