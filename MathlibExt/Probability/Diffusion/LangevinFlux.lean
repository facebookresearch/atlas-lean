/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Diffusion.FokkerPlanckGradient
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Zero probability current for matrix-valued diffusions
-/

@[expose] public section

open scoped Matrix

namespace MathlibExt.Probability.FokkerPlanck

variable {p : ℕ}

/-- At a point `x` where the real density `f` is positive and differentiable, and where each
entry of a real matrix field `V` is differentiable, the current expression of a drift vector
`b` vanishes in every coordinate iff `bᵢ = ½∑ⱼ(Vᵢⱼ ∂ⱼ log f + ∂ⱼVᵢⱼ)` there. This is a
pointwise identity with no sign or symmetry assumption on `V`. Its interpretation as the
probability current in the nondegenerate diffusion model requires `V` to be a symmetric positive
definite covariance field. No existence or uniqueness of a stochastic law is asserted.

Sources: García-Portugués et al., arXiv:1804.00285v2, §2, Fokker–Planck equation (4);
the zero-current Lebesgue form here follows from (4) by the product rule. -/
theorem zeroFlux_iff_scoreDrift (f : (Fin p → ℝ) → ℝ)
    (V : (Fin p → ℝ) → Matrix (Fin p) (Fin p) ℝ) (x b : Fin p → ℝ)
    (hpos : 0 < f x) (hf : DifferentiableAt ℝ f x)
    (hV : ∀ i j, DifferentiableAt ℝ (fun y => V y i j) x) :
    (∀ i, b i * f x - (∑ j, pderiv j (fun y => V y i j * f y) x) / 2 = 0) ↔
      ∀ i, b i = (∑ j, (V x i j * pderiv j (fun y => Real.log (f y)) x +
        pderiv j (fun y => V y i j) x)) / 2 := by
  have hp (i j) : pderiv j (fun y => V y i j * f y) x =
      V x i j * pderiv j f x + f x * pderiv j (fun y => V y i j) x := by
    unfold pderiv
    rw [fderiv_fun_mul (hV i j) hf]
    simp [smul_eq_mul]
  have hl (j) : pderiv j (fun y => Real.log (f y)) x = pderiv j f x / f x := by
    unfold pderiv
    rw [(hf.hasFDerivAt.log hpos.ne').fderiv]
    simp [smul_eq_mul, div_eq_inv_mul]
  have hs (i) : (∑ j, (V x i j * pderiv j (fun y => Real.log (f y)) x +
      pderiv j (fun y => V y i j) x)) * f x = ∑ j, pderiv j (fun y => V y i j * f y) x := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    rw [hp, hl]
    field_simp [hpos.ne']
  constructor
  · intro h i
    apply (mul_right_cancel₀ hpos.ne')
    rw [div_mul_eq_mul_div, hs]
    linarith [h i]
  · intro h i
    rw [h, div_mul_eq_mul_div, hs, sub_self]

/-- For real square matrices `A,S` with `A` invertible, `S` symmetric and `A⁻¹S` symmetric,
let `C = ½A⁻¹S`. Then `AC = ½S = CAᵀ`, and `C` solves the continuous Lyapunov equation
`AC + CAᵀ = S`. The identities require symmetry, not positivity or stability.

Sources: García-Portugués et al., arXiv:1804.00285v2, §2.1, equation (7) and its stationary
covariance; the Lyapunov identities are algebraic consequences derived here. -/
theorem reversibleOUCovariance_lyapunov (A S : Matrix (Fin p) (Fin p) ℝ) (hA : IsUnit A.det)
    (hS : S.IsSymm) (hAS : (A⁻¹ * S).IsSymm) :
    let C := (1 / 2 : ℝ) • (A⁻¹ * S)
    A * C = (1 / 2 : ℝ) • S ∧ C * Aᵀ = (1 / 2 : ℝ) • S ∧ A * C + C * Aᵀ = S := by
  intro C
  have h : A * C = (1 / 2 : ℝ) • S := by
    dsimp [C]
    rw [Matrix.mul_smul, Matrix.mul_nonsing_inv_cancel_left _ _ hA]
  have h' := congrArg Matrix.transpose h
  have hC : Cᵀ = C := hAS.smul _
  have ht : C * Aᵀ = (1 / 2 : ℝ) • S := by
    simpa only [Matrix.transpose_mul, Matrix.transpose_smul, hC, hS.eq] using h'
  refine ⟨h, ht, ?_⟩
  rw [h, ht, ← add_smul]
  norm_num

/-- For a differentiable real profile `f`, any location `μ`, real strength `α`, and nonzero noise
`σ`, the current for the drift `α sin(μ-θ)` is zero everywhere if and only if
`f(θ) = c exp((2α/σ²) cos(θ-μ))` for one constant `c`. No normalization is assumed;
normalization of a positive profile gives the von Mises density rather than the wrapped normal.

Sources: García-Portugués et al., arXiv:1804.00285v2, §2, equations (1) and (4);
the unnormalized zero-current equivalence is derived here by an integrating factor. -/
theorem vonMisesDrift_zeroFlux_iff (f : ℝ → ℝ) (hf : Differentiable ℝ f)
    (α σ μ : ℝ) (hσ : σ ≠ 0) :
    (∀ θ, α * Real.sin (μ - θ) * f θ - σ ^ 2 / 2 * deriv f θ = 0) ↔
      ∃ c : ℝ, ∀ θ, f θ = c * Real.exp ((2 * α / σ ^ 2) * Real.cos (θ - μ)) := by
  let κ := 2 * α / σ ^ 2
  let q := fun θ => Real.exp (κ * Real.cos (θ - μ))
  have hq (θ : ℝ) : 0 < q θ := Real.exp_pos _
  have hqd (θ : ℝ) : HasDerivAt q (κ * Real.sin (μ - θ) * q θ) θ := by
    have h := ((((hasDerivAt_id θ).sub_const μ).cos).const_mul κ).exp
    simp only [id_eq, mul_one] at h
    apply h.congr_deriv
    rw [show μ - θ = -(θ - μ) by ring, Real.sin_neg]
    dsimp [q]
    ring
  constructor
  · intro h
    have hd (θ) : deriv f θ = κ * Real.sin (μ - θ) * f θ := by
      dsimp [κ]
      field_simp [hσ]
      linarith [h θ]
    have hc : ∀ θ, deriv (fun t => f t / q t) θ = 0 := by
      intro θ
      have hh := (hf θ).hasDerivAt.div (hqd θ) (hq θ).ne'
      simpa only [Pi.div_def, hd, mul_assoc, mul_left_comm, sub_self, zero_div] using hh.deriv
    refine ⟨f 0 / q 0, fun θ => (div_eq_iff (hq θ).ne').mp ?_⟩
    exact is_const_of_deriv_eq_zero (fun θ => (hf θ).div (hqd θ).differentiableAt (hq θ).ne')
      hc θ 0
  · rintro ⟨c, h⟩ θ
    have he : f = fun t => c * q t := funext h
    rw [he, deriv_const_mul c (hqd θ).differentiableAt, (hqd θ).deriv]
    dsimp [κ]
    field_simp [hσ]
    ring

end MathlibExt.Probability.FokkerPlanck
