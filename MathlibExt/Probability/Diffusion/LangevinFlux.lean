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

/-!
# Zero probability current for matrix-valued diffusions
-/

@[expose] public section

open scoped Matrix

namespace MathlibExt.Probability.FokkerPlanck

variable {p : ℕ}

/-- At a point `x` where the real density `f` is positive and differentiable, and where each
entry of a real diffusion matrix field `V` is differentiable, the probability flux of a drift
vector `b` vanishes in every coordinate iff `bᵢ = ½∑ⱼ(Vᵢⱼ ∂ⱼ log f + ∂ⱼVᵢⱼ)` there. This is a
pointwise identity for Lebesgue densities, not an assertion of uniqueness of a stochastic law.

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

end MathlibExt.Probability.FokkerPlanck
