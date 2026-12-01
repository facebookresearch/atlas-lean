/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Complex.HomogeneousEntire

import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow

@[expose] public section

namespace MathlibExtTest.Analysis.Complex.HomogeneousEntire

open MvPolynomial _root_.Complex

-- `z₀ z₁ + z₁²` is homogeneous of degree `2`, so it is the evaluation of a homogeneous quadric.
example : ∃ p : MvPolynomial (Fin 2) ℂ, p.IsHomogeneous 2 ∧
    ∀ z : Fin 2 → ℂ, z 0 * z 1 + z 1 ^ 2 = eval z p :=
  Differentiable.exists_isHomogeneous_eq_eval_of_homogeneous
    (f := fun z : Fin 2 → ℂ => z 0 * z 1 + z 1 ^ 2)
    ((Differentiable.mul (differentiable_apply (𝕜 := ℂ) 0) (differentiable_apply 1)).add
      (Differentiable.pow (differentiable_apply (𝕜 := ℂ) 1) 2))
    (fun c z => by simp only [Pi.smul_apply, smul_eq_mul]; ring)

-- A homogeneous entire function of degree `0` is constant.
example {f : (Fin 3 → ℂ) → ℂ} (hf : Differentiable ℂ f)
    (hhom : ∀ (c : ℂ) z, f (c • z) = c ^ 0 * f z) (z : Fin 3 → ℂ) : f z = f 0 := by
  obtain ⟨p, hp, hfp⟩ := hf.exists_isHomogeneous_eq_eval_of_homogeneous hhom
  rw [hfp z, hfp 0, show (0 : Fin 3 → ℂ) = (0 : ℂ) • z by simp, hp.eval_smul, pow_zero, one_mul]

-- The equivalence with homogeneous polynomials evaluates.
example (p : homogeneousSubmodule (Fin 2) ℂ 3) (z : Fin 2 → ℂ) :
    (homogeneousEntireEquiv 2 3 p : (Fin 2 → ℂ) → ℂ) z = eval z (p : MvPolynomial (Fin 2) ℂ) :=
  homogeneousEntireEquiv_apply p z

-- The polynomial attached to a homogeneous entire function evaluates back to it.
example (f : homogeneousEntire 2 3) (z : Fin 2 → ℂ) :
    eval z ((homogeneousEntireEquiv 2 3).symm f : MvPolynomial (Fin 2) ℂ) =
      (f : (Fin 2 → ℂ) → ℂ) z :=
  eval_homogeneousEntireEquiv_symm_apply f z

-- The explicit formula `f z = (k!)⁻¹ Dᵏf(0)(z, …, z)`, here for `k = 1`.
example {f : (Fin 2 → ℂ) → ℂ} (hf : Differentiable ℂ f)
    (hhom : ∀ (c : ℂ) z, f (c • z) = c ^ 1 * f z) (z : Fin 2 → ℂ) :
    f z = iteratedFDeriv ℂ 1 f 0 (fun _ => z) := by
  rw [hf.eq_inv_factorial_mul_iteratedFDeriv_zero_of_homogeneous hhom z]
  simp

-- Negative degree: a continuous `f` with `f (c • z) = c⁻¹ * f z` vanishes.
example {f : (Fin 2 → ℂ) → ℂ} (hf : Continuous f)
    (hhom : ∀ c : ℂ, c ≠ 0 → ∀ z, f (c • z) = c ^ (-1 : ℤ) * f z) : f = 0 :=
  hf.eq_zero_of_forall_smul_eq_zpow_mul_of_neg (by norm_num) hhom

end MathlibExtTest.Analysis.Complex.HomogeneousEntire
