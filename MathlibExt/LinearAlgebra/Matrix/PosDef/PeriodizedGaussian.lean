/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import MathlibExt.NumberTheory.ModularForms.JacobiTheta.RiemannThetaBound

/-!
# The periodized Gaussian of a positive definite matrix

Let `Y` be a real symmetric positive definite `g × g` matrix (`Matrix.PosDef`), and give `ℝ^g`
the euclidean norm `‖x‖_Y = √(ᵗx Y x)`. This module defines the periodized Gaussian
`f_Y(t; x) = √(det Y) ∑_{m ∈ ℤ^g} exp(-π t ‖x - m‖_Y²)` (`Matrix.PosDef.periodizedGaussian`).

For `t > 0` the series converges, `f_Y(t; x) > 0`, and `f_Y(t; ·)` is `ℤ^g`-periodic. The
summability comes from `Javanpeykar.summable_exp_neg_pi_quadForm`, applied to the positive
definite matrix `t Y`.

Source: P. Autissier, *Un lemme matriciel effectif*, arXiv:1104.5644, version 1, §2, p. 3.
-/

@[expose] public section

open Matrix

namespace Matrix

variable {g : ℕ} {Y : Matrix (Fin g) (Fin g) ℝ}

namespace PosDef

/-- The **periodized Gaussian** of a real positive definite `g × g` matrix `Y`: for `t > 0` and
`x ∈ ℝ^g`,
`f_Y(t; x) = √(det Y) ∑_{m ∈ ℤ^g} exp(-π t ‖x - m‖_Y²)`,
for the euclidean norm `‖x‖_Y = √(ᵗx Y x)`. The series converges for `t > 0`
(`Matrix.PosDef.summable_periodizedGaussian`), and then `f_Y(t; ·)` is positive and
`ℤ^g`-periodic.

Source: P. Autissier, *Un lemme matriciel effectif*, arXiv:1104.5644, version 1, §2, p. 3. -/
noncomputable def periodizedGaussian (_hY : Y.PosDef) (t : ℝ) (x : Fin g → ℝ) : ℝ :=
  √Y.det * ∑' m : Fin g → ℤ,
    Real.exp (-Real.pi * t * ((x - Int.cast ∘ m) ⬝ᵥ Y *ᵥ (x - Int.cast ∘ m)))

private theorem quadForm_smul_neg (t : ℝ) (v : Fin g → ℝ) :
    (-v) ⬝ᵥ (t • Y) *ᵥ (-v) = t * (v ⬝ᵥ Y *ᵥ v) := by
  rw [smul_mulVec, dotProduct_smul, mulVec_neg, neg_dotProduct, dotProduct_neg, neg_neg,
    smul_eq_mul]

-- For `t > 0` the series `∑_{m ∈ ℤ^g} exp(-π t ‖x - m‖_Y²)` defining the periodized Gaussian
-- converges.
theorem summable_periodizedGaussian (hY : Y.PosDef) {t : ℝ} (ht : 0 < t) (x : Fin g → ℝ) :
    Summable fun m : Fin g → ℤ =>
      Real.exp (-Real.pi * t * ((x - Int.cast ∘ m) ⬝ᵥ Y *ᵥ (x - Int.cast ∘ m))) := by
  refine (Javanpeykar.summable_exp_neg_pi_quadForm (hY.smul ht) (-x)).congr fun m => ?_
  have h : (fun i => (m i : ℝ) + (-x) i) = -(x - Int.cast ∘ m) := by
    ext i
    simp only [Pi.neg_apply, Pi.sub_apply, Function.comp_apply]
    ring
  rw [h, quadForm_smul_neg, mul_assoc]

-- For `t > 0` the periodized Gaussian is positive.
theorem periodizedGaussian_pos (hY : Y.PosDef) {t : ℝ} (ht : 0 < t) (x : Fin g → ℝ) :
    0 < hY.periodizedGaussian t x :=
  mul_pos (Real.sqrt_pos.mpr hY.det_pos)
    (Summable.tsum_pos (hY.summable_periodizedGaussian ht x) (fun _ => (Real.exp_pos _).le) 0
      (Real.exp_pos _))

-- The periodized Gaussian is `ℤ^g`-periodic: `f_Y(t; x + k) = f_Y(t; x)` for `k ∈ ℤ^g`.
theorem periodizedGaussian_add_intCast (hY : Y.PosDef) (t : ℝ) (x : Fin g → ℝ)
    (k : Fin g → ℤ) : hY.periodizedGaussian t (x + Int.cast ∘ k) = hY.periodizedGaussian t x := by
  simp only [periodizedGaussian]
  congr 1
  rw [← (Equiv.addRight k).tsum_eq]
  refine tsum_congr fun m => ?_
  have h : x + Int.cast ∘ k - Int.cast ∘ (Equiv.addRight k m) = x - Int.cast ∘ m := by
    ext i
    simp only [Equiv.coe_addRight, Pi.add_apply, Pi.sub_apply, Function.comp_apply,
      Int.cast_add]
    ring
  rw [h]

end PosDef

end Matrix
