/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.Orthogonal
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Elementary inequalities and identities in inner product spaces

The Pythagorean identity does not force orthogonality over the complex numbers. Cauchy–Schwarz
bounds $\sqrt{1-\|f\|^2}\sqrt{1-\|g\|^2}$ in the unit ball, and equal norms are characterized
by symmetry of $\|sf+tg\|$ in the real coefficients.
-/

public section

open RCLike
open scoped InnerProductSpace

namespace InnerProductInequalities

/-- **The complex Pythagorean identity without orthogonality.** There are complex numbers $f,g$,
viewed as elements of the complex inner product space $\mathbb C$, with
$\|f+g\|^2=\|f\|^2+\|g\|^2$ and $\langle f,g\rangle\ne0$.

Source: Sheldon Axler, *Measure, Integration & Real Analysis*, GTM 282, §8A, Exercise 3(b),
p. 221, https://measure.axler.net/. -/
theorem exists_complex_pythagorean_not_orthogonal :
    ∃ f g : ℂ, ‖f + g‖ ^ 2 = ‖f‖ ^ 2 + ‖g‖ ^ 2 ∧ ⟪f, g⟫_ℂ ≠ 0 := by
  refine ⟨1, Complex.I, ?_, ?_⟩
  · rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm]
    simp [Complex.normSq_apply]
  · simp

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- **An inequality for vectors in the unit ball.** If $f,g$ lie in an inner product space with
$\|f\|\le1$ and $\|g\|\le1$, then
$\sqrt{1-\|f\|^2}\,\sqrt{1-\|g\|^2}\le1-|\langle f,g\rangle|$.

Source: Sheldon Axler, *Measure, Integration & Real Analysis*, GTM 282, §8A, Exercise 7,
p. 221, https://measure.axler.net/. -/
theorem sqrt_one_sub_sq_mul_le {f g : E} (hf : ‖f‖ ≤ 1) (hg : ‖g‖ ≤ 1) :
    √(1 - ‖f‖ ^ 2) * √(1 - ‖g‖ ^ 2) ≤ 1 - ‖⟪f, g⟫_𝕜‖ := by
  have hcs : ‖⟪f, g⟫_𝕜‖ ≤ ‖f‖ * ‖g‖ := norm_inner_le_norm f g
  have ha := norm_nonneg f
  have hb := norm_nonneg g
  have hab : ‖f‖ * ‖g‖ ≤ 1 := by nlinarith
  rw [← Real.sqrt_mul (by nlinarith)]
  have hsq : (1 - ‖f‖ ^ 2) * (1 - ‖g‖ ^ 2) ≤ (1 - ‖f‖ * ‖g‖) ^ 2 := by
    nlinarith [sq_nonneg (‖f‖ - ‖g‖)]
  calc √((1 - ‖f‖ ^ 2) * (1 - ‖g‖ ^ 2)) ≤ √((1 - ‖f‖ * ‖g‖) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = 1 - ‖f‖ * ‖g‖ := Real.sqrt_sq (by linarith)
    _ ≤ 1 - ‖⟪f, g⟫_𝕜‖ := by linarith

private theorem norm_smul_add_smul_sq (f g : E) (s t : ℝ) :
    ‖(s : 𝕜) • f + (t : 𝕜) • g‖ ^ 2 =
      s ^ 2 * ‖f‖ ^ 2 + 2 * (s * t) * re ⟪f, g⟫_𝕜 + t ^ 2 * ‖g‖ ^ 2 := by
  rw [@norm_add_sq 𝕜, norm_smul, norm_smul, inner_smul_left, inner_smul_right, conj_ofReal,
    norm_ofReal, norm_ofReal, mul_pow, mul_pow, sq_abs, sq_abs, ← mul_assoc, ← ofReal_mul,
    re_ofReal_mul]
  ring

/-- **Equal norms through symmetric real combinations.** For $f,g$ in an inner product space,
$\|f\|=\|g\|$ if and only if $\|sf+tg\|=\|tf+sg\|$ for all real $s,t$.

Source: Sheldon Axler, *Measure, Integration & Real Analysis*, GTM 282, §8A, Exercise 11,
p. 222, https://measure.axler.net/. -/
theorem norm_eq_iff_norm_smul_add_smul_eq (f g : E) :
    ‖f‖ = ‖g‖ ↔ ∀ s t : ℝ, ‖(s : 𝕜) • f + (t : 𝕜) • g‖ = ‖(t : 𝕜) • f + (s : 𝕜) • g‖ := by
  constructor
  · intro h s t
    have h1 := norm_smul_add_smul_sq (𝕜 := 𝕜) f g s t
    have h2 := norm_smul_add_smul_sq (𝕜 := 𝕜) f g t s
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), h1, h2, h]
    ring
  · intro h
    simpa using h 1 0

end InnerProductInequalities
