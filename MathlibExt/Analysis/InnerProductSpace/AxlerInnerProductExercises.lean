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

The Pythagorean identity does not force orthogonality over the complex numbers. Sums of squares
of differences give the inequality between the arithmetic mean of four positive numbers and
their harmonic mean, the strict inequality between the square of a mean and the mean of
squares, and an estimate for $\sqrt{1-\|f\|^2}\sqrt{1-\|g\|^2}$ via Cauchy–Schwarz. Equal norms
are characterized by symmetry of $\|sf+tg\|$ in the real coefficients.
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

/-- **Four positive numbers and the sum of their reciprocals.** For positive reals $a,b,c,d$,
$16\le(a+b+c+d)\bigl(\frac1a+\frac1b+\frac1c+\frac1d\bigr)$, with equality if and only if
$a=b=c=d$.

Source: Sheldon Axler, *Measure, Integration & Real Analysis*, GTM 282, §8A, Exercise 5,
p. 221, https://measure.axler.net/. -/
theorem sixteen_le_sum_mul_sum_inv {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hd : 0 < d) :
    16 ≤ (a + b + c + d) * (1 / a + 1 / b + 1 / c + 1 / d) ∧
      ((a + b + c + d) * (1 / a + 1 / b + 1 / c + 1 / d) = 16 ↔ a = b ∧ b = c ∧ c = d) := by
  have key : (a + b + c + d) * (1 / a + 1 / b + 1 / c + 1 / d) = 16 +
      ((a - b) ^ 2 / (a * b) + (a - c) ^ 2 / (a * c) + (a - d) ^ 2 / (a * d) +
        (b - c) ^ 2 / (b * c) + (b - d) ^ 2 / (b * d) + (c - d) ^ 2 / (c * d)) := by
    field_simp
    ring
  have h1 : 0 ≤ (a - b) ^ 2 / (a * b) := by positivity
  have h2 : 0 ≤ (a - c) ^ 2 / (a * c) := by positivity
  have h3 : 0 ≤ (a - d) ^ 2 / (a * d) := by positivity
  have h4 : 0 ≤ (b - c) ^ 2 / (b * c) := by positivity
  have h5 : 0 ≤ (b - d) ^ 2 / (b * d) := by positivity
  have h6 : 0 ≤ (c - d) ^ 2 / (c * d) := by positivity
  refine ⟨by rw [key]; linarith, ⟨fun h ↦ ?_, ?_⟩⟩
  · rw [key] at h
    have e1 : (a - b) ^ 2 / (a * b) = 0 := by linarith
    have e4 : (b - c) ^ 2 / (b * c) = 0 := by linarith
    have e6 : (c - d) ^ 2 / (c * d) = 0 := by linarith
    rw [div_eq_zero_iff, sq_eq_zero_iff, sub_eq_zero] at e1 e4 e6
    refine ⟨e1.resolve_right (by positivity), e4.resolve_right (by positivity),
      e6.resolve_right (by positivity)⟩
  · rintro ⟨rfl, rfl, rfl⟩
    field_simp
    ring

/-- **The square of a mean is less than the mean of the squares.** Let $n\ge1$ and
$x_1,\dots,x_n$ real numbers, not all equal. Then
$\bigl(\frac1n\sum_i x_i\bigr)^2<\frac1n\sum_i x_i^2$.

Source: Sheldon Axler, *Measure, Integration & Real Analysis*, GTM 282, §8A, Exercise 6,
p. 221, https://measure.axler.net/. -/
theorem sq_mean_lt_mean_sq {n : ℕ} (x : Fin n → ℝ) (hx : ∃ i j, x i ≠ x j) :
    ((∑ i, x i) / n) ^ 2 < (∑ i, x i ^ 2) / n := by
  obtain ⟨i, j, hij⟩ := hx
  have hn : (0 : ℝ) < n := by
    have : 0 < n := Fin.pos i
    exact_mod_cast this
  set m := (∑ i, x i) / n with hm
  -- the sum of squared deviations from the mean is positive
  have hdev : 0 < ∑ k, (x k - m) ^ 2 := by
    by_contra hle
    push Not at hle
    have hz : ∀ k ∈ Finset.univ, (x k - m) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ sq_nonneg _).mp
        (le_antisymm hle (Finset.sum_nonneg fun k _ ↦ sq_nonneg _))
    have hi := hz i (Finset.mem_univ _)
    have hj := hz j (Finset.mem_univ _)
    rw [sq_eq_zero_iff, sub_eq_zero] at hi hj
    exact hij (hi.trans hj.symm)
  have hexp : ∑ k, (x k - m) ^ 2 = ∑ k, x k ^ 2 - n * m ^ 2 := by
    have hsum : ∑ k, x k = n * m := by rw [hm]; field_simp
    simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_mul, ← Finset.mul_sum,
      hsum]
    ring
  rw [hexp] at hdev
  rw [lt_div_iff₀ hn]
  linarith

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
