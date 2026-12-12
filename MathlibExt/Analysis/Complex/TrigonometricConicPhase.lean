/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! # Phases on the complex trigonometric conic

One logarithm recovers both coordinates, and its imaginary part (the argument of the encoding)
selects the closest real sine-cosine pair in the sum of squared complex distances.
-/

public section

namespace Complex

private lemma phase_product {c s : ℂ} (h : c ^ 2 + s ^ 2 = 1) :
    (c + s * I) * (c - s * I) = 1 := by
  calc
    _ = c ^ 2 - s ^ 2 * I ^ 2 := by ring
    _ = 1 := by simpa only [I_sq, mul_neg_one, sub_neg_eq_add] using h

private lemma pair_of_encoding {c s z : ℂ} (h : c ^ 2 + s ^ 2 = 1)
    (he : exp (z * I) = c + s * I) : cos z = c ∧ sin z = s := by
  have h₁ := (cos_add_sin_I z).trans he
  have hn : c + s * I ≠ 0 := by intro h₀; simpa [h₀] using phase_product h
  have h₂ : cos z - sin z * I = c - s * I := by
    apply mul_left_cancel₀ hn
    calc
      _ = (cos z + sin z * I) * (cos z - sin z * I) := by rw [h₁]
      _ = 1 := phase_product (cos_sq_add_sin_sq z)
      _ = _ := (phase_product h).symm
  constructor
  · linear_combination (h₁ + h₂) / 2
  · apply mul_right_cancel₀ I_ne_zero; linear_combination (h₁ - h₂) / 2

/-- **All simultaneous phases of a complex cosine-sine pair.** Let $c,s\in\mathbb C$ satisfy
$c^2+s^2=1$. Then $u=c+is$ is nonzero, and the complex numbers $z$ with $\cos z=c$ and
$\sin z=s$ are exactly $\log(u)/i+2\pi k$ for integers $k$, using the principal logarithm.

Source: proved here. Jiří Lebl, [*Basic Analysis II*](https://www.jirka.org/ra/realanal2.pdf),
v6.3, §11.4, Exercise 11.4.6, p. 168, asks for the complex identity $\cos^2 z+\sin^2 z=1$.
The converse parametrization and the complete set of simultaneous phases are derived here. -/
theorem cos_sin_eq_iff_log_add_period {c s : ℂ} (h : c ^ 2 + s ^ 2 = 1) (z : ℂ) :
    c + s * I ≠ 0 ∧ ((cos z = c ∧ sin z = s) ↔
      ∃ k : ℤ, z = log (c + s * I) / I + k * (2 * (Real.pi : ℂ))) := by
  have hn : c + s * I ≠ 0 := by intro h₀; simpa [h₀] using phase_product h
  refine ⟨hn, ?_, ?_⟩
  · rintro ⟨hc, hs⟩
    have he : exp (z * I) = exp (log (c + s * I)) := by
      rw [exp_log hn, ← cos_add_sin_I z, hc, hs]
    obtain ⟨k, hk⟩ := exp_eq_exp_iff_exists_int.mp he
    refine ⟨k, mul_right_cancel₀ I_ne_zero ?_⟩
    rw [add_mul, div_mul_cancel₀ _ I_ne_zero, mul_assoc, hk]
  · rintro ⟨k, hk⟩
    apply pair_of_encoding h
    rw [← exp_log hn]; apply exp_eq_exp_iff_exists_int.mpr
    exact ⟨k, by rw [hk, add_mul, div_mul_cancel₀ _ I_ne_zero, mul_assoc]⟩

/-- **Nearest real phase on the complex trigonometric conic.** Let $c^2+s^2=1$ in $\mathbb C$,
put $u=c+is$, and for real $t$ put $D(t)=|c-\cos t|^2+|s-\sin t|^2$. Its minimum is
$|c|^2+|s|^2+1-2\cosh(\log |u|)$. The minimizing phases are exactly $\arg u+2\pi k$ for
integers $k$.

Source: proved here. Jiří Lebl, [*Basic Analysis II*](https://www.jirka.org/ra/realanal2.pdf),
v6.3, §11.4, Exercise 11.4.6, p. 168, asks to prove the complex trigonometric identity. The
minimum distance formula and the phases attaining it are derived here. -/
theorem min_sq_dist_real_phase {c s : ℂ} (h : c ^ 2 + s ^ 2 = 1) :
    let u := c + s * I
    let D := fun t : ℝ => ‖c - (Real.cos t : ℂ)‖ ^ 2 + ‖s - (Real.sin t : ℂ)‖ ^ 2
    let m := ‖c‖ ^ 2 + ‖s‖ ^ 2 + 1 - 2 * Real.cosh (Real.log ‖u‖)
    IsLeast (Set.range D) m ∧ ∀ t, D t = m ↔ ∃ k : ℤ, t = u.arg + k * (2 * Real.pi) := by
  intro u D m
  let z := log u / I
  obtain ⟨hc, hs⟩ := (cos_sin_eq_iff_log_add_period h z).2.mpr ⟨0, by simp [z, u]⟩
  have hre : z.re = u.arg := by simp [z, div_I, log_im]
  have him : z.im = -Real.log ‖u‖ := by simp [z, div_I, log_re]
  have h₁ : (cos z).re = Real.cos z.re * Real.cosh z.im := by
    simpa [mul_re, mul_im, cos_ofReal_re] using congrArg Complex.re (Complex.cos_eq z)
  have h₂ : (sin z).re = Real.sin z.re * Real.cosh z.im := by
    simpa [mul_re, mul_im, sin_ofReal_re] using congrArg Complex.re (Complex.sin_eq z)
  rw [hc, hre, him, Real.cosh_neg] at h₁
  rw [hs, hre, him, Real.cosh_neg] at h₂
  have hgap (t : ℝ) : D t - m = 2 * Real.cosh (Real.log ‖u‖) * (1 - Real.cos (t - u.arg)) := by
    dsimp only [D, m]
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_sub, Complex.normSq_ofReal,
      Complex.conj_ofReal, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
      sub_zero, h₁, h₂, Real.cos_sub]
    linear_combination Real.cos_sq_add_sin_sq t
  have hp : 0 < 2 * Real.cosh (Real.log ‖u‖) := by positivity
  constructor
  · refine ⟨⟨u.arg, by linarith [show D u.arg - m = 0 by simp [hgap]]⟩, ?_⟩
    rintro _ ⟨t, rfl⟩
    linarith [hgap t, mul_nonneg hp.le (sub_nonneg.mpr (Real.cos_le_one (t - u.arg)))]
  · intro t
    have he : D t = m ↔ Real.cos (t - u.arg) = 1 := by
      rw [← sub_eq_zero, hgap, mul_eq_zero, or_iff_right hp.ne', sub_eq_zero, eq_comm]
    rw [he, Real.cos_eq_one_iff]
    exact ⟨fun ⟨k, hk⟩ => ⟨k, by linarith⟩, fun ⟨k, hk⟩ => ⟨k, by linarith⟩⟩

end Complex
