/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Jordan
public import Mathlib.MeasureTheory.VectorMeasure.Integral

/-!
# Fourier transforms determine finite signed measures

The Fourier transform of a finite signed measure $s$ is
$\hat s(u)=\int e^{i\langle u,x\rangle}\,ds^+(x)-\int e^{i\langle u,x\rangle}\,ds^-(x)$, the
difference of the characteristic functions of the two parts of its Jordan decomposition. If
$\mu_1-\mu_2$ and $\nu_1-\nu_2$ (finite measures) have the same Fourier transform, then the finite
measures $\mu_1+\nu_2$ and $\nu_1+\mu_2$ have the same characteristic function, so they are equal
by Mathlib's uniqueness theorem `Measure.ext_of_charFun`.
-/

public section

open MeasureTheory
open scoped InnerProductSpace

namespace SignedMeasureFourierUniqueness

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]

omit [CompleteSpace E] [SecondCountableTopology E] in
private theorem charFun_add (μ ν : Measure E) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (u : E) :
    charFun (μ + ν) u = charFun μ u + charFun ν u := by
  simp only [charFun_eq_integral_innerProbChar]
  exact integral_add_measure (BoundedContinuousFunction.integrable _ _)
    (BoundedContinuousFunction.integrable _ _)

/-- **Differences of finite measures are determined by their Fourier transforms.** Let
$\mu_1,\mu_2,\nu_1,\nu_2$ be finite Borel measures on a complete second-countable real inner
product space. If $\hat\mu_1-\hat\mu_2=\hat\nu_1-\hat\nu_2$, where
$\hat\mu(u)=\int e^{i\langle u,x\rangle}\,d\mu(x)$ is the characteristic function, then the
signed measures $\mu_1-\mu_2$ and $\nu_1-\nu_2$ are equal.

Source: proved here. -/
theorem toSignedMeasure_sub_eq_of_charFun_sub_eq {μ₁ μ₂ ν₁ ν₂ : Measure E} [IsFiniteMeasure μ₁]
    [IsFiniteMeasure μ₂] [IsFiniteMeasure ν₁] [IsFiniteMeasure ν₂]
    (h : ∀ u, charFun μ₁ u - charFun μ₂ u = charFun ν₁ u - charFun ν₂ u) :
    μ₁.toSignedMeasure - μ₂.toSignedMeasure = ν₁.toSignedMeasure - ν₂.toSignedMeasure := by
  have hsum : μ₁ + ν₂ = ν₁ + μ₂ := by
    refine Measure.ext_of_charFun (funext fun u ↦ ?_)
    rw [charFun_add, charFun_add]
    linear_combination h u
  rw [sub_eq_sub_iff_add_eq_add, ← Measure.toSignedMeasure_add, ← Measure.toSignedMeasure_add]
  simp_rw [hsum]

omit [CompleteSpace E] [SecondCountableTopology E] in
private theorem integral_exp_eq (r : SignedMeasure E) (u : E) :
    ∫ᵛ x, Complex.exp (⟪x, u⟫_ℝ * Complex.I) ∂<•r =
      charFun r.toJordanDecomposition.posPart u - charFun r.toJordanDecomposition.negPart u := by
  have hint (μ : Measure E) [IsFiniteMeasure μ] :
      μ.toSignedMeasure.Integrable fun x : E ↦ Complex.exp (⟪x, u⟫_ℝ * Complex.I) := by
    simp only [VectorMeasure.Integrable, Measure.variation_toSignedMeasure]
    refine (integrable_const (1 : ℂ)).mono (by fun_prop) (ae_of_all _ fun x ↦ ?_)
    simp [Complex.norm_exp_ofReal_mul_I]
  conv_lhs => rw [← r.toSignedMeasure_toJordanDecomposition]
  rw [JordanDecomposition.toSignedMeasure, VectorMeasure.integral_sub_vectorMeasure (hint _)
    (hint _), VectorMeasure.integral_toSignedMeasure, VectorMeasure.integral_toSignedMeasure,
    charFun_apply, charFun_apply]

/-- **Fourier transforms determine finite signed measures.** Let $s$ and $t$ be finite signed
Borel measures on a complete second-countable real inner product space. If
$\int e^{i\langle x,u\rangle}\,ds(x)=\int e^{i\langle x,u\rangle}\,dt(x)$ for every $u$, then
$s=t$.

Source: posed as an exercise in Richard F. Bass, *Real Analysis for Graduate Students*, version
5.0, Exercise 16.6, p. 170, https://bass.math.uconn.edu/, on $\mathbb R^n$; the hint on pp. 446–447
argues with Schwartz functions and the inversion theorem. The statement on inner product spaces
for Borel measures and the proof, through Mathlib's uniqueness theorem for characteristic
functions of finite measures, are derived here. -/
theorem eq_of_integral_exp_eq {s t : SignedMeasure E}
    (h : ∀ u : E, ∫ᵛ x, Complex.exp (⟪x, u⟫_ℝ * Complex.I) ∂<•s =
      ∫ᵛ x, Complex.exp (⟪x, u⟫_ℝ * Complex.I) ∂<•t) :
    s = t := by
  rw [← s.toSignedMeasure_toJordanDecomposition, ← t.toSignedMeasure_toJordanDecomposition]
  refine toSignedMeasure_sub_eq_of_charFun_sub_eq fun u ↦ ?_
  rw [← integral_exp_eq, ← integral_exp_eq]
  exact h u

end SignedMeasureFourierUniqueness
