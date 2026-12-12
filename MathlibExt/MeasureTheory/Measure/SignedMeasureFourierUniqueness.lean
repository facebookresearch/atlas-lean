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

Let $E$ be a complete second-countable real inner product space with its Borel σ-algebra. For a
finite signed measure $s$ on $E$, write
$\hat s(u)=\int e^{i\langle u,x\rangle}\,ds^+(x)-\int e^{i\langle u,x\rangle}\,ds^-(x)$, the
difference of the characteristic functions of the two parts of its Jordan decomposition. If
finite measures $\mu_1,\mu_2,\nu_1,\nu_2$ on $E$ satisfy
$\varphi_{\mu_1}-\varphi_{\mu_2}=\varphi_{\nu_1}-\varphi_{\nu_2}$, where
$\varphi_\mu(u)=\int e^{i\langle u,x\rangle}\,d\mu(x)$ is the characteristic function, then the
finite measures $\mu_1+\nu_2$ and $\nu_1+\mu_2$ have the same characteristic function, since the
characteristic function is additive in the measure (`charFun_add`), so they are equal by Mathlib's
uniqueness theorem `Measure.ext_of_charFun`.
-/

public section

open MeasureTheory
open scoped InnerProductSpace

namespace SignedMeasureFourierUniqueness

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]

omit [CompleteSpace E] [SecondCountableTopology E] in
/-- **The characteristic function is additive in the measure.** Let $\mu,\nu$ be finite Borel
measures on a real inner product space. Then $\varphi_{\mu+\nu}(u)=\varphi_\mu(u)+\varphi_\nu(u)$
for every $u$, where $\varphi_\mu(u)=\int e^{i\langle u,x\rangle}\,d\mu(x)$ is the characteristic
function.

Source: proved here. -/
theorem charFun_add (μ ν : Measure E) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (u : E) :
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
    exact (BoundedContinuousFunction.innerProbChar u).integrable μ
  conv_lhs => rw [← r.toSignedMeasure_toJordanDecomposition]
  rw [JordanDecomposition.toSignedMeasure, VectorMeasure.integral_sub_vectorMeasure (hint _)
    (hint _), VectorMeasure.integral_toSignedMeasure, VectorMeasure.integral_toSignedMeasure,
    charFun_apply, charFun_apply]

/-- **Fourier transforms determine finite signed measures.** Let $s$ and $t$ be finite signed
Borel measures on a complete second-countable real inner product space. If
$\int e^{i\langle x,u\rangle}\,ds(x)=\int e^{i\langle x,u\rangle}\,dt(x)$ for every $u$, then
$s=t$.

Source: proved here, for Borel sets on a complete second-countable real inner product space, by
applying uniqueness for finite positive measures to sums of Jordan parts. See also R. F. Bass, *Real
Analysis for Graduate Students*, v5.0, Exercise 16.6, p. 170, hint pp. 446–447. -/
theorem eq_of_integral_exp_eq {s t : SignedMeasure E}
    (h : ∀ u : E, ∫ᵛ x, Complex.exp (⟪x, u⟫_ℝ * Complex.I) ∂<•s =
      ∫ᵛ x, Complex.exp (⟪x, u⟫_ℝ * Complex.I) ∂<•t) :
    s = t := by
  rw [← s.toSignedMeasure_toJordanDecomposition, ← t.toSignedMeasure_toJordanDecomposition]
  refine toSignedMeasure_sub_eq_of_charFun_sub_eq fun u ↦ ?_
  rw [← integral_exp_eq, ← integral_exp_eq]
  exact h u

end SignedMeasureFourierUniqueness
