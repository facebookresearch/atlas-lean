/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.VectorMeasure.Integral
public import Mathlib.MeasureTheory.VectorMeasure.Variation.SignedMeasure
public import MathlibExt.Probability.StieltjesTransform

@[expose] public section

open MeasureTheory
open scoped ContDiff

namespace WantedExt.Probability.HelfferSjostrand

noncomputable def almostAnalyticExtension (f χ : ℝ → ℝ) (z : ℂ) : ℂ :=
  ((f z.re : ℂ) + Complex.I * (z.im : ℂ) * ((deriv f z.re : ℝ) : ℂ)) * (χ z.im : ℂ)

noncomputable def wirtingerDeriv (g : ℂ → ℂ) (z : ℂ) : ℂ :=
  (deriv (fun x : ℝ => g ((x : ℂ) + Complex.I * (z.im : ℂ))) z.re +
    Complex.I * deriv (fun y : ℝ => g ((z.re : ℂ) + Complex.I * (y : ℂ))) z.im) / 2

noncomputable def almostAnalyticNumerator (f χ : ℝ → ℝ) (x y : ℝ) : ℂ :=
  Complex.I * (y : ℂ) * ((deriv (deriv f) x : ℝ) : ℂ) * (χ y : ℂ) +
    Complex.I * ((f x : ℂ) + Complex.I * (y : ℂ) * ((deriv f x : ℝ) : ℂ)) *
      ((deriv χ y : ℝ) : ℂ)

noncomputable def signedStieltjesTransform (ν : SignedMeasure ℝ) (z : ℂ) : ℂ :=
  resolventTransform ν.toJordanDecomposition.posPart z -
    resolventTransform ν.toJordanDecomposition.negPart z

/-- **Helffer–Sjöstrand formula** for a compactly supported real `C²` test function and an even,
compactly supported smooth cutoff equal to one on `[-η₁, η₁]` and zero outside
`(-2η₁, 2η₁)`. The extension is `(f(x) + i y f'(x)) χ(y)` and its Wirtinger derivative is
`(∂x + i ∂y) / 2`. Its derivative formula and uniform order-one vanishing give absolutely
convergent scalar reconstruction, with factors `1/π` and `1/(2π)` in the derivative and
expanded forms. Conjugate symmetry gives the upper-half-plane formula for every finite signed
Borel measure, with the real part inside the integral and integration in `y` before `x`.
The signed Stieltjes transform uses `(λ - z)⁻¹`, equivalently the difference of Mathlib's
resolvent transforms of the Jordan measures. Finiteness is expressed by finite total variation;
all signed integrals use Mathlib's vector integral. Plane integrals use product Lebesgue measure,
and division by zero is totalized as zero at the single scalar singularity.

Sources: E. B. Davies, *Spectral Theory and Differential Operators* (1995), Chapter 2, §2.2,
Lemma 2.2.1, https://doi.org/10.1017/CBO9780511623721;
B. Helffer and J. Sjöstrand, *Équation de Schrödinger avec champ magnétique et équation de
Harper* (1989), https://doi.org/10.1007/3-540-51783-9_19;
L. Erdős and H.-T. Yau, *A Dynamical Approach to Random Matrix Theory* (2017),
https://doi.org/10.1090/cln/028. -/
theorem_wanted helfferSjostrand (f χ : ℝ → ℝ) (η₁ : ℝ)
    (hf : ContDiff ℝ 2 f) (hf_support : HasCompactSupport f)
    (hχ : ContDiff ℝ ∞ χ) (hχ_support : HasCompactSupport χ)
    (hχ_range : ∀ y, χ y ∈ Set.Icc (0 : ℝ) 1)
    (hχ_even : ∀ y, χ (-y) = χ y) (hη₁ : 0 < η₁)
    (hχ_one : ∀ y, |y| ≤ η₁ → χ y = 1)
    (hχ_zero : ∀ y, 2 * η₁ ≤ |y| → χ y = 0) :
    let F := almostAnalyticExtension f χ
    let D := wirtingerDeriv F
    let N := almostAnalyticNumerator f χ
    (∀ x : ℝ, F (x : ℂ) = (f x : ℂ)) ∧
    (∀ x y : ℝ, D ((x : ℂ) + Complex.I * (y : ℂ)) =
      Complex.I / 2 * (y : ℂ) * ((deriv (deriv f) x : ℝ) : ℂ) * (χ y : ℂ) +
        Complex.I / 2 * ((f x : ℂ) + Complex.I * (y : ℂ) * ((deriv f x : ℝ) : ℂ)) *
          ((deriv χ y : ℝ) : ℂ)) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ x y : ℝ, |y| ≤ η₁ →
      ‖D ((x : ℂ) + Complex.I * (y : ℂ))‖ ≤ C * |y|) ∧
    (∀ t x y : ℝ, y ≠ 0 →
      ‖((t : ℂ) - ((x : ℂ) + Complex.I * (y : ℂ)))⁻¹‖ ≤ |y|⁻¹) ∧
    (∀ t : ℝ,
      Integrable (fun p : ℝ × ℝ =>
        D ((p.1 : ℂ) + Complex.I * (p.2 : ℂ)) /
          ((t : ℂ) - ((p.1 : ℂ) + Complex.I * (p.2 : ℂ)))) ∧
      Integrable (fun p : ℝ × ℝ =>
        N p.1 p.2 / ((t : ℂ) - (p.1 : ℂ) - Complex.I * (p.2 : ℂ))) ∧
      ((f t : ℂ) = (1 / (Real.pi : ℂ)) * ∫ p : ℝ × ℝ,
        D ((p.1 : ℂ) + Complex.I * (p.2 : ℂ)) /
          ((t : ℂ) - ((p.1 : ℂ) + Complex.I * (p.2 : ℂ)))) ∧
      ((f t : ℂ) = (1 / (2 * (Real.pi : ℂ))) * ∫ p : ℝ × ℝ,
        N p.1 p.2 / ((t : ℂ) - (p.1 : ℂ) - Complex.I * (p.2 : ℂ)))) ∧
    (∀ t x y : ℝ,
      D ((x : ℂ) + Complex.I * ((-y : ℝ) : ℂ)) /
          ((t : ℂ) - ((x : ℂ) + Complex.I * ((-y : ℝ) : ℂ))) =
        star (D ((x : ℂ) + Complex.I * (y : ℂ)) /
          ((t : ℂ) - ((x : ℂ) + Complex.I * (y : ℂ))))) ∧
    (∀ (ν : SignedMeasure ℝ), IsFiniteMeasure ν.totalVariation →
      let m := signedStieltjesTransform ν
      let K := fun x y : ℝ => N x y * m ((x : ℂ) + Complex.I * (y : ℂ))
      Integrable f ν.totalVariation ∧
      (∀ z : ℂ, 0 < z.im →
        Integrable (fun t : ℝ => ((t : ℂ) - z)⁻¹) ν.totalVariation ∧
        m z = ∫ᵛ t : ℝ, ((t : ℂ) - z)⁻¹ ∂<•ν) ∧
      IntegrableOn (fun p : ℝ × ℝ => K p.1 p.2) {p | 0 < p.2} ∧
      (∀ x : ℝ, IntegrableOn (K x) (Set.Ioi 0)) ∧
      Integrable (fun x : ℝ => ∫ y : ℝ in Set.Ioi 0, (K x y).re) ∧
      (∫ᵛ t : ℝ, f t ∂<•ν) =
        (1 / Real.pi) * ∫ x : ℝ, ∫ y : ℝ in Set.Ioi 0, (K x y).re)

end WantedExt.Probability.HelfferSjostrand
