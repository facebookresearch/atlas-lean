/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Hopf conditions for a real cubic on the Routh–Hurwitz boundary

A monic real cubic `X³ + a₂ X² + a₁ X + a₀` with `a₂, a₀ > 0` has all its roots in the open left
half-plane exactly when `a₀ < a₂ a₁` (`MetaMathlibExt.routhHurwitzCubic_iff`). On the boundary
`a₀ = a₂ a₁`, with `a₁ ≥ 0` and `ω = √a₁`, it factors over `ℂ` as `(X + a₂) (X - iω) (X + iω)`
(`cubic_eq_mul`), so for `a₁ > 0` its roots are `-a₂` and the pure imaginary pair `±iω`, and `iω`
is a simple root (`roots_of_eq_mul`).
When `a₀` depends on a parameter `μ` and equals `a₂ a₁` at `μ₀`, the root `iω` moves along a curve
that is differentiable at `μ₀`, whose real part has derivative `a₀'(μ₀) / (2 (a₁ + a₂²))` there
(`exists_root_curve`). These are the eigenvalue conditions of the Hopf bifurcation theorem (Hopf
1942; Marsden–McCracken 1976) for a three-dimensional system whose linearization has this
characteristic polynomial.

## Main results

* `roots_of_eq_mul`: on the boundary `a₀ = a₂ a₁`, `a₁ > 0`, the roots are `-a₂` and `±iω`, `iω` is
  simple, and for `a₂ ≠ 0` no other root lies on the imaginary axis.
* `exists_root_curve`: the root curve through `iω` and the real part of its derivative, by the
  inverse function theorem.

## References

* K. J. Åström and R. M. Murray, *Feedback Systems: An Introduction for Scientists and Engineers*,
  2nd ed., Princeton University Press, 2021, §2.2 (the Routh–Hurwitz condition for cubics).
* E. Hopf, *Abzweigung einer periodischen Lösung von einer stationären Lösung eines
  Differentialsystems*, Ber. Math.-Phys. Kl. Sächs. Akad. Wiss. Leipzig 94 (1942) 1–22, and
  J. E. Marsden and M. McCracken, *The Hopf Bifurcation and Its Applications*, Springer (1976)
  (the eigenvalue conditions of the bifurcation theorem).
-/

@[expose] public section

open Polynomial Filter
open scoped Topology

namespace MathlibExt.CubicHopf

-- `(√a₁ i)² = -a₁` for `a₁ ≥ 0`.
lemma sqrt_mul_I_sq {a₁ : ℝ} (ha₁ : 0 ≤ a₁) : ((√a₁ : ℂ) * Complex.I) ^ 2 = -(a₁ : ℂ) := by
  rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt ha₁]
  ring

-- On the boundary the cubic factors as `(X + a₂) (X - iω) (X + iω)`.
lemma cubic_eq_mul {a₀ a₁ a₂ : ℝ} (ha₁ : 0 ≤ a₁) (h : a₀ = a₂ * a₁) :
    (X ^ 3 + C (a₂ : ℂ) * X ^ 2 + C (a₁ : ℂ) * X + C (a₀ : ℂ) : ℂ[X]) =
      (X - C (-(a₂ : ℂ))) * (X - C ((√a₁ : ℂ) * Complex.I)) *
        (X - C (-((√a₁ : ℂ) * Complex.I))) := by
  have hsq : C ((√a₁ : ℂ) * Complex.I) * C ((√a₁ : ℂ) * Complex.I) = (-C (a₁ : ℂ) : ℂ[X]) := by
    rw [← C_mul, ← sq, sqrt_mul_I_sq ha₁, C_neg]
  have e : (X - C ((√a₁ : ℂ) * Complex.I)) * (X - C (-((√a₁ : ℂ) * Complex.I))) =
      (X ^ 2 + C (a₁ : ℂ) : ℂ[X]) := by
    rw [C_neg, sub_neg_eq_add]
    linear_combination (-1 : ℂ[X]) * hsq
  rw [mul_assoc, e, h, C_neg, sub_neg_eq_add]
  simp only [Complex.ofReal_mul, C_mul]
  ring

/-- **Roots of a real cubic on the Routh–Hurwitz boundary.** Let `a₁ > 0`, `ω = √a₁` and
`a₀ = a₂ a₁`. The complex roots of `X³ + a₂ X² + a₁ X + a₀` are exactly `-a₂`, `iω` and `-iω`; the
root `iω` is simple; and if `a₂ ≠ 0`, every root with zero real part is `iω` or `-iω`. -/
theorem roots_of_eq_mul {a₀ a₁ a₂ : ℝ} (ha₁ : 0 < a₁) (h : a₀ = a₂ * a₁) :
    (∀ z : ℂ, (X ^ 3 + C (a₂ : ℂ) * X ^ 2 + C (a₁ : ℂ) * X + C (a₀ : ℂ) : ℂ[X]).IsRoot z ↔
      z = -(a₂ : ℂ) ∨ z = (√a₁ : ℂ) * Complex.I ∨ z = -((√a₁ : ℂ) * Complex.I)) ∧
    (X ^ 3 + C (a₂ : ℂ) * X ^ 2 + C (a₁ : ℂ) * X + C (a₀ : ℂ) : ℂ[X]).rootMultiplicity
      ((√a₁ : ℂ) * Complex.I) = 1 ∧
    (a₂ ≠ 0 → ∀ z : ℂ, (X ^ 3 + C (a₂ : ℂ) * X ^ 2 + C (a₁ : ℂ) * X + C (a₀ : ℂ) : ℂ[X]).IsRoot z →
      z.re = 0 → z = (√a₁ : ℂ) * Complex.I ∨ z = -((√a₁ : ℂ) * Complex.I)) := by
  classical
  have hs : 0 < √a₁ := Real.sqrt_pos.2 ha₁
  have hroots : ∀ z : ℂ,
      (X ^ 3 + C (a₂ : ℂ) * X ^ 2 + C (a₁ : ℂ) * X + C (a₀ : ℂ) : ℂ[X]).IsRoot z ↔
      z = -(a₂ : ℂ) ∨ z = (√a₁ : ℂ) * Complex.I ∨ z = -((√a₁ : ℂ) * Complex.I) := by
    intro z
    rw [cubic_eq_mul ha₁.le h]
    simp [IsRoot, sub_eq_zero, add_eq_zero_iff_eq_neg, or_assoc]
  have him : ((√a₁ : ℂ) * Complex.I).im = √a₁ := by simp
  refine ⟨hroots, ?_, ?_⟩
  · have h1 : (√a₁ : ℂ) * Complex.I ≠ -(a₂ : ℂ) := fun he => by
      have := congrArg Complex.im he
      rw [him, Complex.neg_im, Complex.ofReal_im, neg_zero] at this
      exact hs.ne' this
    have h2 : (√a₁ : ℂ) * Complex.I ≠ -((√a₁ : ℂ) * Complex.I) := fun he => by
      have := congrArg Complex.im he
      rw [Complex.neg_im, him] at this
      linarith
    rw [cubic_eq_mul ha₁.le h, rootMultiplicity_mul, rootMultiplicity_mul,
      rootMultiplicity_X_sub_C, rootMultiplicity_X_sub_C, rootMultiplicity_X_sub_C]
    · simp [h1, h2]
    · exact mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)
    · exact mul_ne_zero (mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)) (X_sub_C_ne_zero _)
  · intro ha₂ z hz hre
    rcases (hroots z).1 hz with rfl | hz' | hz'
    · rw [Complex.neg_re, Complex.ofReal_re, neg_eq_zero] at hre
      exact absurd hre ha₂
    · exact Or.inl hz'
    · exact Or.inr hz'

/-- **A transversal root curve through `iω`.** Let `a₁ > 0`, `ω = √a₁`, and let `a₀ : ℝ → ℝ` have
derivative `d` at `μ₀`, with `a₀ μ₀ = a₂ a₁`. Then there are a curve `λ : ℝ → ℂ` and `λ' ∈ ℂ` such
that `λ(μ)³ + a₂ λ(μ)² + a₁ λ(μ) + a₀(μ) = 0` for every `μ` near `μ₀`, `λ(μ₀) = iω`, `λ` has
derivative `λ'` at `μ₀`, and `Re λ' = d / (2 (a₁ + a₂²))`. -/
theorem exists_root_curve {a₁ a₂ d μ₀ : ℝ} {a₀ : ℝ → ℝ} (ha₁ : 0 < a₁)
    (h₀ : a₀ μ₀ = a₂ * a₁) (hd : HasDerivAt a₀ d μ₀) :
    ∃ (lam : ℝ → ℂ) (lam' : ℂ),
      (∀ᶠ μ in 𝓝 μ₀, lam μ ^ 3 + (a₂ : ℂ) * lam μ ^ 2 + (a₁ : ℂ) * lam μ + (a₀ μ : ℂ) = 0) ∧
      lam μ₀ = (√a₁ : ℂ) * Complex.I ∧ HasDerivAt lam lam' μ₀ ∧
      lam'.re = d / (2 * (a₁ + a₂ ^ 2)) := by
  set z₀ : ℂ := (√a₁ : ℂ) * Complex.I with hz₀
  have hz₀sq : z₀ ^ 2 = -(a₁ : ℂ) := sqrt_mul_I_sq ha₁.le
  set q : ℂ → ℂ := fun z => z ^ 3 + (a₂ : ℂ) * z ^ 2 + (a₁ : ℂ) * z with hq_def
  set q' : ℂ := 3 * z₀ ^ 2 + (a₂ : ℂ) * (2 * z₀) + (a₁ : ℂ) with hq'_def
  have hq : HasStrictDerivAt q q' z₀ := by
    have h3 : HasStrictDerivAt (fun z : ℂ => z ^ 3) (3 * z₀ ^ 2) z₀ := by
      simpa using hasStrictDerivAt_pow 3 z₀
    have h2 : HasStrictDerivAt (fun z : ℂ => z ^ 2) (2 * z₀) z₀ := by
      simpa using hasStrictDerivAt_pow 2 z₀
    have h1 : HasStrictDerivAt (fun z : ℂ => (a₁ : ℂ) * z) (a₁ : ℂ) z₀ := by
      simpa using (hasStrictDerivAt_id z₀).const_mul (a₁ : ℂ)
    exact (h3.add (h2.const_mul (a₂ : ℂ))).add h1
  have hq'_eq : q' = (-2 * a₁ : ℝ) + (2 * a₂ * √a₁ : ℝ) * Complex.I := by
    rw [hq'_def, hz₀sq, hz₀]
    push_cast
    ring
  have hq'_ne : q' ≠ 0 := by
    intro h0
    have := congrArg Complex.re h0
    rw [hq'_eq] at this
    simp at this
    linarith
  have hqz₀ : q z₀ = -((a₂ * a₁ : ℝ) : ℂ) := by
    have e3 : z₀ ^ 3 = z₀ ^ 2 * z₀ := by ring
    simp only [hq_def, e3, hz₀sq]
    push_cast
    ring
  set g := hq.localInverse q q' z₀ hq'_ne with hg_def
  set h : ℝ → ℂ := fun μ => -((a₀ μ : ℝ) : ℂ) with hh_def
  have hhμ₀ : h μ₀ = q z₀ := by
    change -((a₀ μ₀ : ℝ) : ℂ) = q z₀
    rw [hqz₀, h₀]
  have hh : HasDerivAt h (-(d : ℂ)) μ₀ := hd.ofReal_comp.neg
  have htend : Tendsto h (𝓝 μ₀) (𝓝 (q z₀)) := by
    rw [← hhμ₀]
    exact hh.continuousAt.tendsto
  refine ⟨g ∘ h, q'⁻¹ * -(d : ℂ), ?_, ?_, ?_, ?_⟩
  · filter_upwards [htend.eventually (hq.eventually_right_inverse hq'_ne)] with μ hμ
    have hμ' : q (g (h μ)) = h μ := hμ
    simp only [Function.comp_apply]
    simp only [hq_def, hh_def] at hμ'
    linear_combination hμ'
  · change g (h μ₀) = z₀
    rw [hhμ₀]
    exact (hq.eventually_left_inverse hq'_ne).self_of_nhds
  · have hg : HasDerivAt g q'⁻¹ (h μ₀) := by
      rw [hhμ₀]
      exact (hq.to_localInverse hq'_ne).hasDerivAt
    exact hg.comp μ₀ hh
  · have hns : Complex.normSq q' = 4 * a₁ * (a₁ + a₂ ^ 2) := by
      have hs2 : √a₁ ^ 2 = a₁ := Real.sq_sqrt ha₁.le
      rw [hq'_eq, Complex.normSq_add_mul_I]
      linear_combination (4 * a₂ ^ 2) * hs2
    have hre : q'.re = -2 * a₁ := by rw [hq'_eq]; simp
    rw [Complex.mul_re, Complex.inv_re, Complex.inv_im, hns, hre]
    simp only [Complex.neg_re, Complex.ofReal_re, Complex.neg_im, Complex.ofReal_im, neg_zero,
      mul_zero, sub_zero]
    have h1 : (0 : ℝ) < a₁ + a₂ ^ 2 := by positivity
    field_simp
    ring

end MathlibExt.CubicHopf
