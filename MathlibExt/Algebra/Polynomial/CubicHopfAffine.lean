/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Polynomial.CubicHopf
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.FieldTheory.IsRealClosed.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Hopf crossings in affine families of real cubics

`MathlibExt.CubicHopf` treats a monic real cubic `X³ + a₂ X² + a₁ X + a₀` on the Routh–Hurwitz
boundary `a₀ = a₂ a₁` when only `a₀` moves with a parameter. Here all three coefficients move
affinely with a real parameter `μ`:

  `X³ + (a₂ + (μ - μ₀) e₂) X² + (a₁ + (μ - μ₀) e₁) X + (a₀ + (μ - μ₀) e₀)`.

This happens for the linearization of a three-dimensional system in which one rate multiplies
a whole row of the Jacobian matrix. The Routh–Hurwitz quantity `a₂(μ) a₁(μ) - a₀(μ)` of such a
family is a quadratic in `μ`, and its sign is read off from its coefficients.

## Main results

* `exists_root_curve_affine`: if `a₁ > 0`, `a₀ = a₂ a₁` and `s = e₂ a₁ + a₂ e₁ - e₀ ≠ 0`, a root
  curve `λ` through `iω`, `ω = √a₁`, is differentiable at `μ₀` with
  `Re λ'(μ₀) = -s / (2 (a₁ + a₂²))`; `s` is the derivative of `a₂(μ) a₁(μ) - a₀(μ)` at `μ₀`.
* `exists_root_re_pos`: if `a₂ ≥ 0`, `a₁ ≥ 0` and `a₂ a₁ < a₀`, the cubic
  `X³ + a₂ X² + a₁ X + a₀` has a root with positive real part. The hypotheses imply `a₀ > 0`.
* `quadratic_pos_of_pos`, `quadratic_eq_mul_sq_of_eq_zero`, `quadratic_neg_iff_of_neg`: for
  `b₀ > 0` and `b₂ > 0`, the sign of `b₀ x² + b₁ x + b₂` on `x ≥ 0` according to the sign of
  `b₁ + 2 √(b₀ b₂)`.

## References

* R. Della Marca, A. d'Onofrio, M. Sensi and S. Sottile, *A geometric analysis of the impact of
  large but finite switching rates on vaccination evolutionary games*, arXiv:2303.14248v1 (2023),
  Section 3, proof of Theorem 2 (the quadratic `f(k) = b₀ k² + b₁ k + b₂` and its roots, and the
  non-zero speed `f'(kᵢ) = ±√Δ`).
* J. E. Marsden and M. McCracken, *The Hopf Bifurcation and Its Applications*, Springer (1976)
  (the eigenvalue crossing condition).
-/

@[expose] public section

open Polynomial Filter
open scoped Topology

namespace MathlibExt.CubicHopf

/-- **Transversal root curve of an affine family of real cubics.** Let `a₁ > 0`, `ω = √a₁`,
`a₀ = a₂ a₁` and `s = e₂ a₁ + a₂ e₁ - e₀ ≠ 0`. For the family
`z³ + (a₂ + (μ - μ₀) e₂) z² + (a₁ + (μ - μ₀) e₁) z + (a₀ + (μ - μ₀) e₀)` there are a curve
`λ : ℝ → ℂ` and `λ' ∈ ℂ` such that `λ(μ)` is a root for every `μ` near `μ₀`, `λ(μ₀) = iω`, `λ` has
derivative `λ'` at `μ₀`, and `Re λ' = -s / (2 (a₁ + a₂²))`.

Source: Della Marca, d'Onofrio, Sensi and Sottile (2023), arXiv:2303.14248v1, Section 3, proof of
Theorem 2 (non-zero speed of the Routh–Hurwitz function at a Hopf point); Marsden and McCracken
(1976) (the eigenvalue crossing condition). -/
theorem exists_root_curve_affine {a₀ a₁ a₂ e₀ e₁ e₂ μ₀ : ℝ} (ha₁ : 0 < a₁)
    (h₀ : a₀ = a₂ * a₁) (hs : e₂ * a₁ + a₂ * e₁ - e₀ ≠ 0) :
    ∃ (lam : ℝ → ℂ) (lam' : ℂ),
      (∀ᶠ μ in 𝓝 μ₀, lam μ ^ 3 + ((a₂ + (μ - μ₀) * e₂ : ℝ) : ℂ) * lam μ ^ 2 +
        ((a₁ + (μ - μ₀) * e₁ : ℝ) : ℂ) * lam μ + ((a₀ + (μ - μ₀) * e₀ : ℝ) : ℂ) = 0) ∧
      lam μ₀ = (√a₁ : ℂ) * Complex.I ∧ HasDerivAt lam lam' μ₀ ∧
      lam'.re = -(e₂ * a₁ + a₂ * e₁ - e₀) / (2 * (a₁ + a₂ ^ 2)) := by
  have hsq : 0 < √a₁ := Real.sqrt_pos.2 ha₁
  have hs2 : √a₁ ^ 2 = a₁ := Real.sq_sqrt ha₁.le
  set z₀ : ℂ := (√a₁ : ℂ) * Complex.I with hz₀
  have hz₀sq : z₀ ^ 2 = -(a₁ : ℂ) := sqrt_mul_I_sq ha₁.le
  set R : ℂ → ℂ := fun z => z ^ 3 + (a₂ : ℂ) * z ^ 2 + (a₁ : ℂ) * z + (a₀ : ℂ) with hR
  set T : ℂ → ℂ := fun z => (e₂ : ℂ) * z ^ 2 + (e₁ : ℂ) * z + (e₀ : ℂ) with hT
  set R' : ℂ := 3 * z₀ ^ 2 + (a₂ : ℂ) * (2 * z₀) + (a₁ : ℂ) with hR'
  set T' : ℂ := (e₂ : ℂ) * (2 * z₀) + (e₁ : ℂ) with hT'
  have h2d : HasStrictDerivAt (fun z : ℂ => z ^ 2) (2 * z₀) z₀ := by
    simpa using hasStrictDerivAt_pow 2 z₀
  have hRd : HasStrictDerivAt R R' z₀ := by
    have h3 : HasStrictDerivAt (fun z : ℂ => z ^ 3) (3 * z₀ ^ 2) z₀ := by
      simpa using hasStrictDerivAt_pow 3 z₀
    have h1 : HasStrictDerivAt (fun z : ℂ => (a₁ : ℂ) * z) (a₁ : ℂ) z₀ := by
      simpa using (hasStrictDerivAt_id z₀).const_mul (a₁ : ℂ)
    exact ((h3.add (h2d.const_mul (a₂ : ℂ))).add h1).add_const _
  have hTd : HasStrictDerivAt T T' z₀ := by
    have h1 : HasStrictDerivAt (fun z : ℂ => (e₁ : ℂ) * z) (e₁ : ℂ) z₀ := by
      simpa using (hasStrictDerivAt_id z₀).const_mul (e₁ : ℂ)
    exact ((h2d.const_mul (e₂ : ℂ)).add h1).add_const _
  have hRz : R z₀ = 0 := by
    have e3 : z₀ ^ 3 = z₀ ^ 2 * z₀ := by ring
    simp only [hR, e3, hz₀sq, h₀]
    push_cast
    ring
  have hTz : T z₀ = ((e₀ - e₂ * a₁ : ℝ) : ℂ) + ((e₁ * √a₁ : ℝ) : ℂ) * Complex.I := by
    simp only [hT, hz₀sq]
    rw [hz₀]
    push_cast
    ring
  have hR'eq : R' = ((-2 * a₁ : ℝ) : ℂ) + ((2 * a₂ * √a₁ : ℝ) : ℂ) * Complex.I := by
    rw [hR', hz₀sq, hz₀]
    push_cast
    ring
  have hTre : (T z₀).re = e₀ - e₂ * a₁ := by rw [hTz]; simp
  have hTim : (T z₀).im = e₁ * √a₁ := by rw [hTz]; simp
  have hRre : R'.re = -2 * a₁ := by rw [hR'eq]; simp
  have hRim : R'.im = 2 * a₂ * √a₁ := by rw [hR'eq]; simp
  have hR'ne : R' ≠ 0 := by
    intro h0
    have := congrArg Complex.re h0
    rw [hRre, Complex.zero_re] at this
    linarith
  have hTne : T z₀ ≠ 0 := by
    intro h0
    have hre := congrArg Complex.re h0
    have him := congrArg Complex.im h0
    rw [hTre, Complex.zero_re] at hre
    rw [hTim, Complex.zero_im] at him
    have he₁ : e₁ = 0 := (mul_eq_zero.1 him).resolve_right hsq.ne'
    apply hs
    rw [he₁]
    linarith
  set D : ℂ := -(R' / T z₀) with hD
  have hDne : D ≠ 0 := neg_ne_zero.2 (div_ne_zero hR'ne hTne)
  set h : ℂ → ℂ := fun z => -(R z / T z) with hh
  have hhd : HasStrictDerivAt h D z₀ := by
    have h1 := (hRd.div hTd hTne).neg
    have e : -((R' * T z₀ - R z₀ * T') / T z₀ ^ 2) = D := by
      rw [hRz, zero_mul, sub_zero, sq, mul_div_mul_right _ _ hTne]
    rw [e] at h1
    exact h1
  have hhz : h z₀ = 0 := by simp only [hh, hRz, zero_div, neg_zero]
  set g := hhd.localInverse h D z₀ hDne with hg
  have hgd : HasStrictDerivAt g D⁻¹ (h z₀) := hhd.to_localInverse hDne
  have hgz : g (h z₀) = z₀ := (hhd.eventually_left_inverse hDne).self_of_nhds
  set φ : ℝ → ℂ := fun μ => ((μ - μ₀ : ℝ) : ℂ) with hφ
  have hφd : HasDerivAt φ ((1 : ℝ) : ℂ) μ₀ := ((hasDerivAt_id μ₀).sub_const μ₀).ofReal_comp
  have hφ0 : φ μ₀ = h z₀ := by simp [hφ, hhz]
  have hφt : Tendsto φ (𝓝 μ₀) (𝓝 (h z₀)) := by
    rw [← hφ0]
    exact hφd.continuousAt.tendsto
  have hTg : ∀ᶠ μ in 𝓝 μ₀, T (g (φ μ)) ≠ 0 := by
    have hc : Tendsto (fun μ => T (g (φ μ))) (𝓝 μ₀) (𝓝 (T z₀)) := by
      have h1 : Tendsto g (𝓝 (h z₀)) (𝓝 z₀) := by
        have h2 := hgd.hasDerivAt.continuousAt.tendsto
        rwa [hgz] at h2
      exact (hTd.hasDerivAt.continuousAt.tendsto.comp h1).comp hφt
    exact hc.eventually_ne hTne
  refine ⟨g ∘ φ, D⁻¹ * ((1 : ℝ) : ℂ), ?_, ?_, ?_, ?_⟩
  · filter_upwards [hφt.eventually (hhd.eventually_right_inverse hDne), hTg] with μ hμ hT0
    have hμ' : -(R (g (φ μ)) / T (g (φ μ))) = φ μ := hμ
    have key : R (g (φ μ)) = -(φ μ) * T (g (φ μ)) := by
      rw [← div_eq_iff hT0]
      linear_combination -hμ'
    simp only [hR, hT] at key
    simp only [Function.comp_apply, hφ] at key ⊢
    push_cast at key ⊢
    linear_combination key
  · change g (φ μ₀) = z₀
    rw [hφ0, hgz]
  · have hg' : HasDerivAt g D⁻¹ (φ μ₀) := by
      rw [hφ0]
      exact hgd.hasDerivAt
    exact hg'.comp μ₀ hφd
  · have hinv : D⁻¹ * ((1 : ℝ) : ℂ) = -(T z₀ / R') := by
      rw [Complex.ofReal_one, mul_one, hD, inv_neg, inv_div]
    have hN : Complex.normSq R' = 4 * a₁ * (a₁ + a₂ ^ 2) := by
      rw [hR'eq, Complex.normSq_add_mul_I]
      linear_combination (4 * a₂ ^ 2) * hs2
    have hprod : e₁ * √a₁ * (2 * a₂ * √a₁) = 2 * a₂ * e₁ * a₁ := by
      linear_combination (2 * a₂ * e₁) * hs2
    rw [hinv, Complex.neg_re, Complex.div_re, hN, hTre, hTim, hRre, hRim, hprod]
    have h1 : (0 : ℝ) < a₁ + a₂ ^ 2 := by positivity
    field_simp
    ring

/-- **A real cubic beyond the Routh–Hurwitz boundary has a root in the right half-plane.** If
`a₂ ≥ 0`, `a₁ ≥ 0` and `a₂ a₁ < a₀`, then `z³ + a₂ z² + a₁ z + a₀` has a complex root
`z` with `Re z > 0`. The hypotheses imply `a₀ > 0` since `a₂ a₁ ≥ 0`.

Source: Della Marca, d'Onofrio, Sensi and Sottile (2023), arXiv:2303.14248v1, Section 3, proof of
Theorem 2 (loss of stability when `a₁ a₂ - a₃ < 0`); K. J. Åström and R. M. Murray, *Feedback
Systems*, 2nd ed. (2021), §2.2 (the Routh–Hurwitz condition for cubics). -/
theorem exists_root_re_pos {a₀ a₁ a₂ : ℝ} (ha₂ : 0 ≤ a₂) (ha₁ : 0 ≤ a₁) (h : a₂ * a₁ < a₀) :
    ∃ z : ℂ, z ^ 3 + (a₂ : ℂ) * z ^ 2 + (a₁ : ℂ) * z + (a₀ : ℂ) = 0 ∧ 0 < z.re := by
  have ha₀ : 0 < a₀ := lt_of_le_of_lt (mul_nonneg ha₂ ha₁) h
  let p : Polynomial ℝ := .X ^ 3 + (.C a₂ * .X ^ 2 + .C a₁ * .X) + .C a₀
  have hp : p.natDegree = 3 := by
    have h₁ : (Polynomial.C a₁ * Polynomial.X).natDegree ≤ 2 :=
      (by simpa only [pow_one] using Polynomial.natDegree_C_mul_X_pow_le a₁ 1 :
        (Polynomial.C a₁ * Polynomial.X).natDegree ≤ 1).trans (by decide)
    have h₂ : (Polynomial.C a₂ * Polynomial.X ^ 2 + Polynomial.C a₁ * Polynomial.X).natDegree
        ≤ 2 := Polynomial.natDegree_add_le_of_degree_le
      (Polynomial.natDegree_C_mul_X_pow_le a₂ 2) h₁
    dsimp only [p]
    rw [Polynomial.natDegree_add_C, Polynomial.natDegree_add_eq_left_of_natDegree_lt,
      Polynomial.natDegree_X_pow]
    rw [Polynomial.natDegree_X_pow]
    exact h₂.trans_lt (by decide)
  obtain ⟨x, hx⟩ := IsRealClosed.exists_isRoot_of_odd_natDegree (f := p) (by rw [hp]; decide)
  have hroot : x ^ 3 + a₂ * x ^ 2 + a₁ * x + a₀ = 0 := by
    simpa [p, Polynomial.IsRoot, add_assoc] using hx
  have hx0 : x < 0 := by
    by_contra! hn
    have : 0 < x ^ 3 + a₂ * x ^ 2 + a₁ * x + a₀ := by positivity
    linarith
  set r : ℝ := -x with hr
  have hrpos : 0 < r := by rw [hr]; linarith
  set b : ℝ := a₂ - r with hb
  set c : ℝ := a₁ - r * b with hc
  have h₀ : a₀ = r * c := by
    rw [hc, hb, hr]
    linear_combination hroot
  have hdet : a₂ * a₁ - a₀ = b * (r * (r + b) + c) := by
    rw [h₀, hc, hb]
    ring
  have hcpos : 0 < c := pos_of_mul_pos_right (h₀ ▸ ha₀) hrpos.le
  have hbneg : b < 0 := by
    by_contra! hb0
    have hrb : r + b = a₂ := by rw [hb]; ring
    have : 0 ≤ b * (r * (r + b) + c) := by
      rw [hrb]
      positivity
    linarith
  obtain ⟨v, hv⟩ := IsAlgClosed.exists_pow_nat_eq ((b : ℂ) ^ 2 - 4 * (c : ℂ)) two_pos
  have ha2c : (a₂ : ℂ) = (r : ℂ) + (b : ℂ) := by rw [hb]; push_cast; ring
  have ha1c : (a₁ : ℂ) = (r : ℂ) * (b : ℂ) + (c : ℂ) := by rw [hc]; push_cast; ring
  have ha0c : (a₀ : ℂ) = (r : ℂ) * (c : ℂ) := by rw [h₀]; push_cast; ring
  have hroot' : ∀ w : ℂ, w = (-(b : ℂ) + v) / 2 ∨ w = (-(b : ℂ) - v) / 2 →
      w ^ 3 + (a₂ : ℂ) * w ^ 2 + (a₁ : ℂ) * w + (a₀ : ℂ) = 0 := by
    rintro w (rfl | rfl)
    · rw [ha2c, ha1c, ha0c]
      linear_combination ((((-(b : ℂ) + v) / 2) + (r : ℂ)) / 4) * hv
    · rw [ha2c, ha1c, ha0c]
      linear_combination ((((-(b : ℂ) - v) / 2) + (r : ℂ)) / 4) * hv
  have hsum : ((-(b : ℂ) + v) / 2).re + ((-(b : ℂ) - v) / 2).re = -b := by
    simp only [Complex.div_re, Complex.add_re, Complex.sub_re, Complex.neg_re,
      Complex.ofReal_re]
    norm_num
    ring
  by_cases hz : 0 < ((-(b : ℂ) + v) / 2).re
  · exact ⟨_, hroot' _ (Or.inl rfl), hz⟩
  · refine ⟨_, hroot' _ (Or.inr rfl), ?_⟩
    linarith

/-- **A quadratic with positive end coefficients is positive on `x ≥ 0` when
`b₁ + 2 √(b₀ b₂) > 0`.** If `b₀ > 0`, `b₂ > 0` and `b₁ + 2 √(b₀ b₂) > 0`, then
`b₀ x² + b₁ x + b₂ > 0` for every `x ≥ 0`.

Source: Della Marca, d'Onofrio, Sensi and Sottile (2023), arXiv:2303.14248v1, Section 3, proof of
Theorem 2 (the sign of `f(k) = b₀ k² + b₁ k + b₂` according to the sign of `b₁ + 2 √(b₀ b₂)`). -/
theorem quadratic_pos_of_pos {b₀ b₁ b₂ : ℝ} (hb₀ : 0 < b₀) (hb₂ : 0 < b₂)
    (h : 0 < b₁ + 2 * √(b₀ * b₂)) {x : ℝ} (hx : 0 ≤ x) : 0 < b₀ * x ^ 2 + b₁ * x + b₂ := by
  have hs : √(b₀ * b₂) = √b₀ * √b₂ := Real.sqrt_mul hb₀.le b₂
  have h0 := Real.sq_sqrt hb₀.le
  have h2 := Real.sq_sqrt hb₂.le
  have e : b₀ * x ^ 2 + b₁ * x + b₂ =
      (√b₀ * x - √b₂) ^ 2 + (b₁ + 2 * √(b₀ * b₂)) * x := by
    rw [hs]
    linear_combination (-x ^ 2) * h0 - h2
  rcases hx.eq_or_lt with rfl | hxpos
  · simpa using hb₂
  · rw [e]
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos h hxpos)

/-- **A quadratic with `b₁ + 2 √(b₀ b₂) = 0` is a perfect square.** If `b₀ > 0`, `b₂ ≥ 0` and
`b₁ + 2 √(b₀ b₂) = 0`, then `b₀ x² + b₁ x + b₂ = b₀ (x - √(b₂ / b₀))²` for every real `x`.

Source: Della Marca, d'Onofrio, Sensi and Sottile (2023), arXiv:2303.14248v1, Section 3, proof of
Theorem 2 (the factorization `Δ = (b₁ - 2 √(b₀ b₂)) (b₁ + 2 √(b₀ b₂))`). -/
theorem quadratic_eq_mul_sq_of_eq_zero {b₀ b₁ b₂ : ℝ} (hb₀ : 0 < b₀) (hb₂ : 0 ≤ b₂)
    (h : b₁ + 2 * √(b₀ * b₂) = 0) (x : ℝ) :
    b₀ * x ^ 2 + b₁ * x + b₂ = b₀ * (x - √(b₂ / b₀)) ^ 2 := by
  obtain ⟨s, hs, rfl⟩ : ∃ s : ℝ, 0 < s ∧ b₀ = s ^ 2 :=
    ⟨√b₀, Real.sqrt_pos.2 hb₀, (Real.sq_sqrt hb₀.le).symm⟩
  obtain ⟨t, ht, rfl⟩ : ∃ t : ℝ, 0 ≤ t ∧ b₂ = t ^ 2 :=
    ⟨√b₂, Real.sqrt_nonneg _, (Real.sq_sqrt hb₂).symm⟩
  have h1 : √(s ^ 2 * t ^ 2) = s * t := by
    rw [← mul_pow, Real.sqrt_sq (mul_nonneg hs.le ht)]
  have h2 : √(t ^ 2 / s ^ 2) = t / s := by
    rw [← div_pow, Real.sqrt_sq (div_nonneg ht hs.le)]
  rw [h1] at h
  rw [h2]
  have hb₁ : b₁ = -2 * (s * t) := by linarith
  rw [hb₁]
  field_simp
  ring

/-- **A quadratic with `b₁ + 2 √(b₀ b₂) < 0` is negative exactly between two positive roots.**
Let `b₀ > 0`, `b₂ > 0` and `b₁ + 2 √(b₀ b₂) < 0`, and put `Δ = b₁² - 4 b₀ b₂`,
`x₁ = (-b₁ - √Δ) / (2 b₀)` and `x₂ = (-b₁ + √Δ) / (2 b₀)`. Then `Δ > 0`, `0 < x₁ < x₂`,
`b₀ x² + b₁ x + b₂ = b₀ (x - x₁) (x - x₂)` for every `x`, this quadratic is negative exactly for
`x₁ < x < x₂`, and its derivative `2 b₀ x + b₁` equals `-√Δ` at `x₁` and `√Δ` at `x₂`.

Source: Della Marca, d'Onofrio, Sensi and Sottile (2023), arXiv:2303.14248v1, Section 3, proof of
Theorem 2 (two positive roots `k₁ < k₂` with `f < 0` exactly between them and
`f'(kᵢ) = ±√Δ`). -/
theorem quadratic_neg_iff_of_neg {b₀ b₁ b₂ : ℝ} (hb₀ : 0 < b₀) (hb₂ : 0 < b₂)
    (h : b₁ + 2 * √(b₀ * b₂) < 0) :
    0 < b₁ ^ 2 - 4 * b₀ * b₂ ∧
    0 < (-b₁ - √(b₁ ^ 2 - 4 * b₀ * b₂)) / (2 * b₀) ∧
    (-b₁ - √(b₁ ^ 2 - 4 * b₀ * b₂)) / (2 * b₀) < (-b₁ + √(b₁ ^ 2 - 4 * b₀ * b₂)) / (2 * b₀) ∧
    (∀ x, b₀ * x ^ 2 + b₁ * x + b₂ = b₀ * (x - (-b₁ - √(b₁ ^ 2 - 4 * b₀ * b₂)) / (2 * b₀)) *
      (x - (-b₁ + √(b₁ ^ 2 - 4 * b₀ * b₂)) / (2 * b₀))) ∧
    (∀ x, b₀ * x ^ 2 + b₁ * x + b₂ < 0 ↔
      (-b₁ - √(b₁ ^ 2 - 4 * b₀ * b₂)) / (2 * b₀) < x ∧
        x < (-b₁ + √(b₁ ^ 2 - 4 * b₀ * b₂)) / (2 * b₀)) ∧
    2 * b₀ * ((-b₁ - √(b₁ ^ 2 - 4 * b₀ * b₂)) / (2 * b₀)) + b₁ = -√(b₁ ^ 2 - 4 * b₀ * b₂) ∧
    2 * b₀ * ((-b₁ + √(b₁ ^ 2 - 4 * b₀ * b₂)) / (2 * b₀)) + b₁ = √(b₁ ^ 2 - 4 * b₀ * b₂) := by
  set Δ := b₁ ^ 2 - 4 * b₀ * b₂ with hΔ
  have ht0 : 0 ≤ √(b₀ * b₂) := Real.sqrt_nonneg _
  have ht2 : √(b₀ * b₂) ^ 2 = b₀ * b₂ := Real.sq_sqrt (mul_pos hb₀ hb₂).le
  have hΔpos : 0 < Δ := by nlinarith
  set s := √Δ with hs
  have hs0 : 0 < s := Real.sqrt_pos.2 hΔpos
  have hs2 : s ^ 2 = Δ := Real.sq_sqrt hΔpos.le
  have hb₁ : b₁ < 0 := by linarith
  have hslt : s < -b₁ := by nlinarith
  have h2b : 0 < 2 * b₀ := by positivity
  have hx₁ : 0 < (-b₁ - s) / (2 * b₀) := div_pos (by linarith) h2b
  have h12 : (-b₁ - s) / (2 * b₀) < (-b₁ + s) / (2 * b₀) :=
    div_lt_div_of_pos_right (by linarith) h2b
  have hfac : ∀ x, b₀ * x ^ 2 + b₁ * x + b₂ =
      b₀ * (x - (-b₁ - s) / (2 * b₀)) * (x - (-b₁ + s) / (2 * b₀)) := by
    intro x
    field_simp
    linear_combination hs2
  refine ⟨hΔpos, hx₁, h12, hfac, fun x => ?_, ?_, ?_⟩
  · rw [hfac]
    constructor
    · intro hx
      by_contra hc
      rcases not_and_or.1 hc with h1 | h1 <;> push Not at h1
      · nlinarith [mul_nonneg hb₀.le (mul_nonneg (sub_nonneg.2 h1)
          (sub_nonneg.2 (h1.trans h12.le)))]
      · nlinarith [mul_nonneg hb₀.le (mul_nonneg (sub_nonneg.2 h1)
          (sub_nonneg.2 (h12.le.trans h1)))]
    · rintro ⟨h1, h2⟩
      have : (x - (-b₁ - s) / (2 * b₀)) * (x - (-b₁ + s) / (2 * b₀)) < 0 :=
        mul_neg_of_pos_of_neg (by linarith) (by linarith)
      nlinarith
  · field_simp
    ring
  · field_simp
    ring

end MathlibExt.CubicHopf
