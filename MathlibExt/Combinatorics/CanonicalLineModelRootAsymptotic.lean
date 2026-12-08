/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import MathlibExt.Combinatorics.CanonicalLineInterlacing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Asymptotics of the largest model root on the canonical line

In each positive dimension $d$, choose a root of maximal norm of
$M_d = \binom{X+d}{d} + \binom{X}{d}$. Its distance from $-1/2$ differs from $d^2/\pi$ by
at most $\pi$ for $d \ge 2$, hence by $O(1)$ as $d$ tends to infinity.

## References

* Max Kölbl, *Properties of Ehrhart Polynomials Whose Roots Lie on the Canonical Line*,
  INTEGERS 25 (2025), Article A68, pp. 1–19, Theorem 3.
* Benjamin Braun and Mike Develin, *Ehrhart Polynomial Roots and Stanley's Non-negativity
  Theorem*, Contemporary Mathematics 452 (2008), pp. 67–78, Theorem 2.3 and equation (2.2).
  The proof here uses `basis_eq_paired`, `roots_paired`, `height_mono`, and `phase_height`
  from `MathlibExt.Combinatorics.CanonicalLineInterlacing`, via its public root-height theorem.
* Christian Bey, Martin Henk, and Jörg M. Wills, *Notes on the Roots of Ehrhart Polynomials*,
  Discrete & Computational Geometry 38 (2007), pp. 81–98, Theorem 1.7.
  Braun and Develin credit its phase method for a different polynomial family.
* Fernando Rodriguez-Villegas, *On the Zeros of Certain Polynomials*, Proceedings of the
  American Mathematical Society 130 (2002), pp. 2251–2254, Section 1. Braun and Develin
  use this unit-circle result for the root locus; here the ordered phase roots give the locus.
-/

namespace MetaMathlibExt

open Filter Polynomial Real

@[expose] public noncomputable section

/-- **Complex binomial polynomial.** For an integer $n$ and a natural number $d$, the complex
binomial polynomial $\binom{X+n}{d} \in \mathbb{C}[X]$ is
$$\binom{X+n}{d} = \frac{1}{d!} \prod_{i=0}^{d-1} (X + n - i).$$

Source: Max Kölbl, *Properties of Ehrhart Polynomials Whose Roots Lie on the Canonical Line*,
INTEGERS 25 (2025), Article A68, Theorem 3 (quoting Braun and Develin, Theorem 2.3).
-/
public def complexBinomialPolynomial (n : ℤ) (d : ℕ) : Polynomial ℂ :=
  ((d.factorial : ℂ)⁻¹) •
    ∏ i ∈ Finset.range d, (X + C ((n - (i : ℤ) : ℤ) : ℂ))

/-- **Model polynomial.** For a natural number $d$, the model polynomial is the complex
polynomial $M_d = \binom{X+d}{d} + \binom{X}{d}$, where for an integer $n$ the binomial
polynomial $\binom{X+n}{d}$ is $\frac{1}{d!}\prod_{i=0}^{d-1} (X + n - i)$.

For $d \ge 1$, $d!\,M_d$ is the symmetric basis polynomial $p^d_0$; the paper emphasizes that
$M_d$ need not be an Ehrhart polynomial.

Source: Max Kölbl, *Properties of Ehrhart Polynomials Whose Roots Lie on the Canonical Line*,
INTEGERS 25 (2025), Article A68, Theorem 3 (quoting Braun and Develin, Theorem 2.3).
-/
public def modelPolynomial (d : ℕ) : Polynomial ℂ :=
  complexBinomialPolynomial d d + complexBinomialPolynomial 0 d

/-- **Evaluation of the model polynomial.** The value of $M_d$ at $z$ is the sum of
 the two falling factorials at $z+d$ and $z$, divided by $d!$. -/
public theorem eval_modelPolynomial (d : ℕ) (z : ℂ) :
    (modelPolynomial d).eval z = (d.factorial : ℂ)⁻¹ *
      ((∏ j ∈ Finset.range d, (z + (((d : ℤ) - j : ℤ) : ℂ))) +
        ∏ j ∈ Finset.range d, (z + (((0 : ℤ) - j : ℤ) : ℂ))) := by
  simp [modelPolynomial, complexBinomialPolynomial, mul_add, Polynomial.eval_prod]

private theorem modelPolynomial_eq_smul_pBasis {d : ℕ} (hd : 0 < d) :
    modelPolynomial d = (d.factorial : ℂ)⁻¹ • pBasis d 0 := by
  rw [pBasis_zero_eq_falling_products d hd, smul_add]
  rfl

private theorem abs_height_sub_le_pi {d : ℕ} (hd : 0 < d) {t : ℝ} (ht : 0 < t)
    (hphase : (∑ j ∈ Finset.range d, arctan (((j : ℝ) + 1 / 2) / t)) = π / 2) :
    |t - (d : ℝ) ^ 2 / π| ≤ π := by
  have hsum : (∑ j ∈ Finset.range d, ((j : ℝ) + 1 / 2)) = (d : ℝ) ^ 2 / 2 := by
    have h := congrArg (fun n : ℕ => (n : ℝ)) (Finset.sum_range_id_mul_two d)
    push_cast [Nat.cast_sub hd] at h
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    linarith
  let s := √(t ^ 2 + (d : ℝ) ^ 2)
  have hs : 0 < s := sqrt_pos.2 (by positivity)
  have hs_sq : s ^ 2 = t ^ 2 + (d : ℝ) ^ 2 := sq_sqrt (by positivity)
  have hupper : t ≤ (d : ℝ) ^ 2 / π := by
    have h := Finset.sum_le_sum fun j (_ : j ∈ Finset.range d) =>
      arctan_le_self (show 0 ≤ (((j : ℝ) + 1 / 2) / t) by positivity)
    rw [hphase, ← Finset.sum_div, hsum] at h
    exact (le_div_iff₀ pi_pos).2 (by linarith [(le_div_iff₀ ht).1 h])
  -- Using sin(arctan(a/t)) bounds the summands below without a Taylor estimate.
  have hlower : (d : ℝ) ^ 2 / π ≤ s := by
    have hterm (j : ℕ) (hj : j ∈ Finset.range d) :
        ((j : ℝ) + 1 / 2) / s ≤ arctan (((j : ℝ) + 1 / 2) / t) := by
      let a : ℝ := (j : ℝ) + 1 / 2
      have ha : 0 < a := by dsimp [a]; positivity
      have had : a ≤ d := by
        have hjd : ((j : ℝ) + 1) ≤ d := by exact_mod_cast Finset.mem_range.mp hj
        dsimp [a]
        linarith
      have hscaled : t * √(1 + (a / t) ^ 2) ≤ s := by
        apply (sq_le_sq₀ (by positivity) hs.le).mp
        calc
          (t * √(1 + (a / t) ^ 2)) ^ 2 = t ^ 2 + a ^ 2 := by
            rw [mul_pow, sq_sqrt (by positivity)]
            field_simp
          _ ≤ s ^ 2 := by
            rw [hs_sq]
            exact add_le_add_right (pow_le_pow_left₀ ha.le had 2) _
      calc
        a / s ≤ a / (t * √(1 + (a / t) ^ 2)) :=
          div_le_div_of_nonneg_left ha.le (by positivity) hscaled
        _ = sin (arctan (a / t)) := by rw [sin_arctan, div_div]
        _ ≤ _ := sin_le (arctan_nonneg.mpr (by positivity))
    have h := Finset.sum_le_sum hterm
    rw [hphase, ← Finset.sum_div, hsum] at h
    exact (div_le_iff₀ pi_pos).2 (by linarith [(div_le_iff₀ hs).1 h])
  let x := (d : ℝ) ^ 2 / π
  have hx : 0 < x := by dsimp [x]; positivity
  have hprod : (x - t) * x ≤ (d : ℝ) ^ 2 := calc
    _ ≤ (x - t) * (x + t) :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_right ht.le) (sub_nonneg.mpr hupper)
    _ = x ^ 2 - t ^ 2 := by ring
    _ ≤ _ := by linarith [pow_le_pow_left₀ hx.le hlower 2]
  have hπx : π * x = (d : ℝ) ^ 2 := by dsimp [x]; field_simp
  rw [← hπx] at hprod
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hupper)]
  exact le_of_mul_le_mul_right hprod hx

private theorem centered_norm_eq_height {z : ℂ} {t : ℝ} (ht : 0 < t)
    (hre : z.re = -(1 / 2)) (him : |z.im| ≤ t)
    (hnorm : ‖(⟨-(1 / 2), t⟩ : ℂ)‖ ≤ ‖z‖) : ‖z + (1 / 2 : ℝ)‖ = t := by
  have hpoint := Complex.sq_norm_sub_sq_re (⟨-(1 / 2), t⟩ : ℂ)
  have hz := Complex.sq_norm_sub_sq_re z
  rw [hre] at hz
  have hs := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  have habs : |z.im| = t := by
    refine him.antisymm ((sq_le_sq₀ ht.le (abs_nonneg _)).mp ?_)
    rw [sq_abs]
    change ‖(⟨-(1 / 2), t⟩ : ℂ)‖ ^ 2 - (-(1 / 2 : ℝ)) ^ 2 = t ^ 2 at hpoint
    linarith
  have hcenter : z + (1 / 2 : ℝ) = (z.im : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [hre, Complex.mul_re, Complex.mul_im]
  rw [hcenter]
  simpa [norm_mul, Complex.norm_real, Real.norm_eq_abs] using habs

/-- **Asymptotics of the largest root of the model polynomial.** For $d \ge 0$ let
$M_d = \binom{X+d}{d} + \binom{X}{d}$ be the model polynomial. Let $(\beta_d)_{d \ge 0}$ be a
sequence of complex numbers such that for every $d \ge 1$, $\beta_d$ is a root of $M_d$ and
$|\gamma| \le |\beta_d|$ for every root $\gamma$ of $M_d$. Then
$|\beta_d + \tfrac12| - d^2/\pi = O(1)$ as $d \to \infty$.

No condition is placed on $\beta_0$ because $M_0$ is constant; this does not affect the
asymptotic statement.

Source: Max Kölbl, *Properties of Ehrhart Polynomials Whose Roots Lie on the Canonical Line*,
INTEGERS 25 (2025), Article A68, Theorem 3 (quoting Braun and Develin, Theorem 2.3).
-/
public theorem maximal_model_root_asymptotic :
    ∀ β : ℕ → ℂ,
      (∀ d, 0 < d →
        (modelPolynomial d).IsRoot (β d) ∧
          ∀ γ : ℂ, (modelPolynomial d).IsRoot γ →
            ‖γ‖ ≤ ‖β d‖) →
      (fun d => ‖β d + (1 / 2 : ℝ)‖ - (d : ℝ) ^ 2 / Real.pi)
        =O[atTop] (fun _ : ℕ => (1 : ℝ)) := by
  intro β hβ
  refine Asymptotics.isBigO_iff.mpr ⟨π, (eventually_ge_atTop 2).mono ?_⟩
  intro d hd
  have hd' : 0 < d := by omega
  have hscalar : ((d.factorial : ℂ)⁻¹) ≠ 0 :=
    inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d))
  have hroots (z : ℂ) : (modelPolynomial d).IsRoot z ↔ (pBasis d 0).IsRoot z := by
    simp [Polynomial.IsRoot, modelPolynomial_eq_smul_pBasis hd', Polynomial.eval_smul, hscalar]
  obtain ⟨t, ht, hroot, hphase, hall⟩ := pBasis_zero_maximal_root_height d hd
  obtain ⟨hβroot, hmax⟩ := hβ d hd'
  obtain ⟨hre, him⟩ := hall (β d) ((hroots _).mp hβroot)
  have hnorm := centered_norm_eq_height ht hre him (hmax _ ((hroots _).mpr hroot))
  change ‖‖β d + (1 / 2 : ℝ)‖ - (d : ℝ) ^ 2 / π‖ ≤ π * ‖(1 : ℝ)‖
  rw [hnorm, Real.norm_eq_abs]
  simpa using abs_height_sub_le_pi hd' ht hphase

end
end MetaMathlibExt
