/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
/-
Portions of this file are adapted from:

`SpherePacking/ModularForms/FG/Positivity.lean`
(Sphere-Packing-Lean, https://github.com/thefundamentaltheor3m/Sphere-Packing-Lean, at commit
5df95c5124ba691f0d377dbe8a54d6972276b0ef):
Copyright (c) the Sphere-Packing-Lean contributors; the source file carries no copyright line
or author list of its own.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).

Changes made: ported to Lean 4.36 and Mathlib v4.36.0, moved into the `MathlibExt` namespace,
and adapted the statements and proofs to this file and to the current Mathlib API.
-/

module

public import MathlibExt.Geometry.SpherePacking.ModularForms.Dim24.Extremal
import Mathlib.Analysis.Real.Pi.Bounds
import MathlibExt.NumberTheory.ModularForms.SlashGenerators.Helpers

/-!
# Positivity of three quasimodular forms on the imaginary axis

For the "harder" inequality of the 24-dimensional sphere packing proof [CKMRV, Lemma A.3],
Lee uses three inhomogeneous quasimodular forms [Lee, Lemma 6.9 and (77)]:

* `J₁ = (5 E₂² + 4 E₄) / 36 - E₂ / 4 = ∑ (60 σ₃(n) - 40 n σ₁(n) + 6 σ₁(n)) qⁿ`,
* `J₂ = E₂ - E₆ = ∑ (504 σ₅(n) - 24 σ₁(n)) qⁿ`,
* `J₃ = E₂ E₄ - (9/10) E₄ - (1/10) E₆ = ∑ (720 n σ₃(n) - (2268/5) σ₅(n) - 216 σ₃(n)) qⁿ`.

The first two have nonnegative coefficients, so they are positive on the whole imaginary axis.
The third has a positive first coefficient and nonpositive later ones, so `e^{2πt} J₃(it)` is
increasing in `t`; it is positive at `t = 1` because `E₂(i) = 3/π`, `E₆(i) = 0` and `π < 10/3`
[Lee, Remark 6.10], hence `J₃(it) > 0` for `t ≥ 1`.

## Main definitions

* `leeJ₁`, `leeJ₂`, `leeJ₃`: the forms `J₁`, `J₂`, `J₃` above.

## Main statements

* `hasSum_qSeries_resToImagAxis_re`: a `q`-series with real coefficients on the imaginary axis.
* `E₂_resToImagAxis_one`, `E₆_resToImagAxis_one`: `E₂(i) = 3/π` and `E₆(i) = 0`.
* `E₄_pos`: `E₄` is positive on the imaginary axis.
* `leeJ₁_pos`, `leeJ₂_pos`: [Lee, Lemma 6.9, (73), (74)].
* `leeJ₃_pos`: `J₃(it) > 0` for `t ≥ 1` [Lee, proof of (77)].

## References

* [CKMRV] H. Cohn, A. Kumar, S. D. Miller, D. Radchenko, M. Viazovska, *The sphere packing
  problem in dimension 24*, Ann. of Math. 185 (2017), arXiv:1603.06518, Appendix A.
* [Lee] S. Lee, *Algebraic proof of modular form inequalities for optimal sphere packings*,
  arXiv:2406.14659, Section 6.3.
-/

namespace MathlibExt.Geometry.SpherePacking.Dim24
open ModularForm (E₄ E₆)
open EisensteinSeries

open MathlibExt.ImaginaryAxis MathlibExt.Quasimodular MathlibExt.SlashGenerators

open MathlibExt.QSeries
open UpperHalfPlane hiding I
open Complex Filter Topology ModularGroup

open scoped Real ArithmeticFunction.sigma

noncomputable section

/-- Lee's quasimodular form $J_1$ [Lee, (73)]: for $z \in \mathbb{H}$,
$J_1(z) = \big(5 E_2(z)^2 + 4 E_4(z)\big)/36 - E_2(z)/4$. -/
@[expose] public def leeJ₁ (z : ℍ) : ℂ := (5 * E2 z ^ 2 + 4 * E₄ z) / 36 - E2 z / 4

/-- Lee's quasimodular form $J_2$ [Lee, (74)]: for $z \in \mathbb{H}$,
$J_2(z) = E_2(z) - E_6(z)$. -/
@[expose] public def leeJ₂ (z : ℍ) : ℂ := E2 z - E₆ z

/-- Lee's quasimodular form $J_3$ [Lee, (77)]: for $z \in \mathbb{H}$,
$J_3(z) = E_2(z) E_4(z) - \tfrac{9}{10} E_4(z) - \tfrac{1}{10} E_6(z)$. -/
@[expose] public def leeJ₃ (z : ℍ) : ℂ := E2 z * E₄ z - 9 / 10 * E₄ z - 1 / 10 * E₆ z

/-! ### Divisor sums -/

private lemma pow_le_sigma (k : ℕ) {n : ℕ} (hn : n ≠ 0) : n ^ k ≤ σ k n := by
  rw [ArithmeticFunction.sigma_apply]
  exact Finset.single_le_sum (f := fun d => d ^ k) (fun _ _ => Nat.zero_le _)
    (Nat.mem_divisors_self n hn)

private lemma sigma_le_sum_range (k n : ℕ) : σ k n ≤ ∑ d ∈ Finset.range (n + 1), d ^ k := by
  rw [ArithmeticFunction.sigma_apply]
  exact Finset.sum_le_sum_of_subset fun d hd =>
    Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.divisor_le hd))

private lemma sum_range_pow_one (n : ℕ) :
    (∑ d ∈ Finset.range (n + 1), d ^ 1) * 2 = n * (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, add_mul, ih]; ring

private lemma sum_range_pow_three (n : ℕ) :
    (∑ d ∈ Finset.range (n + 1), d ^ 3) * 4 = n ^ 2 * (n + 1) ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, add_mul, ih]; ring

/-- `2 σ₁(n) ≤ n (n + 1)`. -/
private lemma sigma_one_mul_two_le (n : ℕ) : (σ 1 n : ℝ) * 2 ≤ n * (n + 1) := by
  have h := Nat.mul_le_mul_right 2 (sigma_le_sum_range 1 n)
  rw [sum_range_pow_one] at h
  exact_mod_cast h

/-- `4 σ₃(n) ≤ n² (n + 1)²`. -/
private lemma sigma_three_mul_four_le (n : ℕ) : (σ 3 n : ℝ) * 4 ≤ n ^ 2 * (n + 1) ^ 2 := by
  have h := Nat.mul_le_mul_right 4 (sigma_le_sum_range 3 n)
  rw [sum_range_pow_three] at h
  exact_mod_cast h

private lemma sigma_one_le_sigma_five (n : ℕ) : σ 1 n ≤ σ 5 n := by
  simp only [ArithmeticFunction.sigma_apply]
  refine Finset.sum_le_sum fun d _ => ?_
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  · exact Nat.pow_le_pow_right hd (by norm_num)

/-! ### `q`-series with real coefficients -/

private lemma _root_.MathlibExt.QSeries.IsPolyBounded.add' {a b : ℕ → ℂ} (ha : IsPolyBounded a)
    (hb : IsPolyBounded b) :
    IsPolyBounded (fun n => a n + b n) := by
  obtain ⟨C, k, h⟩ := ha
  obtain ⟨C', k', h'⟩ := hb
  have hC : 0 ≤ C := by
    have := h 0
    simp only [Nat.cast_zero, zero_add, one_pow, mul_one] at this
    exact (norm_nonneg _).trans this
  have hC' : 0 ≤ C' := by
    have := h' 0
    simp only [Nat.cast_zero, zero_add, one_pow, mul_one] at this
    exact (norm_nonneg _).trans this
  refine ⟨C + C', k + k', fun n => ?_⟩
  have h1 : (1 : ℝ) ≤ n + 1 := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hk : ((n : ℝ) + 1) ^ k ≤ ((n : ℝ) + 1) ^ (k + k') := pow_le_pow_right₀ h1 (by omega)
  have hk' : ((n : ℝ) + 1) ^ k' ≤ ((n : ℝ) + 1) ^ (k + k') := pow_le_pow_right₀ h1 (by omega)
  calc ‖a n + b n‖ ≤ ‖a n‖ + ‖b n‖ := norm_add_le _ _
    _ ≤ C * ((n : ℝ) + 1) ^ k + C' * ((n : ℝ) + 1) ^ k' := add_le_add (h n) (h' n)
    _ ≤ C * ((n : ℝ) + 1) ^ (k + k') + C' * ((n : ℝ) + 1) ^ (k + k') :=
        add_le_add (mul_le_mul_of_nonneg_left hk hC) (mul_le_mul_of_nonneg_left hk' hC')
    _ = (C + C') * ((n : ℝ) + 1) ^ (k + k') := by ring

/-- The `q`-series of a linear combination of three polynomially bounded sequences. -/
private lemma qSeries_lin {a b c : ℕ → ℂ} (ha : IsPolyBounded a) (hb : IsPolyBounded b)
    (hc : IsPolyBounded c) (x y w : ℂ) (z : ℍ) :
    qSeries (fun n => x * a n + y * b n + w * c n) z =
      x * qSeries a z + y * qSeries b z + w * qSeries c z := by
  have h := (((ha.summable z).hasSum.mul_left x).add ((hb.summable z).hasSum.mul_left y)).add
    ((hc.summable z).hasSum.mul_left w)
  unfold qSeries
  rw [← h.tsum_eq]
  exact tsum_congr fun n => by ring

private lemma isPolyBounded_lin {a b c : ℕ → ℂ} (ha : IsPolyBounded a) (hb : IsPolyBounded b)
    (hc : IsPolyBounded c) (x y w : ℂ) :
    IsPolyBounded (fun n => x * a n + y * b n + w * c n) :=
  ((ha.const_mul x).add' (hb.const_mul y)).add' (hc.const_mul w)

private lemma cexp_I_mul (n : ℕ) (t : ℝ) :
    cexp (2 * π * I * n * (I * t)) = (Real.exp (-2 * π * n * t) : ℂ) := by
  rw [Complex.ofReal_exp]
  congr 1
  push_cast
  ring_nf
  rw [I_sq]
  ring

/-- Let $a : \mathbb{N} \to \mathbb{C}$ be polynomially bounded ($\lvert a_n\rvert \le C (n+1)^k$
for some $C$ and $k$ and all $n$), with $a_n = r_n$ for real numbers $r_n$, and let $t > 0$. Then
the real series $\sum_{n \ge 0} r_n e^{-2\pi n t}$ converges to
$\operatorname{Re} \sum_{n \ge 0} a_n e^{2\pi i n (it)}$, the real part of the $q$-series of $a$
at $it$. -/
public theorem hasSum_qSeries_resToImagAxis_re {a : ℕ → ℂ} {r : ℕ → ℝ} (ha : IsPolyBounded a)
    (har : ∀ n, a n = r n) {t : ℝ} (ht : 0 < t) :
    HasSum (fun n => r n * Real.exp (-2 * π * n * t)) ((qSeries a).resToImagAxis t).re := by
  have h := Complex.hasSum_re (ha.summable ⟨I * t, by simp [ht]⟩).hasSum
  have hval : ((qSeries a).resToImagAxis t) = qSeries a ⟨I * t, by simp [ht]⟩ := by
    simp [Function.resToImagAxis, ht]
  rw [hval]
  refine h.congr_fun fun n => ?_
  rw [har, cexp_I_mul, ← Complex.ofReal_mul, Complex.ofReal_re]

private lemma qSeries_pos_of_real {a : ℕ → ℂ} {r : ℕ → ℝ} (ha : IsPolyBounded a)
    (har : ∀ n, a n = r n) (hr : ∀ n, 0 ≤ r n) {m : ℕ} (hm : 0 < r m) :
    ResToImagAxis.Pos (qSeries a) :=
  ha.qSeries_pos (fun n => by rw [har, Complex.ofReal_im])
    (fun n => by rw [har, Complex.ofReal_re]; exact hr n) (by rw [har, Complex.ofReal_re]; exact hm)

/-! ### `E₄`, `J₁` and `J₂` -/

/-- `E₄` is positive on the imaginary axis (its `q`-coefficients are positive). -/
private theorem E₄_pos : ResToImagAxis.Pos (E₄ : ℍ → ℂ) := by
  have h : (E₄ : ℍ → ℂ) = qSeries e₄Coeff := funext E₄_eq_qSeries
  rw [h]
  refine qSeries_pos_of_real (r := fun n => if n = 0 then 1 else 240 * (σ 3 n : ℝ))
    isPolyBounded_e₄Coeff (fun n => ?_) (fun n => ?_) (m := 0) (by simp)
  · by_cases hn : n = 0 <;> simp [e₄Coeff, hn]
  · by_cases hn : n = 0 <;> simp [hn]

/-- The real coefficients of `J₁`: `60 σ₃(n) - 40 n σ₁(n) + 6 σ₁(n)` for `n ≥ 1`. -/
private def j₁Re (n : ℕ) : ℝ :=
  if n = 0 then 0 else 60 * (σ 3 n : ℝ) - 40 * n * (σ 1 n : ℝ) + 6 * (σ 1 n : ℝ)

private lemma j₁Re_nonneg (n : ℕ) : 0 ≤ j₁Re n := by
  unfold j₁Re
  split_ifs with hn
  · exact le_rfl
  · have h3 : ((n : ℝ)) ^ 3 ≤ σ 3 n := by exact_mod_cast pow_le_sigma 3 hn
    have h1 := sigma_one_mul_two_le n
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
    have hs : (0 : ℝ) ≤ σ 1 n := Nat.cast_nonneg _
    nlinarith [mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ 20 * n),
      mul_nonneg (sq_nonneg (n : ℝ)) (by linarith : (0 : ℝ) ≤ 2 * n - 1)]

/-- [Lee, Lemma 6.9, (73)] $J_1(it)$ is real and positive for every $t > 0$, where
$J_1 = (5 E_2^2 + 4 E_4)/36 - E_2/4$. -/
public theorem leeJ₁_pos : ResToImagAxis.Pos leeJ₁ := by
  have h : leeJ₁ = qSeries (fun n => (1 / 4 : ℂ) * e₄Coeff n + (-1 / 4 : ℂ) * e₂Coeff n +
      (-40 : ℂ) * nSigmaCoeff 1 n) := by
    funext z
    rw [qSeries_lin isPolyBounded_e₄Coeff isPolyBounded_e₂Coeff (isPolyBounded_nSigmaCoeff 1),
      ← E₄_eq_qSeries, ← E₂_eq_qSeries, ← X₄₂_eq_qSeries]
    unfold leeJ₁ X₄₂
    ring
  rw [h]
  refine qSeries_pos_of_real (r := j₁Re) (isPolyBounded_lin isPolyBounded_e₄Coeff
    isPolyBounded_e₂Coeff (isPolyBounded_nSigmaCoeff 1) _ _ _) (fun n => ?_) j₁Re_nonneg
    (m := 1) (by norm_num [j₁Re])
  by_cases hn : n = 0
  · subst hn
    norm_num [j₁Re, e₄Coeff, e₂Coeff, nSigmaCoeff]
  · simp only [hn, j₁Re, e₄Coeff, e₂Coeff, nSigmaCoeff, ↓reduceIte]
    push_cast
    ring

/-- [Lee, Lemma 6.9, (74)] $J_2(it) = E_2(it) - E_6(it)$ is real and positive for every
$t > 0$. -/
public theorem leeJ₂_pos : ResToImagAxis.Pos leeJ₂ := by
  have h : leeJ₂ = qSeries (fun n => (1 : ℂ) * e₂Coeff n + (-1 : ℂ) * e₆Coeff n +
      (0 : ℂ) * nSigmaCoeff 1 n) := by
    funext z
    rw [qSeries_lin isPolyBounded_e₂Coeff isPolyBounded_e₆Coeff (isPolyBounded_nSigmaCoeff 1),
      ← E₂_eq_qSeries, ← E₆_eq_qSeries]
    unfold leeJ₂
    ring
  rw [h]
  refine qSeries_pos_of_real
    (r := fun n => if n = 0 then 0 else 504 * (σ 5 n : ℝ) - 24 * (σ 1 n : ℝ))
    (isPolyBounded_lin isPolyBounded_e₂Coeff isPolyBounded_e₆Coeff
      (isPolyBounded_nSigmaCoeff 1) _ _ _) (fun n => ?_) (fun n => ?_) (m := 1) (by norm_num)
  · by_cases hn : n = 0
    · subst hn
      norm_num [e₆Coeff, e₂Coeff]
    · simp only [hn, e₆Coeff, e₂Coeff, ↓reduceIte]
      push_cast
      ring
  · by_cases hn : n = 0
    · simp [hn]
    · have h15 : (σ 1 n : ℝ) ≤ σ 5 n := by exact_mod_cast sigma_one_le_sigma_five n
      have h1 : (0 : ℝ) ≤ σ 1 n := Nat.cast_nonneg _
      simp only [hn, ↓reduceIte]
      linarith

/-! ### The values of `E₂` and `E₆` at `i` -/

/-- The point `i = i · 1` of the upper half-plane. -/
private def axisOne : ℍ := ⟨I * ((1 : ℝ) : ℂ), by simp⟩

private lemma coe_axisOne : (axisOne : ℂ) = I := by
  rw [axisOne, UpperHalfPlane.coe_mk, Complex.ofReal_one, mul_one]

private lemma S_smul_axisOne : S • axisOne = axisOne := by
  apply UpperHalfPlane.ext
  rw [coe_S_smul, coe_axisOne, div_I]
  ring

private lemma resToImagAxis_one (F : ℍ → ℂ) : F.resToImagAxis 1 = F axisOne := by
  simp [Function.resToImagAxis, axisOne]

/-- `E₂(i) = 3/π`, from `E₂(-1/z) = z² E₂(z) + 6z/(πi)` at the fixed point `z = i` of `S`. -/
private theorem E₂_resToImagAxis_one : E2.resToImagAxis 1 = 3 / π := by
  have h := E₂_S_transform axisOne
  rw [S_smul_axisOne, coe_axisOne] at h
  have h6 : (6 : ℂ) / (π * I * I) = -(6 / π) := by
    rw [mul_assoc, I_mul_I, mul_neg_one, div_neg]
  rw [h6, I_sq] at h
  rw [resToImagAxis_one]
  linear_combination h / 2

/-- `E₆(i) = 0`, from `E₆(-1/z) = z⁶ E₆(z)` at the fixed point `z = i` of `S`. -/
private theorem E₆_resToImagAxis_one : (E₆ : ℍ → ℂ).resToImagAxis 1 = 0 := by
  have h := E₆_S_transform axisOne
  rw [S_smul_axisOne, coe_axisOne, show I ^ (6 : ℕ) = (I ^ 2) ^ 3 by ring, I_sq] at h
  rw [resToImagAxis_one]
  linear_combination h / 2

/-! ### `J₃` -/

/-- The real coefficients of `J₃`: `720 n σ₃(n) - (2268/5) σ₅(n) - 216 σ₃(n)` for `n ≥ 1`. -/
private def j₃Re (n : ℕ) : ℝ :=
  if n = 0 then 0 else 720 * n * (σ 3 n : ℝ) - 2268 / 5 * (σ 5 n : ℝ) - 216 * (σ 3 n : ℝ)

/-- The coefficients of `J₃` after the first are nonpositive: `n σ₃(n) ≤ (9/16) n⁵ ≤ σ₅(n)`. -/
private lemma j₃Re_nonpos {n : ℕ} (hn : 2 ≤ n) : j₃Re n ≤ 0 := by
  have hn0 : n ≠ 0 := by omega
  unfold j₃Re
  simp only [hn0, ↓reduceIte]
  have h3 := sigma_three_mul_four_le n
  have h5 : ((n : ℝ)) ^ 5 ≤ σ 5 n := by exact_mod_cast pow_le_sigma 5 hn0
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hs3 : (0 : ℝ) ≤ σ 3 n := Nat.cast_nonneg _
  -- `16 n σ₃(n) ≤ 4 n³ (n + 1)² ≤ 9 n⁵`
  have hsq : 4 * ((n : ℝ) + 1) ^ 2 ≤ 9 * (n : ℝ) ^ 2 := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ n - 2) (by linarith : (0 : ℝ) ≤ 5 * n + 2)]
  have hA : 16 * (n * (σ 3 n : ℝ)) ≤ 9 * (n : ℝ) ^ 5 := by
    have h1 : 16 * (n * (σ 3 n : ℝ)) ≤ 4 * n * (n ^ 2 * (n + 1) ^ 2) := by
      nlinarith [mul_le_mul_of_nonneg_left h3 (by linarith : (0 : ℝ) ≤ 4 * n)]
    have h2 : 4 * (n : ℝ) * (n ^ 2 * (n + 1) ^ 2) ≤ 9 * (n : ℝ) ^ 5 := by
      have hn3 : (0 : ℝ) ≤ (n : ℝ) ^ 3 := by positivity
      nlinarith [mul_le_mul_of_nonneg_left hsq hn3]
    linarith
  have hn5 : (0 : ℝ) ≤ (n : ℝ) ^ 5 := by positivity
  nlinarith

private lemma isPolyBounded_j₃ :
    IsPolyBounded (fun n => (720 : ℂ) * nSigmaCoeff 3 n + (9 / 10 : ℂ) * e₆Coeff n +
      (-9 / 10 : ℂ) * e₄Coeff n) :=
  isPolyBounded_lin (isPolyBounded_nSigmaCoeff 3) isPolyBounded_e₆Coeff isPolyBounded_e₄Coeff
    _ _ _

private lemma leeJ₃_eq_qSeries : leeJ₃ = qSeries (fun n => (720 : ℂ) * nSigmaCoeff 3 n +
    (9 / 10 : ℂ) * e₆Coeff n + (-9 / 10 : ℂ) * e₄Coeff n) := by
  funext z
  rw [qSeries_lin (isPolyBounded_nSigmaCoeff 3) isPolyBounded_e₆Coeff isPolyBounded_e₄Coeff,
    ← E₄_eq_qSeries, ← E₆_eq_qSeries, ← X₆₁_eq_qSeries]
  unfold leeJ₃ X₆₁
  ring

private lemma j₃_coeff_eq (n : ℕ) : (720 : ℂ) * nSigmaCoeff 3 n + (9 / 10 : ℂ) * e₆Coeff n +
    (-9 / 10 : ℂ) * e₄Coeff n = (j₃Re n : ℂ) := by
  by_cases hn : n = 0
  · subst hn
    norm_num [j₃Re, nSigmaCoeff, e₆Coeff, e₄Coeff]
  · simp only [hn, j₃Re, nSigmaCoeff, e₆Coeff, e₄Coeff, ↓reduceIte]
    push_cast
    ring

/-- [Lee, proof of (77)] For $t \ge 1$, $\operatorname{Re} J_3(it) > 0$, where
$J_3 = E_2 E_4 - \tfrac{9}{10} E_4 - \tfrac{1}{10} E_6$. -/
public theorem leeJ₃_pos {t : ℝ} (ht : 1 ≤ t) : 0 < (leeJ₃.resToImagAxis t).re := by
  have ht0 : 0 < t := lt_of_lt_of_le one_pos ht
  have hpoly := isPolyBounded_j₃
  have hsum_t := hasSum_qSeries_resToImagAxis_re hpoly j₃_coeff_eq ht0
  have hsum_1 := (hasSum_qSeries_resToImagAxis_re hpoly j₃_coeff_eq one_pos).mul_left
    (Real.exp (-2 * π * (t - 1)))
  rw [← leeJ₃_eq_qSeries] at hsum_t hsum_1
  refine lt_of_lt_of_le ?_ (hasSum_le (fun n => ?_) hsum_1 hsum_t)
  · -- the value at `i`
    have hJ1 : (leeJ₃.resToImagAxis 1).re =
        (3 / π - 9 / 10) * ((E₄ : ℍ → ℂ).resToImagAxis 1).re := by
      have hE2 := E₂_resToImagAxis_one
      have hE6 := E₆_resToImagAxis_one
      rw [resToImagAxis_one] at hE2 hE6
      rw [resToImagAxis_one, resToImagAxis_one]
      unfold leeJ₃
      rw [hE2, hE6, show (3 / (π : ℂ)) * E₄ axisOne - 9 / 10 * E₄ axisOne - 1 / 10 * 0 =
          ((3 / π - 9 / 10 : ℝ) : ℂ) * E₄ axisOne by push_cast; ring, Complex.re_ofReal_mul]
    have hE4 := E₄_pos.2 1 one_pos
    have hπ : π < 10 / 3 := by linarith [Real.pi_lt_d2]
    have hc : 0 < 3 / π - 9 / 10 := by
      rw [sub_pos, lt_div_iff₀ Real.pi_pos]
      linarith
    rw [hJ1]
    exact mul_pos (Real.exp_pos _) (mul_pos hc hE4)
  · -- termwise comparison
    rcases Nat.lt_or_ge n 2 with hn | hn
    · interval_cases n
      · simp [j₃Re]
      · have he : Real.exp (-2 * π * (t - 1)) * Real.exp (-2 * π * ((1 : ℕ) : ℝ) * 1) =
            Real.exp (-2 * π * ((1 : ℕ) : ℝ) * t) := by
          rw [← Real.exp_add]
          congr 1
          push_cast
          ring
        calc Real.exp (-2 * π * (t - 1)) * (j₃Re 1 * Real.exp (-2 * π * ((1 : ℕ) : ℝ) * 1))
            = j₃Re 1 * (Real.exp (-2 * π * (t - 1)) *
                Real.exp (-2 * π * ((1 : ℕ) : ℝ) * 1)) := by ring
          _ = j₃Re 1 * Real.exp (-2 * π * ((1 : ℕ) : ℝ) * t) := by rw [he]
          _ ≤ _ := le_rfl
    · have hr := j₃Re_nonpos hn
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
      have hexp : Real.exp (-2 * π * n * t) ≤ Real.exp (-2 * π * (t - 1)) *
          Real.exp (-2 * π * n * 1) := by
        rw [← Real.exp_add]
        refine Real.exp_le_exp.2 ?_
        have : 0 ≤ ((n : ℝ) - 1) * (t - 1) := mul_nonneg (by linarith) (by linarith)
        nlinarith [Real.pi_pos]
      calc Real.exp (-2 * π * (t - 1)) * (j₃Re n * Real.exp (-2 * π * n * 1))
          = j₃Re n * (Real.exp (-2 * π * (t - 1)) * Real.exp (-2 * π * n * 1)) := by ring
        _ ≤ j₃Re n * Real.exp (-2 * π * n * t) := mul_le_mul_of_nonpos_left hexp hr

end

end MathlibExt.Geometry.SpherePacking.Dim24
