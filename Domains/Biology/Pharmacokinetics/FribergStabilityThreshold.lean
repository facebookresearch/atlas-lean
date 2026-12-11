/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import MathlibExt.LinearAlgebra.Matrix.MMatrix
public import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormDet

/-!
# Feedback stability of the five-compartment Friberg model

Time scaling by the common transit rate reduces the spectral problem to
`z * (z + 1) ^ 4 = -γ`. We parameterize the part of its root locus in the closed right
half-plane by the real part of a root. The critical gain is `40 * √2 - 56`.
The stability condition here is strict Hurwitz stability of the linearization;
a purely imaginary eigenvalue alone does not decide nonlinear asymptotic stability.
-/

@[expose] public section

namespace Friberg

open Matrix Polynomial

noncomputable section

/-- For common rate `k` (equal to `4 / MTT` in the model), circulating baseline `c`, feedback
exponent `γ` and instantaneous drug effect `e`, the coordinates, in order, are the proliferating
pool, three transit pools, and circulating cells. Proliferation has net rate
`k x₀ ((c / x₄)^γ (1 - e) - 1)` and the other four rates are `k (xᵢ₋₁ - xᵢ)`.
The physiological domain has positive baseline, mean transit time, exponent and cell counts;
the formula is totalized using real division and real powers outside that domain.

Sources: Fornari, Pin, Yates, Mettetal & Collins (2020), Methods, classical Friberg model,
Eqs. (1)–(4), https://doi.org/10.1002/psp4.12514. -/
def field (k c γ e : ℝ) (x : Fin 5 → ℝ) : Fin 5 → ℝ :=
  ![k * x 0 * ((c / x 4) ^ γ * (1 - e) - 1), k * (x 0 - x 1), k * (x 1 - x 2),
    k * (x 2 - x 3), k * (x 3 - x 4)]

/-- For positive common rate `k`, baseline `c`, feedback exponent `γ`, and positive counts
in all five compartments, a drug-free state is stationary exactly when all counts equal `c`.

Sources: Fornari, Pin, Yates, Mettetal & Collins (2020), Methods, classical Friberg model
and homeostatic equilibrium, https://doi.org/10.1002/psp4.12514. -/
theorem equilibrium_iff {k c γ : ℝ} (hk : 0 < k) (hc : 0 < c) (hγ : 0 < γ)
    {x : Fin 5 → ℝ} (hx : ∀ i, 0 < x i) : field k c γ 0 x = 0 ↔ x = fun _ => c := by
  constructor
  · intro h
    have h₀ := congrFun h 0
    change k * x 0 * ((c / x 4) ^ γ * (1 - 0) - 1) = 0 at h₀
    simp only [sub_zero, mul_one, mul_eq_zero, hk.ne', (hx 0).ne', false_or, sub_eq_zero] at h₀
    have h₄ : c / x 4 = 1 := (Real.rpow_left_inj (div_nonneg hc.le (hx 4).le) zero_le_one hγ.ne').mp
      (h₀.trans (Real.one_rpow γ).symm)
    have he := (div_eq_iff (hx 4).ne').mp h₄
    have step (i : Fin 4) : x i.castSucc = x i.succ := by
      have hh := congrFun h i.succ
      have hz : k * (x i.castSucc - x i.succ) = 0 := by fin_cases i <;> exact hh
      exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hk.ne')
    have h₁ := step 0
    have h₂ := step 1
    have h₃ := step 2
    have h₅ := step 3
    change x 0 = x 1 at h₁
    change x 1 = x 2 at h₂
    change x 2 = x 3 at h₃
    change x 3 = x 4 at h₅
    funext i
    fin_cases i <;> simp_all
  · rintro rfl
    funext i
    fin_cases i <;> simp [field, hc.ne']

/-- The matrix with corner entry `-kγ` in the first row, and `k, -k` in consecutive columns
in each remaining row. At positive baseline this is the drug-free homeostatic Jacobian for
common rate `k` and exponent `γ`; the matrix formula itself makes sense for all real `k, γ`.

Sources: Fornari, Pin, Yates, Mettetal & Collins (2020), Methods, Jacobian of the classical
Friberg model at homeostasis, https://doi.org/10.1002/psp4.12514. -/
def homeostaticMatrix (k γ : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  !![0, 0, 0, 0, -(k * γ); k, -k, 0, 0, 0; 0, k, -k, 0, 0;
     0, 0, k, -k, 0; 0, 0, 0, k, -k]

private theorem feedback_deriv {c : ℝ} (hc : 0 < c) (γ : ℝ) :
    HasDerivAt (fun t : ℝ => (c / t) ^ γ - 1) (-γ / c) c := by
  have hd := ((hasDerivAt_const c c).div (hasDerivAt_id c) hc.ne').rpow_const
    (p := γ) (Or.inl (show c / c ≠ 0 by simp [hc.ne']))
  convert hd.sub_const 1 using 1
  · rfl
  change -γ / c = (0 * c - c * 1) / c ^ 2 * γ * (c / c) ^ (γ - 1)
  rw [div_self hc.ne', Real.one_rpow]
  field_simp
  ring

/-- At the constant state of positive baseline `c`, without drug, the field with real common
rate `k` and exponent `γ` has Fréchet derivative given by multiplication by the homeostatic
matrix. No positivity of `k` or `γ` is needed for the derivative identity itself.

Sources: Fornari, Pin, Yates, Mettetal & Collins (2020), Methods, linearization of the
classical Friberg model, https://doi.org/10.1002/psp4.12514. -/
theorem hasFDerivAt_homeostasis (k γ : ℝ) {c : ℝ} (hc : 0 < c) :
    HasFDerivAt (field k c γ 0) (LinearMap.toContinuousLinearMap (homeostaticMatrix k γ).mulVecLin)
      (fun _ => c) := by
  have hp (i : Fin 5) := hasFDerivAt_apply (𝕜 := ℝ) i (fun _ : Fin 5 => c)
  have hf := (feedback_deriv hc γ).comp_hasFDerivAt (fun _ : Fin 5 => c) (hp 4)
  apply hasFDerivAt_pi'.2
  intro i
  fin_cases i
  · change HasFDerivAt (fun x : Fin 5 → ℝ => k * x 0 * ((c / x 4) ^ γ * (1 - 0) - 1)) _ _
    simp only [sub_zero, mul_one]
    apply (((hp 0).const_mul k).mul hf).congr_fderiv
    apply ContinuousLinearMap.ext
    intro v
    change k * c * (-γ / c * v 4) + ((c / c) ^ γ - 1) * (k * v 0) =
      (homeostaticMatrix k γ *ᵥ v) 0
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, homeostaticMatrix, hc.ne']
    field_simp
  · apply (((hp 0).sub (hp 1)).const_mul k).congr_fderiv
    apply ContinuousLinearMap.ext
    intro v
    change k * (v 0 - v 1) = (homeostaticMatrix k γ *ᵥ v) 1
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, homeostaticMatrix]
    ring
  · apply (((hp 1).sub (hp 2)).const_mul k).congr_fderiv
    apply ContinuousLinearMap.ext
    intro v
    change k * (v 1 - v 2) = (homeostaticMatrix k γ *ᵥ v) 2
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, homeostaticMatrix]
    ring
  · apply (((hp 2).sub (hp 3)).const_mul k).congr_fderiv
    apply ContinuousLinearMap.ext
    intro v
    change k * (v 2 - v 3) = (homeostaticMatrix k γ *ᵥ v) 3
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, homeostaticMatrix]
    ring
  · apply (((hp 3).sub (hp 4)).const_mul k).congr_fderiv
    apply ContinuousLinearMap.ext
    intro v
    change k * (v 3 - v 4) = (homeostaticMatrix k γ *ᵥ v) 4
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, homeostaticMatrix]
    ring

/-- For all real common rates `k` and exponents `γ`, the monic characteristic polynomial
`det (X I - J)` of the five-compartment homeostatic matrix equals `X (X + k)^4 + γ k^5`.

Sources: Fornari, Pin, Yates, Mettetal & Collins (2020), Methods, characteristic equation
of the classical Friberg model, https://doi.org/10.1002/psp4.12514. -/
theorem charpoly_homeostaticMatrix (k γ : ℝ) :
    (homeostaticMatrix k γ).charpoly = X * (X + C k) ^ 4 + C (γ * k ^ 5) := by
  have h : (homeostaticMatrix k γ).charmatrix =
      !![X, 0, 0, 0, C (k * γ); -C k, X + C k, 0, 0, 0; 0, -C k, X + C k, 0, 0;
         0, 0, -C k, X + C k, 0; 0, 0, 0, -C k, X + C k] := by
    ext i j : 2
    fin_cases i <;> fin_cases j <;>
      simp [homeostaticMatrix]
  rw [Matrix.charpoly, h]
  eval_det
  simp only [map_mul, map_pow]
  ring

private theorem spec_iff (k γ : ℝ) (z : ℂ) :
    z ∈ spectrum ℂ ((homeostaticMatrix k γ).map (algebraMap ℝ ℂ)) ↔
      z * (z + k) ^ 4 + (γ : ℂ) * k ^ 5 = 0 := by
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Matrix.charpoly_map, charpoly_homeostaticMatrix]
  simp [Polynomial.IsRoot]

/-- The critical feedback gain is the positive real number `40 √2 - 56`.

Sources: Fornari, Pin, Yates, Mettetal & Collins (2020), Results, stability region of the
classical Friberg model, https://doi.org/10.1002/psp4.12514. -/
def criticalGain : ℝ := 40 * Real.sqrt 2 - 56

-- If z = x + i y lies on the locus, set a = 1 + x and v = (a² - y²)/(2a).
-- Vanishing of the imaginary part gives v² + 2xv = y². The real part then gives
-- γ = 8 a² v (x + v)², so the positive-gain branch uses the positive quadratic root.
private def offset (x : ℝ) := Real.sqrt ((2 * x + 1) ^ 2 + (x + 1) ^ 2) - (2 * x + 1)

private def gain (x : ℝ) := 8 * (x + 1) ^ 2 * offset x * (x + offset x) ^ 2

private theorem offset_eqn (x : ℝ) :
    (offset x) ^ 2 + 2 * (2 * x + 1) * offset x = (x + 1) ^ 2 := by
  unfold offset
  linear_combination Real.sq_sqrt (show 0 ≤ (2 * x + 1) ^ 2 + (x + 1) ^ 2 by positivity)

private theorem offset_nonneg (x : ℝ) : 0 ≤ offset x := by
  exact sub_nonneg.mpr (Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg (x + 1)]))

private theorem offset_zero : offset 0 = Real.sqrt 2 - 1 := by norm_num [offset]

private theorem offset_zero_bounds : 1 / 8 < offset 0 ∧ offset 0 < 1 / 2 := by
  rw [offset_zero]
  constructor <;> nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]

private theorem gain_zero : gain 0 = criticalGain := by
  unfold gain criticalGain
  rw [offset_zero]
  linear_combination (8 * Real.sqrt 2 - 24) * Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)

private theorem offset_min {x : ℝ} (hx : 0 ≤ x) : offset 0 ≤ offset x := by
  by_contra! h
  have hs := pow_lt_pow_left₀ h (offset_nonneg x) (by decide : 2 ≠ 0)
  have hv := offset_zero_bounds.2
  nlinarith only [offset_eqn x, offset_eqn 0, hs, h, sq_nonneg x,
    mul_nonneg hx (show 0 ≤ 1 - 2 * offset x by linarith)]

private theorem gain_min {x : ℝ} (hx : 0 ≤ x) : criticalGain ≤ gain x := by
  rw [← gain_zero]
  unfold gain
  have ho := offset_min hx
  have hn := offset_nonneg 0
  have hxv := offset_nonneg x
  gcongr

private theorem gain_large {x : ℝ} (hx : 1 ≤ x) : x ≤ gain x := by
  have h := offset_min (show 0 ≤ x by linarith)
  have hv : 1 ≤ 8 * offset x := by linarith [offset_zero_bounds.1]
  have ht : x ≤ (x + offset x) ^ 2 := by
    have h₁ : 1 ≤ x + offset x := by linarith [offset_nonneg x]
    nlinarith [mul_nonneg (sub_nonneg.mpr h₁) (show 0 ≤ x + offset x by linarith), offset_nonneg x]
  calc
    x ≤ 1 * 1 * (x + offset x) ^ 2 := by simpa using ht
    _ ≤ (8 * offset x) * (x + 1) ^ 2 * (x + offset x) ^ 2 := by gcongr; nlinarith
    _ = gain x := by unfold gain; ring

private theorem locus_iff (x y γ : ℝ) :
    let a := x + 1
    (⟨x, y⟩ : ℂ) * (⟨x, y⟩ + 1 : ℂ) ^ 4 + (γ : ℂ) = 0 ↔
      x * ((a ^ 2 - y ^ 2) ^ 2 - 4 * a ^ 2 * y ^ 2) - 4 * a * y ^ 2 * (a ^ 2 - y ^ 2) + γ = 0 ∧
      y * ((a ^ 2 - y ^ 2) ^ 2 - 4 * a ^ 2 * y ^ 2 + 4 * x * a * (a ^ 2 - y ^ 2)) = 0 := by
  dsimp only
  rw [Complex.ext_iff]
  simp only [pow_succ, pow_zero, Complex.add_re, Complex.mul_re, Complex.add_im,
    Complex.mul_im, Complex.one_re, Complex.one_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.zero_re, Complex.zero_im]
  constructor <;> rintro ⟨hr, hi⟩ <;> constructor <;>
    first | linear_combination hr | linear_combination hi

private theorem root_gain {x y γ : ℝ} (hx : 0 ≤ x) (hγ : 0 < γ)
    (hz : (⟨x, y⟩ : ℂ) * (⟨x, y⟩ + 1 : ℂ) ^ 4 + (γ : ℂ) = 0) : γ = gain x := by
  let a := x + 1
  have ha : 0 < a := by dsimp [a]; linarith
  obtain ⟨hr, hi⟩ := (locus_iff x y γ).mp hz
  change x * ((a ^ 2 - y ^ 2) ^ 2 - 4 * a ^ 2 * y ^ 2) -
    4 * a * y ^ 2 * (a ^ 2 - y ^ 2) + γ = 0 at hr
  change y * ((a ^ 2 - y ^ 2) ^ 2 - 4 * a ^ 2 * y ^ 2 +
    4 * x * a * (a ^ 2 - y ^ 2)) = 0 at hi
  have hy : y ≠ 0 := by
    rintro rfl
    nlinarith only [hr, hγ, mul_nonneg hx (sq_nonneg (a ^ 2))]
  have him := (mul_eq_zero.mp hi).resolve_left hy
  have hreal : γ = 4 * a * (a ^ 2 - y ^ 2) * (x ^ 2 + y ^ 2) := by
    linear_combination hr - x * him
  have hpos : 0 < a ^ 2 - y ^ 2 := by
    by_contra! hn
    rw [hreal] at hγ
    exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (by positivity) hn) (by positivity))) hγ
  let v := (a ^ 2 - y ^ 2) / (2 * a)
  have hv : 0 < v := div_pos hpos (by positivity)
  have hvrel : a ^ 2 - y ^ 2 = 2 * a * v := by dsimp [v]; field_simp
  rw [hvrel] at him hreal
  have hsq : v ^ 2 + 2 * x * v = y ^ 2 := by
    apply (mul_left_cancel₀ (show (4 * a ^ 2) ≠ 0 by positivity))
    linear_combination him
  have heq : v = offset x := by
    have H := offset_eqn x
    dsimp [a] at hvrel
    have hprod : (v - offset x) * (v + offset x + 2 * (2 * x + 1)) = 0 := by
      linear_combination hsq - hvrel - H
    have hn := offset_nonneg x
    exact sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_right (by positivity))
  unfold gain
  rw [← heq]
  calc
    γ = 4 * a * (2 * a * v) * (x ^ 2 + y ^ 2) := hreal
    _ = 8 * (x + 1) ^ 2 * v * (x + v) ^ 2 := by rw [← hsq]; dsimp [a]; ring

private theorem root_at_gain {x : ℝ} (hx : 0 ≤ x) :
    ∃ y : ℝ, (⟨x, y⟩ : ℂ) * (⟨x, y⟩ + 1 : ℂ) ^ 4 + (gain x : ℂ) = 0 := by
  let v := offset x
  let a := x + 1
  have hv : 0 ≤ v := offset_nonneg x
  let y := Real.sqrt (v ^ 2 + 2 * x * v)
  have hs : y ^ 2 = v ^ 2 + 2 * x * v := Real.sq_sqrt (by positivity)
  have hr : a ^ 2 - y ^ 2 = 2 * a * v := by
    dsimp [a]; linear_combination -(offset_eqn x) - hs
  refine ⟨y, (locus_iff x y (gain x)).2 ?_⟩
  change x * ((a ^ 2 - y ^ 2) ^ 2 - 4 * a ^ 2 * y ^ 2) -
    4 * a * y ^ 2 * (a ^ 2 - y ^ 2) + gain x = 0 ∧
    y * ((a ^ 2 - y ^ 2) ^ 2 - 4 * a ^ 2 * y ^ 2 + 4 * x * a * (a ^ 2 - y ^ 2)) = 0
  rw [hr, hs]
  dsimp [gain, a, v]
  constructor <;> ring

private theorem root_above {γ : ℝ} (h : criticalGain ≤ γ) :
    ∃ x y : ℝ, 0 ≤ x ∧ gain x = γ ∧ (⟨x, y⟩ : ℂ) * (⟨x, y⟩ + 1 : ℂ) ^ 4 + (γ : ℂ) = 0 := by
  have hp : 0 ≤ criticalGain := by
    rw [← gain_zero]
    unfold gain
    have hn := offset_nonneg 0
    positivity
  have hγ : 0 ≤ γ := hp.trans h
  have hc : Continuous gain := by unfold gain offset; fun_prop
  obtain ⟨x, hx, hg⟩ := intermediate_value_Icc (show 0 ≤ γ + 1 by linarith) hc.continuousOn
    (show γ ∈ Set.Icc (gain 0) (gain (γ + 1)) from ⟨by rwa [gain_zero],
      (by linarith : γ ≤ γ + 1).trans (gain_large (by linarith))⟩)
  obtain ⟨y, hy⟩ := root_at_gain hx.1
  exact ⟨x, y, hx.1, hg, hg ▸ hy⟩

private theorem scaled_spec {k γ : ℝ} (hk : 0 < k) (z : ℂ) :
    (k : ℂ) * z ∈ spectrum ℂ ((homeostaticMatrix k γ).map (algebraMap ℝ ℂ)) ↔
      z * (z + 1) ^ 4 + (γ : ℂ) = 0 := by
  rw [spec_iff, show (k : ℂ) * z * (↑k * z + ↑k) ^ 4 + ↑γ * ↑k ^ 5 =
    (k : ℂ) ^ 5 * (z * (z + 1) ^ 4 + γ) by ring, mul_eq_zero]
  simp [hk.ne']

/-- With positive common rate `k` (in particular `4 / MTT` for positive mean transit time)
and positive feedback exponent `γ`, the drug-free homeostatic Jacobian is strictly Hurwitz
exactly when `γ < 40 √2 - 56`. Strict Hurwitz stability means every complex eigenvalue has
negative real part, not a claim about the nonlinear flow at equality.

Sources: Fornari, Pin, Yates, Mettetal & Collins (2020), Results, classical Friberg model
and Fig. 2, https://doi.org/10.1002/psp4.12514; strict spectral endpoints derived here. -/
theorem isHurwitz_iff {k γ : ℝ} (hk : 0 < k) (hγ : 0 < γ) :
    (homeostaticMatrix k γ).IsHurwitz ↔ γ < criticalGain := by
  constructor
  · intro h
    by_contra! hn
    obtain ⟨x, y, hx, _, hz⟩ := root_above hn
    have ht := h _ ((scaled_spec hk ⟨x,y⟩).2 hz)
    simp [Complex.mul_re, not_lt_of_ge (mul_nonneg hk.le hx)] at ht
  · intro h z hz
    let w := z / (k : ℂ)
    have he : (k : ℂ) * w = z := by dsimp [w]; field_simp [hk.ne']
    have hw := (scaled_spec (γ := γ) hk w).1 (he ▸ hz)
    by_contra! hn
    have hw₀ : 0 ≤ w.re := by
      rw [← he, Complex.mul_re] at hn
      simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hn
      exact nonneg_of_mul_nonneg_right hn hk
    have heq := root_gain hw₀ hγ (y := w.im) hw
    linarith [gain_min hw₀]

/-- At the critical feedback gain and positive common rate `k`, both nonzero imaginary modes
`± i k (√2 - 1)` belong to the spectrum of the drug-free homeostatic Jacobian.

Sources: Fornari, Pin, Yates, Mettetal & Collins (2020), Results and Fig. 2,
https://doi.org/10.1002/psp4.12514; the exact critical frequencies are derived here. -/
theorem critical_pair {k : ℝ} (hk : 0 < k) :
    ∀ s ∈ ({-1, 1} : Set ℝ), (k : ℂ) * ⟨0, s * (Real.sqrt 2 - 1)⟩ ∈
      spectrum ℂ ((homeostaticMatrix k criticalGain).map (algebraMap ℝ ℂ)) := by
  intro s hs
  apply (scaled_spec hk _).2
  let w := Real.sqrt 2 - 1
  have hw : 1 - w ^ 2 = 2 * w := by
    dsimp [w]
    linear_combination -Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hg : criticalGain = 8 * w ^ 3 := by
    rw [← gain_zero]
    simp only [gain, zero_add, one_pow, mul_one, offset_zero]
    dsimp [w]; ring
  have hy : (s * w) ^ 2 = w ^ 2 := by
    rcases hs with hs | hs <;> change s = _ at hs <;> subst s <;> ring
  apply (locus_iff 0 (s * w) criticalGain).2
  rw [zero_add, hy, one_pow, hw, hg]
  constructor <;> ring

open Filter Topology in
/-- For a positive transit rate `k`, each of the two imaginary modes at the critical gain
continues locally as an eigenvalue branch from real gains to complex eigenvalues. At the
critical gain the branch has a complex-valued derivative whose real part is strictly positive. This is a transverse spectral crossing; it makes
no assertion about the existence or stability of nonlinear periodic orbits.

Sources: Fornari, Pin, Yates, Mettetal & Collins (2020), Results, classical Friberg model,
Fig. 2, https://doi.org/10.1002/psp4.12514; transversality derived here. -/
theorem critical_crossing {k : ℝ} (hk : 0 < k) {s : ℝ} (hs : s ∈ ({-1, 1} : Set ℝ)) :
    ∃ r : ℝ → ℂ, r criticalGain = (k : ℂ) * ⟨0, s * (Real.sqrt 2 - 1)⟩ ∧
      (∀ᶠ g in 𝓝 criticalGain, r g ∈ spectrum ℂ ((homeostaticMatrix k g).map (algebraMap ℝ ℂ))) ∧
      ∃ v : ℂ, HasDerivAt r v criticalGain ∧ 0 < v.re ∧
        HasDerivAt (fun g => (r g).re) v.re criticalGain := by
  let y := s * (Real.sqrt 2 - 1)
  let z : ℂ := ⟨0, y⟩
  let f (u : ℂ) := -(u * (u + 1) ^ 4)
  let D := -((z + 1) ^ 3 * (1 + 5 * z))
  have hr := (scaled_spec hk z).1 (critical_pair hk s hs)
  have hfz : f z = (criticalGain : ℂ) := by dsimp [f]; linear_combination -hr
  have hd : HasStrictDerivAt f D z := by
    have h := ((hasStrictDerivAt_id z).mul (((hasStrictDerivAt_id z).add_const 1).pow 4)).neg
    convert h using 1 <;> first | rfl | (dsimp [D]; ring)
  have hy : y ^ 2 = (Real.sqrt 2 - 1) ^ 2 := by
    dsimp [y]; rcases hs with h | h <;> change s = _ at h <;> subst s <;> ring
  have hratio : 1 - y ^ 2 = 2 * (Real.sqrt 2 - 1) := by
    rw [hy]; linear_combination -Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hquart : y ^ 4 - 6 * y ^ 2 + 1 = 0 := by
    have H := congrArg (fun a : ℝ => a ^ 2) hratio
    linear_combination H + 4 * (hy.symm)
  have hb : y ^ 2 < 1 / 4 := by
    rw [hy, ← offset_zero]
    nlinarith [offset_zero_bounds.2, offset_nonneg 0]
  have hre : D.re = -1 + 18 * y ^ 2 - 5 * y ^ 4 := by
    simp only [D, z, pow_succ, pow_zero, Complex.neg_re, Complex.mul_re, Complex.mul_im,
      Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im,
      show (5 : ℂ).re = 5 by rfl, show (5 : ℂ).im = 0 by rfl]
    ring
  have hD : 0 < D.re := by linarith [hre, hquart]
  have hn : D ≠ 0 := fun h => (ne_of_gt hD) (by rw [h, Complex.zero_re])
  let b := hd.localInverse f D z hn
  have hleft : b (f z) = z := (hd.eventually_left_inverse hn).self_of_nhds
  have hright : ∀ᶠ u in 𝓝 (f z), f (b u) = u := hd.eventually_right_inverse hn
  have hder : HasStrictDerivAt b D⁻¹ (f z) := hd.to_localInverse hn
  rw [hfz] at hleft hright hder
  refine ⟨fun g => (k : ℂ) * b g, congrArg ((k : ℂ) * ·) hleft, ?_, (k : ℂ) * D⁻¹, ?_, ?_, ?_⟩
  · filter_upwards [Complex.continuous_ofReal.continuousAt.eventually hright] with g hg
    apply (scaled_spec hk _).2
    change -(b g * (b g + 1) ^ 4) = (g : ℂ) at hg
    linear_combination -hg
  · exact hder.hasDerivAt.comp_ofReal.const_mul (k : ℂ)
  · simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.inv_re]
    have hN := Complex.normSq_pos.mpr hn
    exact mul_pos hk (by positivity)
  · simpa only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] using
      hder.hasDerivAt.real_of_complex.const_mul k

/-- For positive common rate `k` and feedback gain `γ > 40 √2 - 56`, the drug-free
homeostatic Jacobian has an eigenvalue with strictly positive real part.

Sources: Fornari, Pin, Yates, Mettetal & Collins (2020), Results and Fig. 2,
https://doi.org/10.1002/psp4.12514. -/
theorem exists_unstable_mode {k γ : ℝ} (hk : 0 < k) (hγ : criticalGain < γ) :
    ∃ z ∈ spectrum ℂ ((homeostaticMatrix k γ).map (algebraMap ℝ ℂ)), 0 < z.re := by
  obtain ⟨x, y, hx, hg, hz⟩ := root_above hγ.le
  have hpos : 0 < x := hx.lt_of_ne' (fun h => by subst x; rw [gain_zero] at hg; linarith)
  exact ⟨_, (scaled_spec hk ⟨x,y⟩).2 hz, by simpa [Complex.mul_re] using mul_pos hk hpos⟩

end

end Friberg
