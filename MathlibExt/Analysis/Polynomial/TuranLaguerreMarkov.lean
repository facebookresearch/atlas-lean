/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Turán's sharp Markov constant for the exponential weight

The proof here turns the weighted integral into a finite sum of squares using the Gamma moments
and Vandermonde's identity. A cosine mode gives the exact minimum of the resulting difference
energy and yields a degree-$n$ extremizer after inversion of the coefficient transform.
-/

public noncomputable section
namespace Polynomial
open Finset MeasureTheory Real Set
namespace LaguerreMarkov

private def energy (p : ℝ[X]) := ∫ x in Ioi (0 : ℝ), exp (-x) * p.eval x ^ 2
private def scaled (w : ℕ → ℝ) (p : ℝ[X]) := p.sum (fun j c ↦ monomial j (w j * c))
private def factorialPoly (p : ℝ[X]) := scaled (fun j ↦ (j.factorial : ℝ)) p
private def reflectArg (p : ℝ[X]) := p.comp (1 - X)
private def coords (p : ℝ[X]) := reflectArg (factorialPoly p)

private lemma coeff_scaled (w : ℕ → ℝ) (p : ℝ[X]) (j : ℕ) :
    (scaled w p).coeff j = w j * p.coeff j := by
  classical
  simp only [scaled, sum_def, finsetSum_coeff, coeff_monomial_apply, sum_ite_eq', mem_support_iff]
  split_ifs with h <;> simp_all

private lemma degree_le_scaled (w : ℕ → ℝ) (p : ℝ[X]) : (scaled w p).natDegree ≤ p.natDegree := by
  apply natDegree_le_iff_coeff_eq_zero.mpr; intro j hj
  rw [coeff_scaled, coeff_eq_zero_of_natDegree_lt hj, mul_zero]
private lemma deg_reflect (p : ℝ[X]) : (reflectArg p).natDegree = p.natDegree := by
  rw [reflectArg, natDegree_comp, show (1 - X : ℝ[X]).natDegree = 1 by
    rw [← neg_sub, natDegree_neg, ← C_1, natDegree_X_sub_C]]; simp
private lemma deg_coords (p : ℝ[X]) : (coords p).natDegree ≤ p.natDegree := by
  rw [coords, deg_reflect]; exact degree_le_scaled _ _
private lemma refl_twice (p : ℝ[X]) : reflectArg (reflectArg p) = p := by
  simp [reflectArg, comp_assoc, sub_comp]
private def invert (u : ℝ[X]) := scaled (fun j ↦ (j.factorial : ℝ)⁻¹) (reflectArg u)
private lemma inverse (u : ℝ[X]) : coords (invert u) = u := by
  have e : factorialPoly (invert u) = reflectArg u := by
    ext j; simp [factorialPoly, invert, coeff_scaled, Nat.factorial_ne_zero]
  rw [coords, e, refl_twice]
private lemma link (p : ℝ[X]) : coords p = C (p.coeff 0) + (1 - X) * coords p.derivative := by
  have g : factorialPoly p = C (p.coeff 0) + X * factorialPoly p.derivative := by
    ext j; cases j with
    | zero => simp [factorialPoly, coeff_scaled]
    | succ j => simp [factorialPoly, coeff_scaled, coeff_derivative, Nat.factorial_succ]; ring
  rw [coords, reflectArg, g, add_comp, C_comp, mul_comp, X_comp]; rfl

private lemma moment_int (m : ℕ) : IntegrableOn (fun x : ℝ ↦ exp (-x) * x ^ m) (Ioi 0) := by
  have hm : -1 < (m : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) m]
  simpa [mul_comm] using integrableOn_rpow_mul_exp_neg_rpow hm (by norm_num : (0 : ℝ) < 1)
private lemma moment (m : ℕ) : (∫ x in Ioi (0 : ℝ), exp (-x) * x ^ m) = m.factorial := by
  rw [← Real.Gamma_nat_eq_factorial, Real.Gamma_eq_integral (by positivity)]; simp

private lemma gram (p : ℝ[X]) {N : ℕ} (hn : p.natDegree < N) : energy p =
    ∑ j ∈ range N, ∑ l ∈ range N, p.coeff j * p.coeff l * ((j + l).factorial : ℝ) := by
  let F (j l : ℕ) (x : ℝ) := (p.coeff j * p.coeff l) * (exp (-x) * x ^ (j + l))
  have intg (j l : ℕ) : IntegrableOn (F j l) (Ioi 0) := (moment_int (j + l)).const_mul _
  have e (x : ℝ) : exp (-x) * p.eval x ^ 2 = ∑ j ∈ range N, ∑ l ∈ range N, F j l x := by
    rw [eval_eq_sum_range' hn, sq, sum_mul_sum]; apply Eq.trans (mul_sum ..)
    apply sum_congr rfl; intro j _; rw [mul_sum]; apply sum_congr rfl; intro l _
    dsimp [F]; rw [pow_add]; ring
  rw [energy, show (fun x : ℝ ↦ exp (-x) * p.eval x ^ 2) = _ from _root_.funext e,
    integral_finsetSum (range N) (fun j _ ↦ integrable_finsetSum _ (fun l _ ↦ intg j l))]
  apply sum_congr rfl; intro j _; rw [integral_finsetSum (range N) (fun l _ ↦ intg j l)]
  apply sum_congr rfl; intro l _; dsimp [F]; rw [integral_const_mul, moment]

private lemma choose_gram {N j l : ℕ} (hl : l < N) :
    (∑ i ∈ range N, (j.choose i : ℝ) * (l.choose i : ℝ)) = ((j + l).choose l : ℝ) := by
  have h : ∑ i ∈ range (l + 1), j.choose i * l.choose i = (j + l).choose l := by
    rw [Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    apply sum_congr rfl; intro i hi; rw [Nat.choose_symm (mem_range_succ_iff.mp hi)]
  have ext : ∑ i ∈ range (l + 1), j.choose i * l.choose i =
      ∑ i ∈ range N, j.choose i * l.choose i := by
    apply sum_subset (Finset.range_mono hl); intro i _ hi
    have hli : l < i := by simp only [Finset.mem_range, not_lt] at hi; omega
    rw [Nat.choose_eq_zero_of_lt hli, mul_zero]
  exact_mod_cast ext.symm.trans h

private lemma coeff_binomial (j i : ℕ) :
    ((1 - X : ℝ[X]) ^ j).coeff i = (-1 : ℝ) ^ i * j.choose i := by
  induction j generalizing i with
  | zero => cases i <;> simp [coeff_one]
  | succ j ih =>
    rw [pow_succ, mul_sub, mul_one, coeff_sub]
    cases i with
    | zero => simp [ih]
    | succ i => rw [coeff_mul_X, ih, ih, Nat.choose_succ_succ]; push_cast; rw [pow_succ]; ring

private lemma expansion (p : ℝ[X]) {N : ℕ} (hd : p.natDegree < N) (i : ℕ) :
    (coords p).coeff i =
      ∑ j ∈ range N, (-1 : ℝ) ^ i * ((factorialPoly p).coeff j * j.choose i) := by
  have d := (degree_le_scaled (fun j ↦ (j.factorial : ℝ)) p).trans_lt hd
  have e := (factorialPoly p).as_sum_range_C_mul_X_pow' d
  change ((factorialPoly p).comp (1 - X)).coeff i = _; conv_lhs => rw [e]
  simp only [sum_comp, mul_comp, C_comp, pow_comp, X_comp, finsetSum_coeff, coeff_C_mul,
    coeff_binomial]
  apply sum_congr rfl; intro j _; ring

private lemma isometry (p : ℝ[X]) {N : ℕ} (hd : p.natDegree < N) :
    energy p = ∑ i ∈ range N, (coords p).coeff i ^ 2 := by
  let b := fun j ↦ (factorialPoly p).coeff j
  let f := fun i j l ↦ b j * b l * ((j.choose i : ℝ) * (l.choose i : ℝ))
  have e (i) : (coords p).coeff i ^ 2 = ∑ j ∈ range N, ∑ l ∈ range N, f i j l := by
    rw [expansion p hd, sq, sum_mul_sum]; apply sum_congr rfl; intro j _
    apply sum_congr rfl; intro l _
    dsimp [f, b]
    have s : ((-1 : ℝ) ^ i) ^ 2 = 1 := by rw [← pow_mul, Nat.mul_comm, pow_mul]; norm_num
    linear_combination
      ((factorialPoly p).coeff j * j.choose i) * ((factorialPoly p).coeff l * l.choose i) * s
  rw [gram p hd]; simp_rw [e]
  rw [sum_comm (s := range N) (t := range N) (f := fun i j ↦ ∑ l ∈ range N, f i j l)]
  apply sum_congr rfl; intro j hj; rw [sum_comm]; apply sum_congr rfl; intro l hl
  simp only [f, ← mul_sum, choose_gram (Finset.mem_range.mp hl), b, factorialPoly, coeff_scaled]
  have fact : ((j + l).choose l : ℝ) * j.factorial * l.factorial = (j + l).factorial := by
    exact_mod_cast Nat.add_choose_mul_factorial_mul_factorial j l
  linear_combination -(p.coeff j * p.coeff l) * fact

private def theta (n : ℕ) := π / (2 * n + 1)
private def mode (n i : ℕ) := cos (((i : ℝ) + 1 / 2) * theta n)
private def stepSize (n : ℕ) := 2 * sin (π / (4 * n + 2))
private lemma phase (n : ℕ) : (2 * n + 1 : ℝ) * theta n = π := by
  dsimp [theta]; field_simp
private lemma theta_half (n : ℕ) : theta n / 2 = π / (4 * n + 2) := by
  dsimp [theta]; field_simp; ring
private lemma step_pos (n : ℕ) : 0 < stepSize n := by
  apply mul_pos (by norm_num); apply Real.sin_pos_of_pos_of_lt_pi (by positivity)
  rw [div_lt_iff₀ (by positivity)]
  nlinarith [Real.pi_pos, mul_nonneg (Nat.cast_nonneg n) Real.pi_pos.le]
private lemma mode_pos {n i : ℕ} (hi : i < n) : 0 < mode n i := by
  apply Real.cos_pos_of_mem_Ioo
  have hp : 0 < theta n := by unfold theta; positivity
  have lt : (i : ℝ) < n := by exact_mod_cast hi
  constructor
  · have h : 0 ≤ ((i : ℝ) + 1 / 2) * theta n := by positivity
    linarith [Real.pi_pos]
  · nlinarith only [phase n, mul_pos (sub_pos.mpr lt) hp]
private lemma mode_end (n : ℕ) : mode n n = 0 := by
  rw [mode, show ((n : ℝ) + 1 / 2) * theta n = π / 2 by linarith only [phase n],
    Real.cos_pi_div_two]
private lemma mode_rec (n i : ℕ) : mode n (i - 1) + mode n (i + 1) =
    (2 - stepSize n ^ 2) * mode n i := by
  let a := ((i : ℝ) + 1 / 2) * theta n
  have prev : mode n (i - 1) = cos (a - theta n) := by
    cases i with
    | zero => simp only [mode, a, Nat.zero_sub, Nat.cast_zero, zero_add]
              rw [show (1 / 2 : ℝ) * theta n - theta n = -(1 / 2 * theta n) by ring, cos_neg]
    | succ j => dsimp [a, mode]; congr 1; push_cast; ring
  have next : mode n (i + 1) = cos (a + theta n) := by
    unfold mode; congr 1; dsimp [a]; push_cast; ring
  have ident : 2 * cos (theta n) = 2 - stepSize n ^ 2 := by
    have d := Real.cos_two_mul (theta n / 2)
    rw [show 2 * (theta n / 2) = theta n by ring] at d
    have e := Real.sin_sq_add_cos_sq (theta n / 2); rw [theta_half] at e d
    dsimp [stepSize]; nlinarith only [d, e]
  rw [prev, next, ← ident, Real.cos_add, Real.cos_sub]; change _ = _ * cos a; ring

-- The telescoping flux has zero endpoint values. The remaining edge terms are squares.
private lemma path {n : ℕ} (v : ℕ → ℝ) (vn : v n = 0) :
    let w := mode n
    (∑ i ∈ range n, (v i - v (i + 1)) ^ 2) - stepSize n ^ 2 * ∑ i ∈ range n, v i ^ 2 =
      ∑ i ∈ range n, w i * w (i + 1) * (v i / w i - v (i + 1) / w (i + 1)) ^ 2 := by
  let w := mode n; let L := stepSize n ^ 2
  let H := fun i ↦ (1 - w (i - 1) / w i) * v i ^ 2
  have edge (i : ℕ) (hi : i < n) : (v i - v (i + 1)) ^ 2 - L * v i ^ 2 = H (i + 1) - H i +
      w i * w (i + 1) * (v i / w i - v (i + 1) / w (i + 1)) ^ 2 := by
    have wi : w i ≠ 0 := (mode_pos hi).ne'
    have eig : w (i - 1) + w (i + 1) = (2 - L) * w i := mode_rec ..
    dsimp only [H]; rw [Nat.add_one_sub_one]
    rcases lt_or_eq_of_le (by omega : i + 1 ≤ n) with inn | last
    · have wj : w (i + 1) ≠ 0 := (mode_pos inn).ne'
      rw [show w (i - 1) = (2 - L) * w i - w (i + 1) by linarith only [eig]]
      field_simp [wi, wj]; ring
    · have e : w (i + 1) = 0 := last ▸ mode_end n
      have z : v (i + 1) = 0 := last ▸ vn
      rw [e, add_zero] at eig; rw [eig, e, z]; simp [wi]; ring
  have flux (m : ℕ) : ∑ i ∈ range m, (H (i + 1) - H i) = H m - H 0 := by
    induction m with | zero => simp | succ m ih => rw [sum_range_succ, ih]; ring
  have h0 : H 0 = 0 := by
    by_cases hn : n = 0
    · subst n; simp [H, vn]
    · have nz : w 0 ≠ 0 := (mode_pos (Nat.pos_of_ne_zero hn)).ne'; simp [H, nz]
  have hn : H n = 0 := by simp [H, vn]
  change _ - L * _ = _
  rw [mul_sum, ← sum_sub_distrib, sum_congr rfl (fun i hi ↦ edge i (Finset.mem_range.mp hi)),
    sum_add_distrib, flux, h0, hn, sub_zero, zero_add]

private lemma boundary {n : ℕ} (i : ℕ) (hi : i ≤ n) : 0 ≤ mode n i := by
  rcases lt_or_eq_of_le hi with h | rfl
  · exact (mode_pos h).le
  · rw [mode_end]

private lemma modes_energy (n : ℕ) :
    ∑ i ∈ range n, (mode n i - mode n (i + 1)) ^ 2 =
      stepSize n ^ 2 * ∑ i ∈ range n, mode n i ^ 2 := by
  have h := path (mode n) (mode_end n)
  apply sub_eq_zero.mp; rw [h]; apply sum_eq_zero; intro i hi
  have hi := Finset.mem_range.mp hi
  rcases lt_or_eq_of_le (by omega : i + 1 ≤ n) with hj | hj
  · simp [(mode_pos hi).ne', (mode_pos hj).ne']
  · simp [hj, mode_end]

private lemma data {n : ℕ} (hn : 0 < n) (p : ℝ[X]) (hd : p.natDegree ≤ n) :
    let u := (coords p).coeff; let v := (coords p.derivative).coeff
    v n = 0 ∧ energy p.derivative = ∑ i ∈ range n, v i ^ 2 ∧
      energy p = u 0 ^ 2 + ∑ i ∈ range n, (v i - v (i + 1)) ^ 2 := by
  have dd : p.derivative.natDegree < n := by rw [natDegree_derivative]; omega
  have dif (i : ℕ) : (coords p).coeff (i + 1) = (coords p.derivative).coeff (i + 1) -
      (coords p.derivative).coeff i := by
    rw [link p, coeff_add, coeff_C_succ, sub_mul, one_mul, coeff_sub, coeff_X_mul, zero_add]
  refine ⟨coeff_eq_zero_of_natDegree_lt ((deg_coords _).trans_lt dd), isometry _ dd, ?_⟩
  rw [isometry p (N := n + 1) (by omega), sum_range_succ', add_comm]; congr 1
  apply sum_congr rfl; intro i _; rw [dif]; ring

private lemma squared_bound {n : ℕ} (hn : 0 < n) (p : ℝ[X]) (hd : p.natDegree ≤ n) :
    stepSize n ^ 2 * energy p.derivative ≤ energy p := by
  have ⟨vn, outE, inE⟩ := data hn p hd
  let v := (coords p.derivative).coeff
  have h := path v vn
  have pos : 0 ≤ ∑ i ∈ range n, mode n i * mode n (i + 1)*
      (v i / mode n i - v (i + 1) / mode n (i + 1)) ^ 2 := by
    apply sum_nonneg; intro i hi; have lt := Finset.mem_range.mp hi
    exact mul_nonneg (mul_nonneg (mode_pos lt).le (boundary _ (by omega))) (sq_nonneg _)
  rw [outE, inE]; change _ * (∑ i ∈ range n, v i ^ 2) ≤ _ + ∑ i ∈ range n, (v i - v (i + 1)) ^ 2
  linarith only [h, pos, sq_nonneg ((coords p).coeff 0)]

-- Choose the derivative coordinates to be the cosine mode, and the input's constant coordinate 0.
private lemma witness {n : ℕ} (hn : 0 < n) : ∃ p : ℝ[X], p.natDegree = n ∧
    0 < energy p ∧ stepSize n ^ 2 * energy p.derivative = energy p := by
  classical
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  let w := mode (m + 1); let V : ℝ[X] := ∑ i ∈ range (m + 1), monomial i (w i)
  let U := (1 - X) * V - C (w 0); let p := invert U
  have vcoeff (i : ℕ) : V.coeff i = if i < m + 1 then w i else 0 := by
    simp only [V, finsetSum_coeff, coeff_monomial_apply, sum_ite_eq', Finset.mem_range]
  have top : V.coeff m ≠ 0 := by
    rw [vcoeff, ite_eq_left (by omega)]; exact (mode_pos (by omega)).ne'
  have vd : V.natDegree = m := natDegree_eq_of_le_of_coeff_ne_zero
    (natDegree_le_iff_coeff_eq_zero.mpr (fun i hi ↦ by rw [vcoeff, ite_eq_right (by omega)])) top
  have hc (i : ℕ) : U.coeff (i + 1) = V.coeff (i + 1) - V.coeff i := by
    simp [U, sub_mul, coeff_X_mul]
  have uz : U.coeff 0 = 0 := by simp [U, sub_mul, vcoeff]
  have ud : U.natDegree = m + 1 := by
    apply natDegree_eq_of_le_of_coeff_ne_zero
    · apply natDegree_le_iff_coeff_eq_zero.mpr; intro j hj; cases j with
      | zero => omega
      | succ i =>
        rw [hc, vcoeff, vcoeff, ite_eq_right (by omega), ite_eq_right (by omega), sub_zero]
    · rw [hc, vcoeff (m + 1), ite_eq_right (lt_irrefl _), zero_sub]; exact neg_ne_zero.mpr top
  have tr : coords p = U := inverse U
  have pd : p.natDegree = m + 1 := by
    apply le_antisymm
    · exact (degree_le_scaled _ _).trans (by rw [deg_reflect, ud])
    · exact ud ▸ tr ▸ deg_coords p
  have conn := link p; rw [tr] at conn
  have constEq : p.coeff 0 = -w 0 := by
    have e := congrArg (eval 1) conn; simpa [U] using e.symm
  have dt : coords p.derivative = V := by
    apply mul_left_cancel₀ (show (1 - X : ℝ[X]) ≠ 0 by
      intro e; have h := congrArg (eval 0) e; simp at h)
    rw [constEq, map_neg] at conn
    change (1 - X) * V - C (w 0) = _ at conn; linear_combination -conn
  have ⟨_, outE, inE⟩ := data hn p pd.le
  rw [dt] at outE inE; rw [tr, uz] at inE
  have v (i : ℕ) (hi : i ≤ m + 1) : V.coeff i = w i := by
    rw [vcoeff]; split_ifs with lt
    · rfl
    · have e : i = m + 1 := by omega
      subst i; exact (mode_end _).symm
  have e1 : energy p.derivative = ∑ i ∈ range (m + 1), w i ^ 2 := by
    rw [outE]; apply sum_congr rfl; intro i hi; rw [v i (Finset.mem_range.mp hi).le]
  have e2 : energy p = ∑ i ∈ range (m + 1), (w i - w (i + 1)) ^ 2 := by
    rw [inE]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]
    apply sum_congr rfl; intro i hi; have lt := Finset.mem_range.mp hi
    rw [v i lt.le, v (i + 1) (by omega)]
  have achieved : stepSize (m + 1) ^ 2 * energy p.derivative = energy p := by
    rw [e1, e2]; exact (modes_energy _).symm
  have nonzero : 0 < energy p.derivative := by
    rw [e1]; apply lt_of_lt_of_le (sq_pos_of_pos (mode_pos hn))
    exact single_le_sum (fun i _ ↦ sq_nonneg (w i)) (mem_range_succ_iff.mpr (Nat.zero_le m))
  exact ⟨p, pd, achieved ▸ mul_pos (sq_pos_of_pos (step_pos _)) nonzero, achieved⟩

private lemma energy_nonneg (p : ℝ[X]) : 0 ≤ energy p := by
  rw [isometry p (Nat.lt_succ_self _)]; exact sum_nonneg fun i _ ↦ sq_nonneg _

end LaguerreMarkov

open LaguerreMarkov in
/-- **Turán's sharp Laguerre-weighted Markov inequality.** For real polynomials let
$L(p)=(\int_0^\infty e^{-x}|p(x)|^2\,dx)^{1/2}$. For each integer $n\ge1$ and every $p$ of
degree at most $n$, one has $L(p')\le L(p)/(2\sin(\pi/(4n+2)))$. A polynomial of degree $n$
with positive norm attains the bound.

Source: G. Nikolov and A. Shadrin, *On the $L_2$ Markov inequality with Laguerre weight*, in
*Progress in Approximation Theory and Applicable Complex Analysis: In Memory of Q. I. Rahman*,
Springer Optimization and Its Applications 117 (2017), 1–17,
[DOI](https://doi.org/10.1007/978-3-319-49242-1_1), read in
[arXiv:1605.02508v1](https://arxiv.org/pdf/1605.02508v1), pp. 1–2 for the norm and best
constant, and (3), p. 4, for the exact constant at Laguerre parameter zero, attributed there to
P. Turán [29]. The degree-$n$ witness is constructed here. -/
theorem turan_laguerre_markov (n : ℕ) (hn : 0 < n) :
    let L := fun p : ℝ[X] ↦ √(∫ x in Ioi (0 : ℝ), exp (-x) * p.eval x ^ 2)
    let c := 1 / (2 * sin (π / (4 * n + 2)))
    (∀ p : ℝ[X], p.natDegree ≤ n → L p.derivative ≤ c * L p) ∧
      ∃ p : ℝ[X], p.natDegree = n ∧ 0 < L p ∧ L p.derivative = c * L p := by
  have pos := step_pos n
  change (∀ p : ℝ[X], _ → √(energy p.derivative) ≤ (1 / stepSize n) * √(energy p)) ∧
    ∃ p : ℝ[X], _ ∧ 0 < √(energy p) ∧ √(energy p.derivative) = (1 / stepSize n) * √(energy p)
  constructor
  · intro p hd; rw [one_div_mul_eq_div, le_div_iff₀ pos,
      ← sq_le_sq₀ (mul_nonneg (sqrt_nonneg _) pos.le) (sqrt_nonneg _), mul_pow,
      Real.sq_sqrt (energy_nonneg _), Real.sq_sqrt (energy_nonneg _), mul_comm]
    exact squared_bound hn p hd
  · obtain ⟨p, hd, ep, att⟩ := witness hn
    refine ⟨p, hd, Real.sqrt_pos.mpr ep, ?_⟩
    rw [one_div_mul_eq_div, eq_div_iff pos.ne', ← sq_eq_sq₀ (mul_nonneg (sqrt_nonneg _) pos.le)
      (sqrt_nonneg _), mul_pow, Real.sq_sqrt (energy_nonneg _), Real.sq_sqrt ep.le, mul_comm]
    exact att

end Polynomial
