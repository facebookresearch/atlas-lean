/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.SpecialFunctions.JacobiPolynomial
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Sharp Bernstein inequality in the Jacobi-weighted integral norm

Beta moments relate the derivative form to the shifted Jacobi operator without evaluating singular
endpoint weights. Expanding in its polynomial eigenfunctions gives the bound and equality at the
top mode.
-/

public noncomputable section
namespace Polynomial
open Finset Real MeasureTheory Set
namespace JacobiBernstein

private def wt (a b t : ℝ) := t ^ (a - 1) * (1 - t) ^ (b - 1)
private def B (a b : ℝ) := ∫ t in (0 : ℝ)..1, wt a b t
private def mass {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : ℝ[X] →ₗ[ℝ] ℝ where
  toFun p := ∫ t in (0 : ℝ)..1, p.eval t * wt a b t
  map_add' p q := by
    simp only [eval_add, add_mul]; exact intervalIntegral.integral_add
      (intervalIntegrable_eval_mul_weight ha hb p) (intervalIntegrable_eval_mul_weight ha hb q)
  map_smul' c p := by simp only [smul_eq_C_mul, eval_mul, eval_C, RingHom.id_apply, smul_eq_mul,
    mul_assoc, intervalIntegral.integral_const_mul]
private lemma scale {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (c : ℝ) (p : ℝ[X]) :
    mass ha hb (C c * p) = c * mass ha hb p := by rw [← smul_eq_C_mul, map_smul, smul_eq_mul]

private lemma beta_cast (a b : ℝ) : (B a b : ℂ) = Complex.betaIntegral a b := by
  rw [B, ← intervalIntegral.integral_ofReal, Complex.betaIntegral]
  apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one; intro x hx
  dsimp [wt]; rw [Complex.ofReal_mul, Complex.ofReal_cpow hx.1.le,
    Complex.ofReal_cpow (sub_nonneg.mpr hx.2.le)]; push_cast; rfl
private lemma beta_rec {u b : ℝ} (hu : 0 < u) (hb : 0 < b) : u * B u (b + 1) = b * B (u + 1) b := by
  apply Complex.ofReal_injective; push_cast; rw [beta_cast, beta_cast]; push_cast
  exact Complex.betaIntegral_recurrence (u := (u : ℂ)) (v := (b : ℂ)) hu hb

private lemma moment {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (j l : ℕ) :
    mass ha hb (X ^ j * (1 - X) ^ l) = B (a + j) (b + l) := by
  change (∫ t in (0 : ℝ)..1, _ * wt a b t) = ∫ t in (0 : ℝ)..1, wt _ _ t
  apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one; intro x hx
  simp only [eval_mul, eval_pow, eval_X, eval_sub, eval_one, wt]
  rw [show a + j - 1 = (a - 1) + j by ring, show b + l - 1 = (b - 1) + l by ring,
    Real.rpow_add hx.1, Real.rpow_add (sub_pos.mpr hx.2), Real.rpow_natCast, Real.rpow_natCast]
  ring

private def flux (a b : ℝ) (p : ℝ[X]) := X * (1 - X) * p.derivative + (C a - C (a + b) * X) * p
private def op (a b : ℝ) : ℝ[X] →ₗ[ℝ] ℝ[X] where
  toFun p := -(flux a b p.derivative)
  map_add' p q := by simp only [derivative_add, flux, mul_add]; ring
  map_smul' r p := by simp only [smul_eq_C_mul, derivative_C_mul, RingHom.id_apply, flux]; ring
private def eig (a b : ℝ) (j : ℕ) := (j : ℝ) * (j + a + b - 1)
private lemma eigen {a b : ℝ} (ha : 0 < a) (j : ℕ) : op a b (shiftedJacobi a b j) =
    C (eig a b j) * shiftedJacobi a b j := by
  change -(_ + _) = _; rw [shiftedJacobi_ode ha b j, neg_mul, neg_neg]; rfl

-- The Beta recurrence gives zero integrated flux even when the weight diverges at an endpoint.
private lemma zero_flux {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (p : ℝ[X]) :
    mass ha hb (flux a b p) = 0 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [show flux a b (p + q) = flux a b p + flux a b q by simp only [flux, derivative_add]; ring,
      map_add, hp, hq, add_zero]
  | monomial j c =>
    rw [← C_mul_X_pow_eq_monomial]
    have form : flux a b (C c * X ^ j) = C (c * (a + j)) * (X ^ j * (1 - X) ^ 1) -
        C (c * b) * (X ^ (j + 1) * (1 - X) ^ 0) := by
      cases j with
      | zero => simp [flux]; ring
      | succ i => simp only [flux, derivative_C_mul, derivative_pow, derivative_X, Nat.cast_succ,
          Nat.add_one_sub_one, pow_one, pow_zero, mul_one, map_add, map_mul, map_natCast, map_one]
                  rw [pow_succ X i, pow_succ X (i + 1)]; ring
    rw [form, map_sub, scale, scale, moment ha hb, moment ha hb]; push_cast
    simp only [add_zero]; rw [show a + (j + 1 : ℝ) = (a + j) + 1 by ring]
    linear_combination c * beta_rec (show 0 < a + (j : ℝ) by positivity) hb

private lemma green {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (p q : ℝ[X]) :
    mass ha hb (X * (1 - X) * p.derivative * q.derivative) = mass ha hb (op a b p * q) := by
  have id : flux a b (p.derivative * q) =
      X * (1 - X) * p.derivative * q.derivative - op a b p * q := by
    change _ = _ - (-(flux a b p.derivative)) * q; simp only [flux, derivative_mul]; ring
  have e := zero_flux ha hb (p.derivative * q); rw [id, map_sub, sub_eq_zero] at e; exact e

private lemma basis_degree {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (j : ℕ) :
    (shiftedJacobi a b j).natDegree = j := by
  classical
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · apply natDegree_le_iff_coeff_eq_zero.mpr; intro i hi
    simp only [shiftedJacobi, finsetSum_coeff, coeff_C_mul_X_pow]
    apply sum_eq_zero; intro l hl; split_ifs with eq
    · have := Finset.mem_range.mp hl; omega
    · rfl
  · simp only [shiftedJacobi, finsetSum_coeff, coeff_C_mul_X_pow, sum_ite_eq, Finset.mem_range,
      Nat.lt_succ_self, ite_true, Nat.choose_self, Nat.cast_one, mul_one]
    cases j with
    | zero => simp
    | succ k =>
      have h : 0 < (k + 1 : ℕ) + a + b - (1 : ℝ) := by
        push_cast; linarith [Nat.cast_nonneg (α := ℝ) k]
      exact div_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) (ascPochhammer_pos _ _ h).ne')
        (ascPochhammer_pos _ _ ha).ne'

private lemma span {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (n : ℕ) (p : ℝ[X]) (d : p.natDegree ≤ n) :
    ∃ c : ℕ → ℝ, p = ∑ j ∈ range (n + 1), C (c j) * shiftedJacobi a b j := by
  induction n generalizing p with
  | zero =>
    refine ⟨fun _ ↦ p.coeff 0, ?_⟩; have hp := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero d)
    simpa [shiftedJacobi] using hp
  | succ n ih =>
    let J := shiftedJacobi a b (n + 1); have dJ : J.natDegree = n + 1 := basis_degree ha hb _
    have lc : J.coeff (n + 1) ≠ 0 := by
      rw [← dJ, coeff_natDegree]
      exact leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt (show 0 < J.natDegree by omega))
    let k := p.coeff (n + 1) / J.coeff (n + 1); let q := p - C k * J
    have qd : q.natDegree ≤ n := by
      apply natDegree_le_iff_coeff_eq_zero.mpr; intro j hj; rw [coeff_sub, coeff_C_mul]
      rcases lt_or_eq_of_le (by omega : n + 1 ≤ j) with h | rfl
      · rw [coeff_eq_zero_of_natDegree_lt (d.trans_lt h), coeff_eq_zero_of_natDegree_lt (dJ ▸ h)]
        ring
      · dsimp [k]; field_simp; ring
    obtain ⟨c, rep⟩ := ih q qd
    refine ⟨fun j ↦ if j = n + 1 then k else c j, ?_⟩; rw [sum_range_succ]
    simp only [ite_true]; rw [sum_congr rfl (g := fun j ↦ C (c j) * shiftedJacobi a b j)
      (fun j hj ↦ by rw [ite_eq_right (Finset.mem_range.mp hj).ne])]; rw [← rep]; dsimp [q, J]; ring

private lemma diagonal {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (N : ℕ) (c d : ℕ → ℝ) :
    let J := shiftedJacobi a b
    mass ha hb ((∑ j ∈ range N, C (c j) * J j) * (∑ l ∈ range N, C (d l) * J l)) =
      ∑ j ∈ range N, c j * d j * mass ha hb ((J j) ^ 2) := by
  classical
  let J := shiftedJacobi a b; dsimp only; rw [sum_mul_sum, map_sum]
  apply sum_congr rfl; intro i hi; rw [map_sum, sum_eq_single_of_mem i hi]
  · rw [show C (c i) * J i * (C (d i) * J i) = C (c i * d i) * (J i) ^ 2 by rw [map_mul]; ring,
      scale]
  · intro j _ ne
    rw [show C (c i) * J i * (C (d j) * J j) = C (c i * d j) * (J i * J j) by
      rw [map_mul]; ring,
      scale]
    have h : mass ha hb (J i * J j) = 0 := by
      change (∫ t in (0 : ℝ)..1, _ * _) = 0; simpa only [eval_mul, J, wt] using
        integral_shiftedJacobi_mul_shiftedJacobi ha hb ne.symm
    rw [h, mul_zero]

private lemma norm_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (n : ℕ) :
    0 < mass ha hb ((shiftedJacobi a b n) ^ 2) := by
  change 0 < ∫ t in (0 : ℝ)..1, _ * _; simp only [eval_pow, wt]
  cases n with
  | zero =>
    rw [integral_shiftedJacobi_zero_sq ha hb]
    exact div_pos (mul_pos (Real.Gamma_pos_of_pos ha) (Real.Gamma_pos_of_pos hb))
      (Real.Gamma_pos_of_pos (by positivity))
  | succ n =>
    rw [integral_shiftedJacobi_sq ha hb (by omega)]; push_cast
    have h : 0 < (n : ℝ) + 1 + a + b - 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have h' : 0 < 2 * ((n : ℝ) + 1) + a + b - 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    apply div_pos (mul_pos (mul_pos (by positivity) (sq_pos_of_pos (Real.Gamma_pos_of_pos ha)))
      (Real.Gamma_pos_of_pos (by positivity)))
    exact mul_pos (mul_pos (Real.Gamma_pos_of_pos (by positivity)) h') (Real.Gamma_pos_of_pos h)

private lemma bound {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (n : ℕ) (p : ℝ[X]) (d : p.natDegree ≤ n) :
    mass ha hb (X * (1 - X) * p.derivative * p.derivative) ≤ eig a b n * mass ha hb (p ^ 2) := by
  let J := shiftedJacobi a b; obtain ⟨c, rep⟩ := span ha hb n p d
  have e : op a b p = ∑ j ∈ range (n + 1), C (eig a b j * c j) * J j := by
    rw [rep, map_sum]; apply sum_congr rfl; intro j _
    rw [← smul_eq_C_mul, map_smul, eigen ha, smul_eq_C_mul, map_mul]; dsimp [J]; ring
  rw [green ha hb, e, rep, diagonal ha hb, sq, diagonal ha hb, mul_sum]
  apply sum_le_sum; intro j hj
  have mono : eig a b j ≤ eig a b n := by
    have h := Finset.mem_range_succ_iff.mp hj
    by_cases eq : j = n
    · simp [eq]
    · have h' : (j : ℝ) < n := by exact_mod_cast lt_of_le_of_ne h eq
      have pos : 0 < (n : ℝ) + j + a + b - 1 := by
        have h₁ : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
        linarith [Nat.cast_nonneg (α := ℝ) j]
      dsimp [eig]; nlinarith only [mul_nonneg (sub_nonneg.mpr h'.le) pos.le]
  have h := mul_le_mul_of_nonneg_right mono (mul_nonneg (sq_nonneg (c j)) (norm_pos ha hb j).le)
  linarith only [h]

private def original (α β x : ℝ) := (1 + x) ^ α * (1 - x) ^ β
private def G (α β : ℝ) (p : ℝ[X]) := ∫ x in (-1 : ℝ)..1, p.eval x ^ 2 * original α β x
private def D (α β : ℝ) (p : ℝ[X]) :=
  ∫ x in (-1 : ℝ)..1, (1 - x ^ 2) * p.derivative.eval x ^ 2 * original α β x
private def pullback (p : ℝ[X]) := p.comp (C 2 * X - 1)
private def extendBack (p : ℝ[X]) := p.comp (C (1 / 2) * (X + 1))
private def jacScale (α β : ℝ) := 2 * ((2 : ℝ) ^ α * (2 : ℝ) ^ β)

private lemma jacScale_pos (α β : ℝ) : 0 < jacScale α β := by unfold jacScale; positivity
private lemma pb_eval (p : ℝ[X]) (t : ℝ) : (pullback p).eval t = p.eval (2 * t - 1) := by
  simp [pullback, eval_comp]
private lemma pb_deriv (p : ℝ[X]) (t : ℝ) :
    (pullback p).derivative.eval t = 2 * p.derivative.eval (2 * t - 1) := by
  simp [pullback, derivative_comp, eval_comp, derivative_mul]
private lemma weight_subst (α β : ℝ) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    original α β (2 * t - 1) = ((2 : ℝ) ^ α * (2 : ℝ) ^ β) * wt (α + 1) (β + 1) t := by
  dsimp [original, wt]
  rw [show 1 + (2 * t - 1) = 2 * t by ring, show 1 - (2 * t - 1) = 2 * (1 - t) by ring,
    Real.mul_rpow (by norm_num) ht.1.le, Real.mul_rpow (by norm_num) (sub_nonneg.mpr ht.2.le)]
  simp; ring
private lemma substitution (f : ℝ → ℝ) :
    (∫ x in (-1 : ℝ)..1, f x) = 2 * (∫ t in (0 : ℝ)..1, f (2 * t - 1)) := by
  have h := (intervalIntegral.smul_integral_comp_mul_add (a:=0) (b:=1) f 2 (-1)).symm
  norm_num only [mul_zero, zero_add, mul_one, smul_eq_mul] at h; simpa only [sub_eq_add_neg] using h
private lemma integrals {α β : ℝ} (ha : 0 < α + 1) (hb : 0 < β + 1) (p : ℝ[X]) :
    let q := pullback p
    G α β p = jacScale α β * mass ha hb (q ^ 2) ∧
      D α β p = jacScale α β * mass ha hb (X * (1 - X) * q.derivative * q.derivative) := by
  let s := (2 : ℝ) ^ α * (2 : ℝ) ^ β
  constructor
  · rw [G, substitution]; change 2 * _ = (2 * s) * (∫ t in (0 : ℝ)..1, _)
    rw [mul_assoc]; congr 1; rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one; intro t ht
    simp only [eval_pow, pb_eval, weight_subst α β ht]; dsimp [s]; ring
  · rw [D, substitution]; change 2 * _ = (2 * s) * (∫ t in (0 : ℝ)..1, _)
    rw [mul_assoc]; congr 1; rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one; intro t ht
    simp only [eval_mul, eval_sub, eval_one, eval_X, pb_deriv, weight_subst α β ht]
    dsimp [s]; ring

private lemma affine_degree (c d : ℝ) (h : c ≠ 0) : (C c * X + C d).natDegree = 1 := by
  rw [natDegree_add_eq_left_of_natDegree_lt (by
    rw [natDegree_C_mul h, natDegree_X, natDegree_C]; decide),
    natDegree_C_mul h, natDegree_X]
private lemma pull_deg (p : ℝ[X]) : (pullback p).natDegree = p.natDegree := by
  have e : C (2 : ℝ) * X - 1 = C 2 * X + C (-1) := by simp [sub_eq_add_neg]
  rw [pullback, natDegree_comp, e, affine_degree _ _ (by norm_num), mul_one]
private lemma back (p : ℝ[X]) : pullback (extendBack p) = p := by
  rw [pullback, extendBack, comp_assoc]; simp only [mul_comp, C_comp, add_comp, X_comp, one_comp]
  rw [show C (1 / 2 : ℝ) * (C 2 * X - 1 + 1) = X by
    rw [sub_add_cancel, ← mul_assoc, ← map_mul]; norm_num]; simp

end JacobiBernstein
open JacobiBernstein in
/-- **Sharp Jacobi-weighted Bernstein inequality.** For $\alpha,\beta>-1$ set
$w(x)=(1+x)^\alpha(1-x)^\beta$. Every real polynomial $p$ of degree at most $n$ satisfies
$\int_{-1}^1 (1-x^2)|p'(x)|^2 w(x)\,dx\le n(n+1+\alpha+\beta)\int_{-1}^1 |p(x)|^2w(x)\,dx$.
The normalized Jacobi polynomial $R_n^{(\alpha+1,\beta+1)}((x+1)/2)$ has degree $n$,
positive weighted squared norm, and attains equality. Here $R_n$ is the shifted Jacobi polynomial
on $[0,1]$ with $R_n(0)=1$.

Source: S. Kalmykov, B. Nagy and V. Totik, *Bernstein- and Markov-type inequalities*,
Surveys in Approximation Theory 9 (2021), 1–17. The
[addendum to Problem 7](https://surveys-in-approximation-theory.com/papers/19/19add.pdf), p. 1,
and the revised [arXiv:2104.02348v2](https://arxiv.org/pdf/2104.02348v2), (46), p. 19, give the
inequality and equality at the Jacobi polynomial, attributed to A. Guessab and G. V. Milovanović
([8] in the revised survey). The degree-zero case is included here. -/
theorem jacobi_weighted_bernstein (α β : ℝ) (hα : -1 < α) (hβ : -1 < β) (n : ℕ) :
    let w := fun x : ℝ ↦ (1 + x) ^ α * (1 - x) ^ β
    let G := fun p : ℝ[X] ↦ ∫ x in (-1 : ℝ)..1, p.eval x ^ 2 * w x
    let D := fun p : ℝ[X] ↦ ∫ x in (-1 : ℝ)..1, (1 - x ^ 2) * p.derivative.eval x ^ 2 * w x
    let L := (n : ℝ) * (n + 1 + α + β)
    let J := (shiftedJacobi (α + 1) (β + 1) n).comp (C (1 / 2) * (X + 1))
    (∀ p : ℝ[X], p.natDegree ≤ n → D p ≤ L * G p) ∧
      J.natDegree = n ∧ 0 < G J ∧ D J = L * G J := by
  let a := α + 1; let b := β + 1; let J := shiftedJacobi a b n; let S := jacScale α β
  have ha : 0 < a := by dsimp [a]; linarith
  have hb : 0 < b := by dsimp [b]; linarith
  have pos : 0 < S := jacScale_pos ..
  have en : eig a b n = n * (n + 1 + α + β) := by dsimp [eig, a, b]; ring
  change (∀ p : ℝ[X], _ → D α β p ≤ _ * G α β p) ∧
    (extendBack J).natDegree = n ∧ 0 < G α β (extendBack J) ∧ D α β (extendBack J) = _ * _
  rw [← en]; constructor
  · intro p hd; have ⟨g, d⟩ := integrals ha hb p
    rw [d, g]; have h := bound ha hb n (pullback p) (by rwa [pull_deg])
    linarith only [mul_le_mul_of_nonneg_left h pos.le]
  · have ⟨g, d⟩ := integrals ha hb (extendBack J); rw [back] at g d
    have nd : (extendBack J).natDegree = n := by
      rw [← pull_deg (extendBack J), back]; exact basis_degree ha hb n
    refine ⟨nd, g ▸ mul_pos pos (norm_pos ha hb n), ?_⟩
    change D α β (extendBack J) = eig a b n * G α β (extendBack J)
    rw [d, g, green ha hb, eigen ha]; rw [mul_assoc (C _),scale,sq]; ring

end Polynomial
