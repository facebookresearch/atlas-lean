/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.Polynomial.Hermite.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Order.Hom.Set
import Mathlib.Topology.Instances.RealVectorSpace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Hermite zeros as Gaussian weighted Fekete points -/

public noncomputable section
namespace Polynomial
open Finset Real Filter
open scoped Topology
namespace HermiteFekete

private def F {n : ℕ} (x : Fin n → ℝ) := exp (-(∑ i, x i ^ 2) / 2) *
  ∏ i, ∏ j, if i < j then (x j - x i) ^ 2 else 1
private def P {n : ℕ} (x : Fin n → ℝ) : ℝ[X] := ∏ i, (X - C (x i))
private def H (n : ℕ) := (hermite n).map (Int.castRingHom ℝ)
private lemma f_cont (n : ℕ) : Continuous (F (n:=n)) := by
  unfold F; apply Continuous.mul (by fun_prop); apply continuous_finsetProd; intro i _
  apply continuous_finsetProd; intro j _; split_ifs <;> fun_prop
private lemma f_pos {n : ℕ} {x : Fin n → ℝ} (hx : StrictMono x) : 0 < F x := by
  apply mul_pos (exp_pos _); apply prod_pos; intro i _; apply prod_pos; intro j _
  split_ifs with h
  · exact sq_pos_of_pos (sub_pos.mpr (hx h))
  · exact zero_lt_one
private lemma strict_of_pos {n : ℕ} {x : Fin n → ℝ} (mx : Monotone x) (fx : 0 < F x) :
    StrictMono x := by
  intro i j ij; apply lt_of_le_of_ne (mx ij.le); intro eq
  have zero : (∏ k : Fin n, ∏ l : Fin n, if k < l then (x l - x k) ^ 2 else 1) = 0 := by
    apply prod_eq_zero (mem_univ i); apply prod_eq_zero (mem_univ j); simp [ij, eq]
  simp [F, zero] at fx

private lemma bound {n : ℕ} (x : Fin n → ℝ) (i : Fin n) {R : ℝ} (hR : 2 ≤ R)
    (mx : ∀ j, |x j| ≤ R) (eq : |x i| = R) : F x ≤ (2 * R) ^ (2 * n * n) * exp (-R) := by
  have q : R ^ 2 ≤ ∑ j, x j ^ 2 := by
    rw [← eq, sq_abs]; exact single_le_sum (fun j _ ↦ sq_nonneg (x j)) (mem_univ i)
  have ep : exp (-(∑ j, x j ^ 2) / 2) ≤ exp (-R) := by
    apply exp_le_exp.mpr; nlinarith [mul_nonneg (sub_nonneg.mpr hR) (show 0 ≤ R by linarith)]
  let w (j k : Fin n) : ℝ := if j < k then (x k - x j) ^ 2 else 1
  have ng (j k) : 0 ≤ w j k := by dsimp [w]; split_ifs <;> positivity
  have le (j k) : w j k ≤ (2 * R) ^ 2 := by
    dsimp [w]; split_ifs
    · have h := (abs_sub _ _).trans (add_le_add (mx k) (mx j)); rw [← two_mul] at h
      simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) (by linarith)).mpr h
    · nlinarith [sq_nonneg (2 * R - 1)]
  have pr : (∏ j, ∏ k, w j k) ≤ ∏ _j : Fin n, ∏ _k : Fin n, (2 * R) ^ 2 := prod_le_prod₀
    (fun j _ ↦ prod_nonneg (fun k _ ↦ ng j k))
    (fun j _ ↦ prod_le_prod₀ (fun k _ ↦ ng j k) (fun k _ ↦ le j k))
  simp only [prod_const, card_univ, Fintype.card_fin, ← pow_mul] at pr
  change _ * (∏ j, ∏ k, w j k) ≤ _; rw [mul_comm ((2 * R) ^ (2 * n * n))]
  exact mul_le_mul ep pr (prod_nonneg fun j _ ↦ prod_nonneg fun k _ ↦ ng j k) (exp_pos _).le

private lemma exists_maximum {n : ℕ} (hn : 0 < n) : ∃ h : Fin n → ℝ, StrictMono h ∧
    ∀ x : Fin n → ℝ, Monotone x → F x ≤ F h := by
  classical
  let r (i : Fin n) : ℝ := i.val
  have rm : StrictMono r := fun i j h ↦ by dsimp [r]; exact_mod_cast (show i.val < j.val from h)
  have positive := f_pos rm
  let d := 2 * n * n
  have lim : Tendsto (fun R : ℝ ↦ (2 * R) ^ d * exp (-R)) atTop (𝓝 0) := by
    simpa only [mul_pow, mul_assoc, mul_zero] using
      (tendsto_const_nhds (x := (2 : ℝ) ^ d)).mul (tendsto_pow_mul_exp_neg_atTop_nhds_zero d)
  obtain ⟨b, hb⟩ := eventually_atTop.mp (lim.eventually_lt_const positive)
  let B := max (max b 2) (n : ℝ)
  have bb : b ≤ B := (le_max_left ..).trans (le_max_left ..)
  have b2 : 2 ≤ B := (le_max_right ..).trans (le_max_left ..)
  let box := Set.Icc (fun _ : Fin n ↦ -B) (fun _ ↦ B)
  have rr : r ∈ box := by
    constructor <;> intro i
    · dsimp [r]; linarith [Nat.cast_nonneg (α:=ℝ) i.val]
    · exact (show (i.val : ℝ) ≤ n by exact_mod_cast i.isLt.le).trans (le_max_right ..)
  have comp : IsCompact (box ∩ {x : Fin n → ℝ | Monotone x}) :=
    isCompact_Icc.inter_right isClosed_monotone
  obtain ⟨h, hh, best⟩ := comp.exists_isMaxOn ⟨r, rr, rm.monotone⟩ (f_cont n).continuousOn
  have ref : F r ≤ F h := best ⟨rr, rm.monotone⟩
  refine ⟨h, strict_of_pos hh.2 (positive.trans_le ref), fun x mx ↦ ?_⟩
  by_cases hit : x ∈ box
  · exact best ⟨hit, mx⟩
  · have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    obtain ⟨i, _, mi⟩ := exists_max_image univ (fun i ↦ |x i|) univ_nonempty
    have mx' (j) := mi j (mem_univ j)
    have out : B < |x i| := by
      by_contra! le; apply hit; exact ⟨fun j ↦ (abs_le.mp ((mx' j).trans le)).1,
        fun j ↦ (abs_le.mp ((mx' j).trans le)).2⟩
    exact (bound x i (b2.trans out.le) mx' rfl).trans ((hb _ (bb.trans out.le)).le.trans ref)

private def logF {n : ℕ} (x : Fin n → ℝ) := -(∑ i, x i ^ 2) / 2 +
  2*∑ i, ∑ j, if i < j then log (x j - x i) else 0
private lemma log_eq {n : ℕ} {x : Fin n → ℝ} (hx : StrictMono x) : log (F x) = logF x := by
  let w (i j : Fin n) : ℝ := if i < j then (x j - x i) ^ 2 else 1
  have nz (i j) : w i j ≠ 0 := by
    dsimp [w]; split_ifs with lt
    · exact pow_ne_zero _ (sub_ne_zero.mpr (hx lt).ne')
    · exact one_ne_zero
  have inner (i) : (∏ j, w i j) ≠ 0 := prod_ne_zero_iff.mpr (fun j _ ↦ nz i j)
  change log (_ * (∏ i, ∏ j, w i j)) = _
  rw [Real.log_mul (exp_pos _).ne' (prod_ne_zero_iff.mpr (fun i _ ↦ inner i)), log_exp,
    Real.log_prod (fun i _ ↦ inner i)]
  dsimp only [logF]; congr 1; rw [mul_sum]; apply sum_congr rfl; intro i _
  rw [Real.log_prod (fun j _ ↦ nz i j), mul_sum]; apply sum_congr rfl; intro j _
  dsimp [w]; split_ifs <;> simp [Real.log_pow]

private lemma collect {n : ℕ} (x : Fin n → ℝ) (i : Fin n) :
    (∑ j, ∑ k, if j < k then
      ((if k = i then (1 : ℝ) else 0) - (if j = i then 1 else 0)) / (x k - x j) else 0) =
      ∑ j, 1 / (x i - x j) := by
  classical
  have e (j k : Fin n) : (if j < k then
      ((if k = i then (1 : ℝ) else 0) - (if j = i then 1 else 0)) / (x k - x j) else 0) =
      (if k = i then (if j < i then 1 / (x i - x j) else 0) else 0) +
      (if j = i then (if i < k then 1 / (x i - x k) else 0) else 0) := by
    by_cases a : j = i
    · subst j; by_cases b : k = i
      · subst k; simp
      · by_cases lt : i < k
        · simp only [lt, ite_true, b, ite_false, zero_sub, zero_add]; rw [← neg_div_neg_eq]; simp
        · simp [lt, b]
    · by_cases b : k = i
      · subst k; simp [a]
      · simp [a, b]
  simp_rw [e, sum_add_distrib]
  rw [sum_comm (f := fun j k ↦ if j = i then (if i < k then 1 / (x i - x k) else 0) else 0)]
  simp only [sum_ite_eq', mem_univ, ite_true, ← sum_add_distrib]
  apply sum_congr rfl; intro j _; rcases lt_trichotomy j i with lt | rfl | gt
  · simp [lt, not_lt_of_gt lt]
  · simp
  · simp [gt, not_lt_of_gt gt]

private lemma equilibrium {n : ℕ} (x : Fin n → ℝ) (hx : StrictMono x)
    (best : ∀ y : Fin n → ℝ, Monotone y → F y ≤ F x) (i : Fin n) :
    2 * ∑ j, 1 / (x i - x j) = x i := by
  classical
  let d (j : Fin n) : ℝ := if j = i then 1 else 0
  let y (s : ℝ) (j : Fin n) := x j + s * d j
  have ini (j) : y 0 j = x j := by simp [y]
  have der (j) : HasDerivAt (fun s ↦ y s j) (d j) 0 := by
    simpa [y] using ((hasDerivAt_id (0 : ℝ)).mul_const (d j)).const_add (x j)
  have nearby : ∀ᶠ s in 𝓝 (0 : ℝ), StrictMono (y s) := by
    have pair (j k : Fin n) : ∀ᶠ s in 𝓝 (0 : ℝ), j < k → y s j < y s k := by
      by_cases lt : j < k
      · have near := (der j).continuousAt.eventually_lt (der k).continuousAt
          (show y 0 j < y 0 k by simpa only [ini] using hx lt)
        exact near.mono (fun s h _ ↦ h)
      · exact Filter.Eventually.of_forall (fun _ h ↦ (lt h).elim)
    exact (eventually_all.mpr (fun j : Fin n ↦ eventually_all.mpr (pair j))).mono
      (fun _ h j k lt ↦ h j k lt)
  have loc : IsLocalMax (fun s ↦ logF (y s)) 0 := by
    filter_upwards [nearby] with s order
    have e : y 0 = x := _root_.funext ini
    rw [e, ← log_eq order, ← log_eq hx]; exact Real.log_le_log (f_pos order) (best _ order.monotone)
  have norms := HasDerivAt.fun_sum (u := (univ : Finset (Fin n))) (fun j _ ↦ (der j).pow 2)
  have term (j k : Fin n) : HasDerivAt (fun s ↦ if j < k then log (y s k - y s j) else 0)
      (if j < k then (d k - d j) / (x k - x j) else 0) 0 := by
    by_cases lt : j < k
    · simp only [lt, ite_true]; simpa only [Pi.sub_apply, ini] using ((der k).sub (der j)).log
        (show y 0 k - y 0 j ≠ 0 by rw [ini, ini]; exact sub_ne_zero.mpr (hx lt).ne')
    · simp only [lt, ite_false]; exact hasDerivAt_const _ _
  have gaps := HasDerivAt.fun_sum (u := (univ : Finset (Fin n))) (fun j _ ↦
    HasDerivAt.fun_sum (u := (univ : Finset (Fin n))) (fun k _ ↦ term j k))
  have h := ((norms.neg.div_const 2).add (gaps.const_mul 2)).deriv
  change deriv (fun s ↦ logF (y s)) 0 = _ at h
  rw [loc.deriv_eq_zero] at h
  simp only [ini, d, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_ite, mul_one, mul_zero,
    sum_ite_eq', mem_univ, ite_true, collect] at h
  linarith

private def op (p : ℝ[X]) := X * p.derivative - p.derivative.derivative

private lemma coeff_op (p : ℝ[X]) (j : ℕ) : (op p).coeff j =
    j * p.coeff j - ((j : ℝ) + 1) * (j + 2) * p.coeff (j + 2) := by
  rw [op, coeff_sub, coeff_derivative, coeff_derivative]; cases j with
  | zero => simp; ring
  | succ j => rw [coeff_X_mul, coeff_derivative]; push_cast; ring

private lemma root_ode {n : ℕ} (x : Fin n → ℝ) (hx : StrictMono x)
    (crit : ∀ i, 2 * ∑ j, 1 / (x i - x j) = x i) : op (P x) = C (n : ℝ) * P x := by
  classical
  let p := P x
  have pd : p.natDegree = n := by simp [p, P]
  apply sub_eq_zero.mp; apply eq_zero_of_degree_lt_of_eval_index_eq_zero univ hx.injective.injOn
  · simp only [card_univ, Fintype.card_fin]; apply (degree_lt_iff_coeff_zero _ _).mpr
    intro j hj; rw [coeff_sub, coeff_op, coeff_C_mul,
      coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < j + 2)]
    rcases eq_or_lt_of_le hj with rfl | h
    · ring
    · rw [coeff_eq_zero_of_natDegree_lt (show (P x).natDegree < j from pd.trans_lt h)]; ring
  · intro i _
    let s := (univ : Finset (Fin n)).erase i; let q := ∏ j ∈ s, (X - C (x j))
    have fac : p = (X - C (x i)) * q := (mul_prod_erase univ _ (mem_univ i)).symm
    have qv : q.eval (x i) = ∏ j ∈ s, (x i - x j) := by simp [q, eval_prod]
    have dlog : q.derivative.eval (x i) = (∑ j ∈ s, 1 / (x i - x j)) * q.eval (x i) := by
      rw [show q.derivative = _ from derivative_prod_finset, eval_finsetSum, sum_mul]
      apply sum_congr rfl; intro j hj
      have nz : x i - x j ≠ 0 := sub_ne_zero.mpr (hx.injective.ne (mem_erase.mp hj).1.symm)
      simp only [eval_prod, eval_sub, eval_X, eval_C, derivative_X_sub_C, mul_one]
      rw [qv, ← mul_prod_erase s (fun k ↦ x i - x k) hj]; field_simp
    have sum : (∑ j ∈ s, 1 / (x i - x j)) = ∑ j, 1 / (x i - x j) := by
      rw [← add_sum_erase univ _ (mem_univ i)]; simp [s]
    rw [sum] at dlog
    have dp : p.derivative = q + (X - C (x i)) * q.derivative := by rw [fac, derivative_mul]; simp
    have dp₂ : p.derivative.derivative.eval (x i) = 2 * q.derivative.eval (x i) := by
      rw [dp, derivative_add, derivative_mul]; simp; ring
    change ((op p - C (n : ℝ) * p).eval (x i)) = 0
    rw [op, eval_sub, eval_sub, eval_mul, eval_X, dp₂, dp, eval_add, eval_mul, eval_sub,
      eval_X, eval_C, sub_self, zero_mul, add_zero, eval_mul, eval_C, fac, eval_mul, eval_sub,
      eval_X, eval_C, sub_self, zero_mul, mul_zero, sub_zero]
    rw [dlog]; linear_combination -(q.eval (x i)) * (crit i)

private lemma hermite_ode (n : ℕ) : op (H n) = C (n : ℝ) * H n := by
  induction n with
  | zero => simp [H, op]
  | succ n ih =>
    have next : H (n + 1) = X * H n - (H n).derivative := by simp [H, hermite_succ, derivative_map]
    have lower : (H (n + 1)).derivative = C ((n + 1 : ℕ) : ℝ) * H n := by
      rw [next, derivative_sub, derivative_mul, derivative_X, one_mul, Nat.cast_succ, map_add,
        map_one]
      dsimp [op] at ih; linear_combination ih
    rw [op, lower, derivative_C_mul, next]; push_cast; ring

private lemma identify {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) (hx : StrictMono x)
    (best : ∀ y : Fin n → ℝ, Monotone y → F y ≤ F x) : P x = H n := by
  have pde := root_ode x hx (equilibrium x hx best)
  let q := P x - H n
  have ode : op q = C (n : ℝ) * q := by
    change op (P x - H n) = _; rw [show op (P x - H n) = op (P x) - op (H n) by
      simp only [op, derivative_sub]; ring, pde, hermite_ode]; dsimp [q]; ring
  have d : q.natDegree < n := by
    apply IsMonicOfDegree.natDegree_sub_lt hn.ne'
    · exact ⟨by simp [P], monic_prod_X_sub_C ..⟩
    · refine ⟨?_, (hermite_monic n).map _⟩
      rw [H, natDegree_map_eq_of_injective (Int.castRingHom ℝ).injective_int, natDegree_hermite]
  apply sub_eq_zero.mp; change q = 0; by_contra nz
  have top := congrArg (fun f : ℝ[X] ↦ f.coeff q.natDegree) ode
  rw [coeff_op, coeff_C_mul,
    coeff_eq_zero_of_natDegree_lt (by omega : q.natDegree < q.natDegree + 2),
    mul_zero, sub_zero, coeff_natDegree] at top
  exact d.ne (by exact_mod_cast mul_right_cancel₀ (leadingCoeff_ne_zero.mpr nz) top)

private lemma same {n : ℕ} {x y : Fin n → ℝ} (hx : StrictMono x) (hy : StrictMono y)
    (eq : P x = P y) : x = y := by
  apply hx.eq_of_range_eq hy; ext z
  have roots (v : Fin n → ℝ) : (P v).eval z = 0 ↔ z ∈ Set.range v := by
    simp only [P, eval_prod, eval_sub, eval_X, eval_C, prod_eq_zero_iff, mem_univ, true_and,
      sub_eq_zero, Set.mem_range]
    exact exists_congr (fun _ ↦ eq_comm)
  rw [← roots x, ← roots y, eq]

end HermiteFekete
open HermiteFekete in
/-- **Gaussian weighted Fekete points and Hermite zeros.** For $n\ge1$, the zeros
$h_1<\cdots<h_n$ of the monic probabilists' Hermite polynomial $\mathrm{He}_n$ are real and
simple. Among strictly increasing real tuples $x$, they are the unique maximizer of
$\exp(-\frac12\sum_i x_i^2)\prod_{i<j}(x_j-x_i)^2$.

Source: Á. P. Horváth, *The energy function with respect to the zeros of the exceptional Hermite
polynomials*, Acta Mathematica Scientia 37 (2017), 1483–1496,
[DOI](https://doi.org/10.1016/S0252-9602(17)30086-3), read in
[arXiv:1601.06138v1](https://arxiv.org/pdf/1601.06138v1), §1, p. 2. Horváth mentions Stieltjes
and Hilbert for the unweighted product and Schur [24] for classical extremal results. For the
weighted product with $w(u)=e^{-u^2}$, Horváth identifies the maximizing set as the Hermite zeros,
referring to [13] and its references. The ordered form in the normalization $x=\sqrt2\,u$, with
real simple zeros, is derived here. -/
theorem hermite_gaussian_fekete (n : ℕ) (hn : 0 < n) :
    let F := fun (x : Fin n → ℝ) ↦ exp (-(∑ i, x i ^ 2) / 2) *
      ∏ i, ∏ j, if i < j then (x j - x i) ^ 2 else 1
    ∃ h : Fin n → ℝ, StrictMono h ∧ (∏ i, (X - C (h i))) = (hermite n).map (Int.castRingHom ℝ) ∧
      ∀ x : Fin n → ℝ, StrictMono x → F x ≤ F h ∧ (F x = F h ↔ x = h) := by
  obtain ⟨h, mh, best⟩ := exists_maximum hn
  have he := identify hn h mh best
  refine ⟨h, mh, he, fun x mx ↦ ⟨best x mx.monotone, ?_⟩⟩
  change F x = F h ↔ x = h
  refine ⟨fun eq ↦ ?_, fun e ↦ e ▸ rfl⟩
  have he' := identify hn x mx (fun z mz ↦ (best z mz).trans eq.ge)
  exact same mx mh (he'.trans he.symm)

end Polynomial
