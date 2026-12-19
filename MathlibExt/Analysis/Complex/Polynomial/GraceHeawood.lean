/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.Polynomial.GaussLucas
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # A critical point near the midpoint of two zeros -/

public noncomputable section
namespace Polynomial
namespace GraceHeawood
open Finset ComplexConjugate
private abbrev P := ℂ[X]
private abbrev lin (x y : ℂ) : P := C x + C y * X
private abbrev Dual := P →ₗ[ℂ] ℂ

private lemma scalar (L : Dual) (s : ℂ) (p : P) : L (C s * p) = s * L p := by
  rw [← smul_eq_C_mul, map_smul, smul_eq_mul]

-- Integration from -1 to 1, defined algebraically on monomials: only its values on
-- derivatives are needed, so no analytic integration hypotheses enter the statement.
private def J : Dual := lsum fun j ↦ ((1 - (-1 : ℂ) ^ (j + 1)) / (j + 1)) • LinearMap.id

private lemma moment (c : ℂ) (j : ℕ) : J (monomial j c) =
    (1 - (-1 : ℂ) ^ (j + 1)) / (j + 1) * c := by
  simp [J, lsum, sum_monomial_index, smul_eq_mul]

private lemma primitive (f : P) : J f.derivative = f.eval 1 - f.eval (-1) := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg => simp only [map_add, eval_add, hf, hg]; ring
  | monomial k c =>
    cases k with
    | zero => simp
    | succ k =>
      rw [derivative_monomial_succ, moment, eval_monomial, eval_monomial, one_pow, mul_one]
      have hn : (k : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
      field_simp

-- The line polynomial t ↦ L((A+tB)^d) is used to specialize one polarization slot.
private def pencil (L : Dual) (A B : P) (d : ℕ) : P :=
  ∑ j ∈ range (d + 1), monomial j ((d.choose j : ℂ) * L (A ^ (d - j) * B ^ j))

private lemma pencil_eval (L : Dual) (A B : P) (d : ℕ) (t : ℂ) :
    (pencil L A B d).eval t = L ((A + C t * B) ^ d) := by
  rw [add_comm A, add_pow, map_sum]; simp only [pencil, eval_finsetSum, eval_monomial]
  apply sum_congr rfl; intro j _
  have e : (C t * B) ^ j * A ^ (d - j) * (d.choose j : P) =
      C ((d.choose j : ℂ) * t ^ j) * (A ^ (d - j) * B ^ j) := by
    rw [map_mul, map_pow, mul_pow, C_eq_natCast]; ring
  rw [e, scalar]; ring

private lemma pencil_coeff (L : Dual) (A B : P) (d j : ℕ) (hj : j ≤ d) :
    (pencil L A B d).coeff j = (d.choose j : ℂ) * L (A ^ (d - j) * B ^ j) := by
  simp only [pencil, finsetSum_coeff, coeff_monomial_apply]
  simp [mem_range.mpr (Nat.lt_succ_of_le hj)]

private abbrev stable (L : Dual) (d : ℕ) (R : ℝ) :=
  ∀ x y : ℂ, R * ‖y‖ < ‖x‖ → L ((lin x y) ^ d) ≠ 0

-- A root t of the pencil satisfies |x+tu| ≤ R|y+tv|. The constant and quadratic
-- terms of the squared-norm difference are strictly positive and nonnegative respectively,
-- so every root lies in a common open half-plane missing 0. Gauss–Lucas applies there.
private lemma specialize (L : Dual) (k : ℕ) (R : ℝ) (hr : 0 ≤ R)
    (good : stable L (k + 1) R) (x y u v : ℂ) (xy : R * ‖y‖ < ‖x‖) (uv : R * ‖v‖ < ‖u‖) :
    L ((lin x y) ^ k * lin u v) ≠ 0 := by
  let A := lin x y; let B := lin u v; let H := pencil L A B (k + 1)
  have top : H.coeff (k + 1) ≠ 0 := by simpa [H, pencil_coeff] using good u v uv
  have pos : 0 < H.natDegree := lt_of_lt_of_le (Nat.succ_pos k) (le_natDegree_of_ne_zero top)
  let K : ℂ := conj x * u - (R : ℂ) ^ 2 * conj y * v
  let half := {t : ℂ | (K * t).re < 0}
  have convex : Convex ℝ half := convex_halfSpace_lt
    (Complex.reCLM.toLinearMap.comp (Algebra.lmul ℝ ℂ K)).isLinear 0
  have inh : H.rootSet ℂ ⊆ half := by
    intro t ht
    have zero : H.eval t = 0 := by
      simpa only [coe_aeval_eq_eval] using (mem_rootSet.mp ht).2
    rw [show H.eval t = _ from pencil_eval L A B (k + 1) t] at zero
    have aff : A + C t * B = lin (x + t * u) (y + t * v) := by
      simp [A, B, lin, map_add, map_mul]; ring
    rw [aff] at zero
    have le : ‖x + t * u‖ ≤ R * ‖y + t * v‖ := le_of_not_gt fun lt ↦ good _ _ lt zero
    have sqle := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hr (norm_nonneg _))).mpr le
    have hxy := (sq_lt_sq₀ (mul_nonneg hr (norm_nonneg _)) (norm_nonneg _)).mpr xy
    have huv := (sq_lt_sq₀ (mul_nonneg hr (norm_nonneg _)) (norm_nonneg _)).mpr uv
    have id : ‖x + t * u‖ ^ 2 - (R * ‖y + t * v‖) ^ 2 =
        (‖x‖ ^ 2 - (R * ‖y‖) ^ 2) + 2 * (K * t).re + ‖t‖ ^ 2 * (‖u‖ ^ 2 - (R * ‖v‖) ^ 2) := by
      simp only [K, mul_pow, Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
        Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.conj_re,
        Complex.conj_im, ← Complex.ofReal_pow, Complex.ofReal_re, Complex.ofReal_im]; ring
    change (K * t).re < 0; linarith [mul_nonneg (sq_nonneg ‖t‖) (sub_nonneg.mpr huv.le)]
  intro vanished
  have dz : H.derivative.eval 0 = 0 := by
    rw [← coeff_zero_eq_eval_zero, coeff_derivative]
    rw [show H.coeff (0 + 1) = _ from pencil_coeff L A B (k + 1) 1 (by omega)]
    simp [A, B, vanished]
  have mem : (0 : ℂ) ∈ H.derivative.rootSet ℂ := by
    rw [mem_rootSet, coe_aeval_eq_eval]; exact ⟨by simpa using pos.ne', dz⟩
  have h0 := (convexHull_min inh convex) (rootSet_derivative_subset_convexHull_rootSet
    (natDegree_pos_iff_degree_pos.mp pos) mem)
  simp [half] at h0

private lemma product_nonzero (L : Dual) (R : ℝ) (hr : 0 ≤ R) (s : Multiset ℂ) (c h : ℂ)
    (good : stable L s.card R) (outside : ∀ r ∈ s, R * ‖h‖ < ‖c - r‖) :
    L ((s.map fun r ↦ lin (c - r) h).prod) ≠ 0 := by
  induction s using Multiset.induction_on generalizing L with
  | empty => simpa using good 1 0 (by simp)
  | cons r s ih =>
    let B := lin (c - r) h
    let L' : Dual := L.comp (Algebra.lmul ℂ P B)
    have g : stable L' s.card R := by
      intro x y xy; change L (B * lin x y ^ s.card) ≠ 0; rw [mul_comm]
      exact specialize L s.card R hr (by simpa using good) x y (c - r) h xy
        (outside r (Multiset.mem_cons_self ..))
    rw [Multiset.map_cons, Multiset.prod_cons]
    exact ih L' g (fun z hz ↦ outside z (Multiset.mem_cons_of_mem hz))

private lemma angle_bounds (d : ℕ) (hd : 2 ≤ d) :
    0 < Real.pi / d ∧ Real.pi / d ≤ Real.pi / 2 := by
  have two : (2 : ℝ) ≤ d := by exact_mod_cast hd
  exact ⟨div_pos Real.pi_pos (by linarith),
    div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) two⟩

-- The ratio (ζ+1)/(ζ-1) is largest in modulus at a nontrivial root of unity nearest 1.
private lemma chord (d : ℕ) (hd : 2 ≤ d) (ζ : ℂ) (power : ζ ^ d = 1) (ne : ζ ≠ 1) :
    ‖ζ + 1‖ ≤ Real.cot (Real.pi / d) * ‖ζ - 1‖ := by
  let γ := Real.pi / d
  obtain ⟨gp, gu⟩ := angle_bounds d hd
  change 0 < γ at gp; change γ ≤ Real.pi / 2 at gu
  have sp : 0 < Real.sin γ := Real.sin_pos_of_pos_of_lt_pi gp (by linarith [Real.pi_pos])
  have cp : 0 ≤ Real.cos γ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], gu⟩
  let : NeZero d := ⟨by omega⟩
  obtain ⟨k, kd, eq⟩ := (Complex.isPrimitiveRoot_exp d (by omega)).eq_pow_of_pow_eq_one power
  have kp : 0 < k := by
    by_contra! bad
    have hk : k = 0 := by omega
    exact ne (by simpa only [hk, pow_zero] using eq.symm)
  let θ := Real.pi * k / d
  have dp : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have θlo : γ ≤ θ := by
    dsimp [γ, θ]; apply div_le_div_of_nonneg_right _ dp.le
    simpa using mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ k by exact_mod_cast kp) Real.pi_pos.le
  have θhi : θ ≤ Real.pi - γ := by
    dsimp [θ, γ]; rw [le_sub_iff_add_le, ← add_div, div_le_iff₀ dp, ← mul_add_one]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast kd : (k : ℝ) + 1 ≤ d) Real.pi_pos.le
  have sinle : Real.sin γ ≤ Real.sin θ := by
    by_cases small : θ ≤ Real.pi / 2
    · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) small θlo
    · rw [← Real.sin_pi_sub θ]
      apply Real.sin_le_sin_of_le_of_le_pi_div_two <;> linarith [Real.pi_pos]
  have e : Complex.exp (Complex.I * ((2 * θ : ℝ) : ℂ)) = ζ := by
    rw [← eq, ← Complex.exp_nat_mul]; congr 1; dsimp [θ]; push_cast; ring
  have un : ‖ζ‖ = 1 := by rw [← e, Complex.norm_exp_I_mul_ofReal]
  have ch := Complex.norm_exp_I_mul_ofReal_sub_one (2 * θ)
  rw [e, show 2 * θ / 2 = θ by ring, Real.norm_eq_abs, abs_of_nonneg (by linarith)] at ch
  have lower : 2 * Real.sin γ ≤ ‖ζ - 1‖ := by linarith
  have par := parallelogram_law_with_norm ℝ ζ (1 : ℂ)
  rw [un, norm_one] at par
  have upper : ‖ζ + 1‖ ≤ 2 * Real.cos γ := by
    apply (sq_le_sq₀ (norm_nonneg _) (by linarith)).mp
    nlinarith [Real.sin_sq_add_cos_sq γ, (sq_le_sq₀ (by linarith : 0 ≤ 2 * Real.sin γ)
      (norm_nonneg _)).mpr lower]
  change _ ≤ Real.cot γ * _; rw [Real.cot_eq_cos_div_sin]
  apply le_trans upper
  calc 2 * Real.cos γ = (Real.cos γ / Real.sin γ) * (2 * Real.sin γ) := by field_simp
       _ ≤ _ := mul_le_mul_of_nonneg_left lower (div_nonneg cp sp.le)

private lemma initial (k : ℕ) (hk : 1 ≤ k) : stable J k (Real.cot (Real.pi / (k + 1))) := by
  intro x y xy vanish
  by_cases yz : y = 0
  · subst y; have xn : x ≠ 0 := by intro e; simp [e] at xy
    have j1 : J 1 = 2 := by have eq := moment 1 0; norm_num at eq; exact eq
    have eq : J ((lin x 0) ^ k) = x ^ k * J 1 := by
      simp only [lin, map_zero, zero_mul, add_zero, ← map_pow]; simpa using scalar J (x ^ k) 1
    exact (mul_ne_zero (pow_ne_zero _ xn) (by rw [j1]; norm_num)) (eq.symm.trans vanish)
  have der := primitive ((lin x y) ^ (k + 1))
  have diff : derivative ((lin x y) ^ (k + 1)) = C (((k + 1 : ℕ) : ℂ) * y) * (lin x y) ^ k := by
    rw [derivative_pow_succ, show derivative (lin x y) = C y by simp [lin], map_mul]
    push_cast; ring
  rw [diff, scalar, vanish, mul_zero] at der
  have equal : (x + y) ^ (k + 1) = (x - y) ^ (k + 1) := by
    simpa [lin, sub_eq_add_neg] using sub_eq_zero.mp der.symm
  have den : x - y ≠ 0 := by
    intro z; have h := sub_eq_zero.mp z; rw [h, sub_self, zero_pow (Nat.succ_ne_zero k)] at equal
    have dbl : y + y ≠ 0 := by rw [← two_mul]; exact mul_ne_zero (by norm_num) yz
    exact (pow_ne_zero _ dbl) equal
  let ζ := (x + y) / (x - y)
  have power : ζ ^ (k + 1) = 1 := by dsimp [ζ]; rw [div_pow, equal, div_self (pow_ne_zero _ den)]
  have ne : ζ ≠ 1 := by intro h; have e := (div_eq_iff den).mp h; apply yz; linear_combination e / 2
  have rel : x * (ζ - 1) = y * (ζ + 1) := by
    have e := div_mul_cancel₀ (x + y) den; dsimp [ζ]; linear_combination e
  have est := chord (k + 1) (by omega) ζ power ne
  have nrel := congrArg norm rel; rw [norm_mul, norm_mul] at nrel
  have factor : 0 < ‖ζ - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr ne)
  have imposs := mul_lt_mul_of_pos_right xy factor
  change Real.cot (Real.pi / ((k : ℝ) + 1)) * ‖y‖ < ‖x‖ at xy
  push_cast at est; nlinarith [mul_le_mul_of_nonneg_left est (norm_nonneg y)]

end GraceHeawood

open GraceHeawood in
/-- **Grace–Heawood's two-zero theorem.** For distinct zeros $a,b$ of a complex polynomial
$p$ of degree $n\ge2$, its derivative has a zero in the closed disk with center $(a+b)/2$
and radius $|a-b|\cot(\pi/n)/2$. Other zeros need not be simple. At $n=2$ the disk is the
midpoint itself.

Source: F. A. Fneish, *On Sendov's Conjecture*, M.S. thesis, American University of Beirut
(2025), [thesis](https://scholarworks.aub.edu.lb/items/4deb37f2-6d85-43ea-afd6-235ce2b1e6ce),
§3.2, Theorem 3.2.1, p. 19, with the proof on pp. 19–21. Fneish states the result as the
Grace–Heawood theorem; the original works were not consulted. -/
theorem grace_heawood (p : ℂ[X]) (a b : ℂ) (deg : 2 ≤ p.natDegree) (ha : p.IsRoot a)
    (hb : p.IsRoot b) (ne : a ≠ b) : ∃ w ∈ p.derivative.roots,
      ‖w - (a + b) / 2‖ ≤ ‖a - b‖ / 2 * Real.cot (Real.pi / p.natDegree) := by
  classical
  by_contra! outside
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (show p.natDegree ≠ 0 by omega)
  let c := (a + b) / 2; let h := (b - a) / 2; let R := Real.cot (Real.pi / p.natDegree)
  let s := p.derivative.roots
  have sc : s.card = k := by
    change p.derivative.roots.card = k
    rw [← (IsAlgClosed.splits p.derivative).natDegree_eq_card_roots, natDegree_derivative, hk]
    omega
  have hp : 0 < Real.pi / p.natDegree := (angle_bounds _ deg).1
  have hu := (angle_bounds _ deg).2
  have rpos : 0 ≤ R := by
    dsimp only [R]; rw [Real.cot_eq_cos_div_sin]
    exact div_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hu⟩)
      (Real.sin_pos_of_pos_of_lt_pi hp (by linarith [Real.pi_pos])).le
  have hn : h ≠ 0 := div_ne_zero (sub_ne_zero.mpr ne.symm) (by norm_num)
  have normh : ‖h‖ = ‖a - b‖ / 2 := by simp [h, norm_sub_rev b a]
  have good : stable J s.card R := by
    rw [sc]; dsimp [R]; rw [hk]; push_cast; exact initial k (by omega)
  have nz := product_nonzero J R rpos s c h good
    (fun r hr ↦ by rw [normh, mul_comm R, norm_sub_rev c r]; exact outside r hr)
  let g := lin c h
  have zero := primitive (p.comp g)
  have gp : g.eval 1 = b := by simp [g, lin, c, h]; ring
  have gm : g.eval (-1) = a := by simp [g, lin, c, h]; ring
  rw [eval_comp, eval_comp, gp, gm, hb.eq_zero, ha.eq_zero, sub_self, derivative_comp,
    show g.derivative = C h by simp [g, lin], scalar] at zero
  have eq : p.derivative.comp g = C p.derivative.leadingCoeff *
      (s.map fun r ↦ lin (c - r) h).prod := by
    conv_lhs => rw [(IsAlgClosed.splits p.derivative).eq_prod_roots]
    rw [mul_comp, C_comp, multiset_prod_comp, Multiset.map_map]; congr 1
    apply congrArg Multiset.prod; apply Multiset.map_congr rfl; intro r _
    simp [g, lin, sub_comp, X_comp, C_comp, map_sub]; ring
  have nd : p.derivative.leadingCoeff ≠ 0 :=
    leadingCoeff_ne_zero.mpr (derivative_ne_zero.mpr (by omega))
  rw [eq, scalar] at zero; exact (mul_ne_zero hn (mul_ne_zero nd nz)) zero

end Polynomial
