/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Waring rank of a binary monomial -/

public section
namespace MvPolynomial
namespace BinaryWaring
open Finset
private abbrev P := MvPolynomial (Fin 2) ℂ
private abbrev rep (a b r : ℕ) := ∃ u v : Fin r → ℂ,
  (X 0 : P) ^ a * X 1 ^ b = ∑ i, (C (u i) * X 0 + C (v i) * X 1) ^ (a + b)

private lemma swap_rep {a b r : ℕ} (h : rep a b r) : rep b a r := by
  obtain ⟨u, v, e⟩ := h; refine ⟨v, u, ?_⟩
  have e' := congrArg (aeval (![X 1, X 0] : Fin 2 → P)) e
  simpa [map_sum, MvPolynomial.algebraMap_eq, add_comm, mul_comm] using e'

-- Binomial coefficients times the power sums in a decomposition are the coefficients
-- of its binary form (after evaluation in any commutative complex algebra).
private lemma expansion {R : Type*} [CommRing R] (c : ℂ →+* R) (x y : R) (d r : ℕ)
    (u v : Fin r → ℂ) :
    (∑ i, (c (u i) * x + c (v i) * y) ^ d) = ∑ j ∈ range (d + 1),
      c ((d.choose j : ℂ) * ∑ i, u i ^ j * v i ^ (d - j)) * x ^ j * y ^ (d - j) := by
  simp_rw [add_pow]; rw [sum_comm]; apply sum_congr rfl; intro j _
  rw [map_mul, map_sum, mul_sum, sum_mul, sum_mul]; apply sum_congr rfl; intro i _
  simp only [mul_pow, map_mul, map_pow, map_natCast]; ring

private lemma moments {a b r : ℕ} {u v : Fin r → ℂ}
    (e : (X 0 : P) ^ a * X 1 ^ b = ∑ i, (C (u i) * X 0 + C (v i) * X 1) ^ (a + b))
    (j : ℕ) (hj : j ≤ a + b) :
    (↑((a + b).choose j) : ℂ) * (∑ i, u i ^ j * v i ^ (a + b - j)) = if j = a then 1 else 0 := by
  let φ : P →ₐ[ℂ] Polynomial ℂ := aeval (![Polynomial.X, 1] : Fin 2 → Polynomial ℂ)
  have poly : (Polynomial.X : Polynomial ℂ) ^ a =
      ∑ i, (Polynomial.C (u i) * Polynomial.X + Polynomial.C (v i) * 1) ^ (a + b) := by
    simpa [φ, Polynomial.algebraMap_eq, map_sum] using congrArg φ e
  rw [expansion] at poly
  have coeff := congrArg (fun p : Polynomial ℂ ↦ p.coeff j) poly.symm
  simp only [one_pow, mul_one, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow,
    Polynomial.coeff_X_pow] at coeff
  simpa [mem_range.mpr (Nat.lt_succ_of_le hj), eq_comm] using coeff

-- Consecutive homogeneous moments m₀,…,m_b of at most b terms whose first coordinate
-- is nonzero cannot equal (z,0,…,0) with z nonzero. No distinctness assumption is needed.
private lemma eliminate {ι : Type*} (u v : ι → ℂ) (s : Finset ι) :
    ∀ (b : ℕ) (w : ι → ℂ) (z : ℂ), s.card ≤ b → (∀ i ∈ s, u i ≠ 0) →
      (∀ j ≤ b, ∑ i ∈ s, w i * u i ^ j * v i ^ (b - j) = if j = 0 then z else 0) → z = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => intro b w z _ _ eq; simpa using (eq 0 (Nat.zero_le _)).symm
  | @insert p s hp ih =>
    intro b w z card nz eq
    cases b with
    | zero => simp [hp] at card
    | succ b =>
      let w' (i : ι) := w i * (u p * v i - v p * u i)
      have relation (j : ℕ) (hj : j ≤ b) :
          (∑ i ∈ s, w' i * u i ^ j * v i ^ (b - j)) = if j = 0 then u p * z else 0 := by
        have e0 := eq j (by omega); have e1 := eq (j + 1) (by omega)
        have powv (i : ι) : v i ^ (b + 1 - j) = v i * v i ^ (b - j) := by
          rw [show b + 1 - j = (b - j) + 1 by omega, pow_succ']
        simp only [sum_insert hp, Nat.add_sub_add_right, pow_succ' (u _), Nat.add_one_ne_zero,
          ite_false] at e1
        simp only [sum_insert hp, powv] at e0
        calc _ = u p * (∑ i ∈ s, w i * u i ^ j * (v i * v i ^ (b - j))) -
                v p * (∑ i ∈ s, w i * (u i * u i ^ j) * v i ^ (b - j)) := by
                  rw [mul_sum, mul_sum, ← sum_sub_distrib]; apply sum_congr rfl; intro i _
                  dsimp [w']; ring
             _ = _ := by split_ifs at * <;> linear_combination u p * e0 - v p * e1
      have zero := ih b w' (u p * z) (by simpa [hp] using card)
        (fun i hi ↦ nz i (mem_insert_of_mem hi)) relation
      exact (mul_eq_zero.mp zero).resolve_left (nz p (mem_insert_self ..))

private lemma lower {a b r : ℕ} (ha : 0 < a) (h : rep a b r) : b < r := by
  classical
  by_contra! le; obtain ⟨u, v, e⟩ := h
  let s := univ.filter fun i ↦ u i ≠ 0
  let z : ℂ := (↑((a + b).choose a) : ℂ)⁻¹
  have choose_pos (j : ℕ) (hj : j ≤ a + b) : (↑((a + b).choose j) : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos hj).ne'
  have relation (j : ℕ) (hj : j ≤ b) :
      (∑ i ∈ s, u i ^ a * u i ^ j * v i ^ (b - j)) = if j = 0 then z else 0 := by
    have id : (∑ i ∈ s, u i ^ a * u i ^ j * v i ^ (b - j)) =
        ∑ i, u i ^ (a + j) * v i ^ (b - j) := by
      rw [Finset.sum_filter]; apply sum_congr rfl; intro i _
      by_cases h : u i = 0
      · simp [h, zero_pow (by omega : a + j ≠ 0)]
      · simp [h, pow_add]
    rw [id]; have eq := moments e (a + j) (by omega)
    rw [Nat.add_sub_add_left] at eq
    rcases Nat.eq_zero_or_pos j with rfl | jp
    · simp only [Nat.add_zero, Nat.sub_zero, ite_true] at eq ⊢
      exact eq_inv_of_mul_eq_one_left ((mul_comm _ _).trans eq)
    · have ne : a + j ≠ a := by omega
      simp only [ite_eq_right ne, ite_eq_right jp.ne'] at eq ⊢
      exact (mul_eq_zero.mp eq).resolve_left (choose_pos _ (by omega))
  have e0 := eliminate u v s b (fun i ↦ u i ^ a) z
    (le_trans (Finset.card_le_univ s) (by simpa using le))
    (fun i hi ↦ (mem_filter.mp hi).2) relation
  exact (inv_ne_zero (choose_pos a (by omega))) e0

private lemma upper {a b : ℕ} (ha : 0 < a) (ord : a ≤ b) : rep a b (b + 1) := by
  let N := b + 1
  let d := a + b
  let ζ := Complex.exp (2 * Real.pi * Complex.I / N)
  have prim : IsPrimitiveRoot ζ N := Complex.isPrimitiveRoot_exp N (by dsimp [N]; omega)
  have nn : (N : ℂ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by dsimp [N]; omega)
  have nz : (d.choose a : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (show a ≤ d by dsimp [d]; omega)).ne'
  let den : ℂ := (N : ℂ) * (d.choose a : ℂ)
  choose h root using fun i : Fin N ↦ IsAlgClosed.exists_pow_nat_eq
    (ζ ^ (i.val * (N - a)) / den) (show 0 < d by dsimp [d]; omega)
  refine ⟨fun i ↦ h i * ζ ^ i.val, h, ?_⟩
  rw [expansion]; change _ = ∑ j ∈ range (d + 1), C _ * _ * _
  have filtered (j : ℕ) (hj : j ≤ d) :
      (∑ i : Fin N, (h i * ζ ^ i.val) ^ j * h i ^ (d - j)) =
        (if j = a then (N : ℂ) else 0) / den := by
    have term (i : Fin N) : (h i * ζ ^ i.val) ^ j * h i ^ (d - j) =
        (ζ ^ (N - a + j)) ^ i.val / den := by
      rw [mul_pow, mul_right_comm, ← pow_add, Nat.add_sub_of_le hj, root, div_mul_eq_mul_div,
        ← pow_mul, ← pow_add, ← pow_mul]; congr 2; ring
    simp_rw [term]; rw [← Finset.sum_div]; congr 1
    by_cases ja : j = a
    · subst j; rw [Nat.sub_add_cancel (show a ≤ N by dsimp [N]; omega), prim.pow_eq_one]; simp
    · simp only [ite_eq_right ja]; let e := N - a + j
      have en : 0 < e := by dsimp [e, N]; omega
      have lt : e < 2 * N := by dsimp [e, N, d] at *; omega
      have notone : ζ ^ e ≠ 1 := by
        intro one; obtain ⟨k, hk⟩ := prim.dvd_of_pow_eq_one _ one
        have ge : k ≤ 1 := by
          by_contra! bad
          have ge' := Nat.mul_le_mul_left N (show 2 ≤ k by omega)
          omega
        rcases k with _ | k
        · simp at hk; omega
        · have k0 : k = 0 := by omega
          subst k; simp at hk; dsimp [e, N] at hk; omega
      have hn : (ζ ^ e) ^ N = 1 := by
        rw [← pow_mul, Nat.mul_comm, pow_mul, prim.pow_eq_one, one_pow]
      rw [Fin.sum_univ_eq_sum_range]
      apply (mul_eq_zero.mp ?_).resolve_right (sub_ne_zero.mpr notone)
      rw [geom_sum_mul, hn, sub_self]
  rw [sum_eq_single a]
  · have weight : (d.choose a : ℂ) * ((N : ℂ) / den) = 1 := by
      dsimp [den]; field_simp
    rw [filtered a (by dsimp [d]; omega), ite_eq_left rfl, weight, map_one, one_mul]
    rw [Nat.add_sub_cancel_left]
  · intro j mem ne; have hj := Nat.le_of_lt_succ (mem_range.mp mem)
    rw [filtered j hj, ite_eq_right ne]; simp
  · intro miss; exact (miss (mem_range.mpr (by dsimp [d]; omega))).elim

end BinaryWaring

open BinaryWaring in
/-- **The complex Waring rank of a binary monomial.** For positive integers $a,b$, the
least number of complex homogeneous linear forms whose $(a+b)$th powers sum to $x^ay^b$
is $\max(a,b)+1$. The sums are polynomial identities, with no separate scalar weights.

Source: E. Carlini, M. V. Catalisano and A. V. Geramita, *The solution to Waring's problem
for monomials*, 2011 preprint, read in [arXiv:1110.0745v1](https://arxiv.org/pdf/1110.0745v1),
§3.1, Corollary 3.3, p. 4, specialized to two variables over the complex numbers; §1, p. 1,
for the unweighted sum-of-powers convention. -/
theorem isLeast_waring_binary_monomial (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    IsLeast {r : ℕ | ∃ u v : Fin r → ℂ,
      (X 0 : MvPolynomial (Fin 2) ℂ) ^ a * X 1 ^ b =
        ∑ i, (C (u i) * X 0 + C (v i) * X 1) ^ (a + b)} (max a b + 1) := by
  constructor
  · rcases le_total a b with h | h
    · rw [max_eq_right h]; exact upper ha h
    · rw [max_eq_left h]; exact swap_rep (upper hb h)
  · intro r h; have h1 := lower ha h; have h2 := lower hb (swap_rep h); omega

end MvPolynomial
