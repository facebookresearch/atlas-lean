/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Derivative
import MathlibExt.LinearAlgebra.Matrix.Factorizations.Schur
import MathlibExt.LinearAlgebra.Matrix.DeterminantLemma
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-!
# Schoenberg's second-moment bound for the critical points of a polynomial

Compress the diagonal matrix of the roots to the orthogonal complement of the constant vector.
Keeping the complementary zero eigenvalue avoids choosing coordinates on the hyperplane. A
rank-one determinant update identifies the characteristic polynomial, including repeated roots.
Schur triangularization then bounds the second moment by the squared Frobenius norm.
-/

@[expose] public section

open Matrix Finset
open scoped ComplexConjugate

namespace Polynomial
namespace Schoenberg

private abbrev Sq (n : ℕ) := Matrix (Fin n) (Fin n) ℂ
private noncomputable def average (n : ℕ) : Sq n := of fun _ _ ↦ (n : ℂ)⁻¹
private noncomputable def center (n : ℕ) : Sq n := 1 - average n
private noncomputable def compression {n : ℕ} (a : Fin n → ℂ) := center n * diagonal a * center n
private noncomputable def poly {n : ℕ} (a : Fin n → ℂ) := ∏ i, (X - C (a i))

private lemma idem {n : ℕ} (hn : 0 < n) : center n * center n = center n := by
  have hh : average n * average n = average n := by
    ext i j
    simp [average, Matrix.mul_apply, nsmul_eq_mul, show (n : ℂ) ≠ 0 by exact_mod_cast hn.ne']
  simp only [center, Matrix.mul_sub, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_one, hh]
  abel

private lemma herm (n : ℕ) : (center n)ᴴ = center n := by
  simp only [center, conjTranspose_sub, conjTranspose_one]
  congr 1
  ext i j
  simp [average, conjTranspose_apply]

-- Cyclically moving the first projection replaces the double compression by a rank-one
-- perturbation of the diagonal. The adjugate contributes the products with one factor omitted.
private lemma characteristic {n : ℕ} (hn : 0 < n) (a : Fin n → ℂ) :
    (compression a).charpoly = X * C ((n : ℂ)⁻¹) * (poly a).derivative := by
  let d := fun i ↦ X - C (a i)
  let w := fun i ↦ ∏ j ∈ univ.erase i, d j
  let u := fun i ↦ C ((n : ℂ)⁻¹ * a i)
  have hch : charmatrix (diagonal a * center n) = diagonal d + vecMulVec u (fun _ ↦ 1) := by
    apply Matrix.ext
    intro i j
    by_cases hij : i = j
    · subst j
      simp [charmatrix_apply_eq, center, average, diagonal_mul, Matrix.sub_apply, d, u, vecMulVec]
      ring
    · simp [charmatrix_apply_ne _ _ _ hij, center, average, diagonal_mul, Matrix.sub_apply,
        Matrix.one_apply_ne hij, diagonal_apply_ne _ hij, d, u, vecMulVec]
      ring
  have hder : (poly a).derivative = ∑ i, w i := by
    rw [poly, derivative_prod_finset]
    simp [w, d]
  have hd : C ((n : ℂ)⁻¹) * (n : ℂ[X]) = 1 := by
    rw [← C_eq_natCast, ← map_mul, inv_mul_cancel₀ (by exact_mod_cast hn.ne'), map_one]
  have term (i : Fin n) : poly a + u i * (n : ℂ[X]) * w i = X * w i := by
    have h := mul_prod_erase univ d (mem_univ i)
    change d i * w i = poly a at h
    rw [← h]
    dsimp only [d, u]
    rw [map_mul]
    linear_combination C (a i) * w i * hd
  have hsum : (∑ i, (poly a + u i * (n : ℂ[X]) * w i)) = ∑ i, X * w i :=
    sum_congr rfl fun i _ ↦ term i
  simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← Finset.mul_sum] at hsum
  have hk : (compression a).charpoly = (diagonal a * center n).charpoly := by
    unfold compression
    rw [Matrix.mul_assoc, charpoly_mul_comm]
    simp only [Matrix.mul_assoc, idem hn]
  rw [hk, charpoly, hch, det_add_vecMulVec, det_diagonal, adjugate_diagonal, hder]
  simp only [dotProduct, mulVec_diagonal, one_mul]
  change poly a + (∑ i, w i * u i) = _
  calc poly a + (∑ i, w i * u i) =
          C ((n : ℂ)⁻¹) * ((n : ℂ[X]) * poly a + ∑ i, u i * (n : ℂ[X]) * w i) := by
            rw [mul_add, ← mul_assoc, hd, one_mul, Finset.mul_sum]
            congr 1
            apply sum_congr rfl
            intro i _
            linear_combination -(u i * w i) * hd
       _ = _ := by rw [hsum]; ring

private lemma schur_bound {n : ℕ} (M : Sq n) :
    (M.charpoly.roots.map (fun z ↦ ‖z‖ ^ 2)).sum ≤ (M * Mᴴ).trace.re := by
  obtain ⟨U, T, ht, hM⟩ := M.exists_unitaryGroup_isUpperTriangular
  have hu : U.valᴴ * U.val = 1 := mem_unitaryGroup_iff'.mp U.2
  change M = U.val * T * U.valᴴ at hM
  have hpoly : M.charpoly = T.charpoly := by
    rw [hM, charpoly_mul_comm, ← Matrix.mul_assoc, hu, one_mul]
  have htrace : (M * Mᴴ).trace = (T * Tᴴ).trace := by
    rw [hM, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose]
    rw [show (U.val * T * U.valᴴ) * (U.val * (Tᴴ * U.valᴴ)) =
      U.val * (T * (U.valᴴ * U.val) * Tᴴ) * U.valᴴ by simp only [Matrix.mul_assoc],
      hu, mul_one, trace_mul_cycle, hu, one_mul]
  have hroots : T.charpoly.roots = univ.val.map (fun i ↦ T i i) := by
    rw [T.charpoly_of_isUpperTriangular ht,
      roots_prod _ _ (by simp [prod_ne_zero_iff, X_sub_C_ne_zero])]
    simp
  rw [hpoly, htrace, hroots, Multiset.map_map]
  change (∑ i, ‖T i i‖ ^ 2) ≤ _
  have ht' : (T * Tᴴ).trace = ((∑ i, ∑ j, ‖T i j‖ ^ 2 : ℝ) : ℂ) := by
    simp [trace, Matrix.diag, Matrix.mul_apply, conjTranspose_apply, Complex.mul_conj',
      Complex.ofReal_sum]
  rw [ht', Complex.ofReal_re]
  exact sum_le_sum fun i _ ↦
    single_le_sum (fun j _ ↦ sq_nonneg (‖T i j‖)) (mem_univ i)

-- The squared entries of the centering projection give one diagonal contribution and
-- a constant contribution from every pair of roots; the latter is the centroid term.
private lemma energy {n : ℕ} (hn : 0 < n) (a : Fin n → ℂ) :
    (compression a * (compression a)ᴴ).trace.re =
      ((n : ℝ) - 2) / n * (∑ i, ‖a i‖ ^ 2) + ‖(∑ i, a i) / (n : ℂ)‖ ^ 2 := by
  let r : ℂ := (n : ℂ)⁻¹
  let D := diagonal a
  have he : (compression a * (compression a)ᴴ).trace = (D * center n * Dᴴ * center n).trace := by
    dsimp only [compression]
    rw [conjTranspose_mul, conjTranspose_mul, herm]
    change ((center n * D * center n) * (center n * (Dᴴ * center n))).trace = _
    rw [show (center n * D * center n) * (center n * (Dᴴ * center n)) =
      center n * (D * (center n * center n) * Dᴴ) * center n by simp only [Matrix.mul_assoc],
      idem hn, trace_mul_cycle, idem hn, trace_mul_comm]
  let t := ∑ i, a i
  have hentry (i j : Fin n) : (D * center n * Dᴴ) i j * center n j i =
      (if i = j then (1 - 2 * r) * (a i * star (a i)) else 0) + r ^ 2 * a i * star (a j) := by
    dsimp only [D]
    rw [diagonal_conjTranspose, mul_diagonal, diagonal_mul]
    by_cases h : i = j
    · subst j; simp [center, average, r, Matrix.sub_apply]; ring
    · simp [center, average, r, Matrix.sub_apply, h, Ne.symm h]; ring
  have ht : (D * center n * Dᴴ * center n).trace =
      (1 - 2 * r) * (∑ i, a i * star (a i)) + (r * t) * star (r * t) := by
    change (∑ i, ∑ j, (D * center n * Dᴴ) i j * center n j i) = _
    simp only [hentry, sum_add_distrib, sum_ite_eq, mem_univ, ite_true, ← Finset.mul_sum,
      ← Finset.sum_mul, t, star_mul, star_sum]
    simp [r]
    ring
  have htr : (∑ i, a i * star (a i)) = ((∑ i, ‖a i‖ ^ 2 : ℝ) : ℂ) := by
    simp [Complex.mul_conj', Complex.ofReal_sum]
  rw [he, ht, htr]
  change (((1 - 2 * r) * _ + (r * t) * conj (r * t) : ℂ).re) = _
  rw [Complex.mul_conj']
  simp only [Complex.add_re, ← Complex.ofReal_pow, Complex.ofReal_re]
  have hcoeff : 1 - 2 * r = (((n : ℝ) - 2) / n : ℝ) := by
    dsimp [r]
    push_cast
    field_simp [show (n : ℂ) ≠ 0 by exact_mod_cast hn.ne']
  rw [hcoeff, ← Complex.ofReal_mul, Complex.ofReal_re]
  simp only [t, r, div_eq_mul_inv, mul_comm (∑ i, a i)]

private lemma poly_degree {n : ℕ} (a : Fin n → ℂ) : (poly a).natDegree = n := by
  simp [poly, natDegree_prod_of_monic, monic_X_sub_C]

private lemma derivative_energy {n : ℕ} (hn : 0 < n) (a : Fin n → ℂ) :
    ((poly a).derivative.roots.map (fun z ↦ ‖z‖ ^ 2)).sum ≤
      ((n : ℝ) - 2) / n * (∑ i, ‖a i‖ ^ 2) + ‖(∑ i, a i) / (n : ℂ)‖ ^ 2 := by
  have hq : (poly a).derivative ≠ 0 := by
    intro he
    have hz := Polynomial.derivative_eq_zero.mp he
    rw [poly_degree] at hz
    omega
  have hc : C ((n : ℂ)⁻¹) ≠ 0 := by simp [show (n : ℂ) ≠ 0 by exact_mod_cast hn.ne']
  have hr : (compression a).charpoly.roots = {0} + (poly a).derivative.roots := by
    rw [characteristic hn, mul_assoc, roots_mul (mul_ne_zero X_ne_zero (mul_ne_zero hc hq)),
      roots_X, roots_C_mul _ (by simpa using hc)]
  have h := schur_bound (compression a)
  rw [hr, energy hn] at h
  simpa using h

private lemma enumerate (m : Multiset ℂ) : ∃ n, ∃ a : Fin n → ℂ, univ.val.map a = m := by
  induction m using Quotient.inductionOn with
  | h l => exact ⟨l.length, l.get, by simp only [Fin.univ_val_map, List.ofFn_get]; rfl⟩

end Schoenberg

open Schoenberg in
/-- **Schoenberg's quadratic bound for polynomial critical points.**
Let $p$ be a complex polynomial of degree $n\ge3$ with roots $\lambda_1,\ldots,\lambda_n$ and
critical points $w_1,\ldots,w_{n-1}$, each list counted with multiplicity. Then
$\sum_k|w_k|^2\le ((n-2)/n)\sum_j|\lambda_j|^2+|\sum_j\lambda_j/n|^2$.
No centering or monicity is assumed.

Source: stated in O. Kushel and M. Tyaglov, *Circulants and critical points of polynomials*,
Journal of Mathematical Analysis and Applications 439 (2016), no. 2, 634–650
(https://doi.org/10.1016/j.jmaa.2016.03.005), read in arXiv:1512.07983v1, Theorem 3.1, p. 8
(https://arxiv.org/pdf/1512.07983v1#page=8), attributing the result to R. Pereira and
S. Malamud. Neither original paper was read. -/
theorem schoenberg_critical_point_bound (p : ℂ[X]) (hd : 3 ≤ p.natDegree) :
    (p.derivative.roots.map (fun z ↦ ‖z‖ ^ 2)).sum ≤
      ((p.natDegree : ℝ) - 2) / p.natDegree * (p.roots.map (fun z ↦ ‖z‖ ^ 2)).sum +
        ‖p.roots.sum / (p.natDegree : ℂ)‖ ^ 2 := by
  classical
  have hdeg := (IsAlgClosed.splits p).natDegree_eq_card_roots
  obtain ⟨n, a, ha⟩ := enumerate p.roots
  have hn : p.natDegree = n := by simpa using hdeg.trans (congrArg Multiset.card ha.symm)
  have hpoly : p = C p.leadingCoeff * poly a := by
    conv_lhs => rw [(IsAlgClosed.splits p).eq_prod_roots]
    rw [← ha, Multiset.map_map]
    rfl
  have hc : p.leadingCoeff ≠ 0 := by
    intro he
    have hp := leadingCoeff_eq_zero.mp he
    simp [hp] at hd
  have hder : p.derivative.roots = (poly a).derivative.roots := by
    conv_lhs => rw [hpoly, derivative_C_mul, roots_C_mul _ hc]
  have h := derivative_energy (by omega : 0 < n) a
  rw [hder, hn, ← ha, Multiset.map_map]
  exact h

end Polynomial
