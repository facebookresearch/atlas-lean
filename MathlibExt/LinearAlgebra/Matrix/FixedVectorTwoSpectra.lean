/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Matrix.Spectrum
public import MathlibExt.LinearAlgebra.Matrix.DeterminantLemma
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Orthogonal similarity fixing a vector from two spectra

The characteristic polynomial of a real symmetric matrix gives its eigenvalues with multiplicity.
Comparing it to the characteristic polynomial after adding $uu^{\mathsf T}$ recovers the squared
length of the component of $u$ in each eigenspace. These lengths allow the orthogonal similarity
to be chosen to fix $u$ even when eigenvalues repeat.
-/

public section

namespace Matrix

open Polynomial

noncomputable section

variable {n : ℕ}
private abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ
private abbrev V (n : ℕ) := Fin n → ℝ

private def factor (t : ℝ) : ℝ[X] := X - C t
private def omitFactor (d : V n) (i : Fin n) := ∏ j ∈ Finset.univ.erase i, factor (d j)

-- The adjugate formula does not divide by X − λ: the deleted products keep multiplicities.
private theorem update_formula (d x : V n) :
    (diagonal d + vecMulVec x x).charpoly = (∏ i, factor (d i)) -
      ∑ i, C (x i ^ 2) * omitFactor d i := by
  let f := fun i ↦ factor (d i)
  have pencil : (diagonal d + vecMulVec x x).charmatrix =
      diagonal f + vecMulVec (fun i ↦ -C (x i)) (fun i ↦ C (x i)) := by
    apply Matrix.ext; intro i j
    by_cases e : i = j
    · subst j; simp [Matrix.charmatrix_apply_eq, f, factor, vecMulVec_apply]; ring
    · simp [e, vecMulVec_apply]
  rw [Matrix.charpoly, pencil, det_add_vecMulVec, det_diagonal, adjugate_diagonal, sub_eq_add_neg,
    ← Finset.sum_neg_distrib]
  congr 1; apply Finset.sum_congr rfl; intro i
  simp [mulVec_diagonal, omitFactor, f, map_pow]; ring

-- Cancel the full characteristic polynomial before evaluating at a repeated root. What
-- remains has just one factor per *distinct* eigenvalue, so the surviving product is nonzero.
private theorem weights {d x y : V n} (h : (diagonal d + vecMulVec x x).charpoly =
    (diagonal d + vecMulVec y y).charpoly) (a : ℝ) :
    ∑ i ∈ Finset.univ.filter (fun i ↦ d i = a), x i ^ 2 =
      ∑ i ∈ Finset.univ.filter (fun i ↦ d i = a), y i ^ 2 := by
  classical
  rw [update_formula, update_formula, sub_right_inj] at h
  let s := Finset.univ.image d
  let p (v : ℝ) := ∏ b ∈ s.erase v, factor b
  let D := ∏ i, factor (d i)
  have hD : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ X_sub_C_ne_zero _
  have scaled (z : V n) :
      (∑ i, C (z i ^ 2) * omitFactor d i) * (∏ b ∈ s, factor b) =
        (∑ i, C (z i ^ 2) * p (d i)) * D := by
    rw [Finset.sum_mul, Finset.sum_mul]; apply Finset.sum_congr rfl; intro i _
    have hs : d i ∈ s := Finset.mem_image_of_mem _ (Finset.mem_univ i)
    have h₁ : omitFactor d i * factor (d i) = D := Finset.prod_erase_mul _ _ (Finset.mem_univ i)
    have h₂ : p (d i) * factor (d i) = ∏ b ∈ s, factor b := Finset.prod_erase_mul _ _ hs
    rw [← h₂, ← h₁]; ring
  have eq := (scaled x).symm.trans ((congrArg (· * ∏ b ∈ s, factor b) h).trans (scaled y))
  have eh := congrArg (Polynomial.eval a) (mul_right_cancel₀ hD eq)
  by_cases ha : a ∈ s
  · have nz : (p a).eval a ≠ 0 := by
      simp only [p, eval_prod, factor, eval_sub, eval_X, eval_C]
      exact Finset.prod_ne_zero_iff.mpr fun b hb ↦ sub_ne_zero.mpr (Finset.ne_of_mem_erase hb).symm
    have at_a (b : ℝ) (hn : b ≠ a) : (p b).eval a = 0 := by
      simp only [p, eval_prod, factor, eval_sub, eval_X, eval_C]
      exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hn.symm, ha⟩) (sub_self _)
    have terms (z : V n) : (∑ i, C (z i ^ 2) * p (d i)).eval a =
        (∑ i ∈ Finset.univ.filter (fun i ↦ d i = a), z i ^ 2) * (p a).eval a := by
      rw [eval_finsetSum, Finset.sum_mul, Finset.sum_filter]; apply Finset.sum_congr rfl; intro i _
      by_cases hi : d i = a <;> simp [hi, at_a]
    rw [terms, terms] at eh; exact mul_right_cancel₀ nz eh
  · have empty : Finset.univ.filter (fun i ↦ d i = a) = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr; rintro i _ rfl
      exact ha (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    simp [empty]

private def mass (d w : V n) (a : ℝ) := ∑ j ∈ Finset.univ.filter (fun j ↦ d j = a), w j ^ 2
private def blockDot (d w x : V n) (a : ℝ) :=
  ∑ j ∈ Finset.univ.filter (fun j ↦ d j = a), w j * x j

-- In each fiber of d use the real Householder reflection with normal x−y. The formula
-- 2/0 = 0 makes the transformation the identity on a fiber where x and y already agree.
private theorem match_blocks {d x y : V n} (h : ∀ a, mass d x a = mass d y a) :
    ∃ U : orthogonalGroup (Fin n) ℝ, U.val *ᵥ x = y ∧ Commute U.val (diagonal d) := by
  classical
  let w : V n := x-y
  let c (a : ℝ) := 2 / mass d w a
  let R : Mat n := of fun i j ↦ if d j = d i then c (d i) * w i * w j else 0
  have rt : Rᵀ = R := by
    apply Matrix.ext; intro i j; by_cases he : d i = d j
    · simp [R, he, mul_comm, mul_left_comm]
    · simp [R, he, Ne.symm he]
  have cm (a) : c a * c a * mass d w a = 2 * c a := by
    dsimp only [c]; by_cases he : mass d w a = 0
    · simp [he]
    · field_simp
  have rr : R * R = R + R := by
    apply Matrix.ext; intro i j; rw [Matrix.mul_apply]
    by_cases he : d j = d i
    · calc ∑ k, R i k * R k j = c (d i) * c (d i) * w i * w j * mass d w (d i) := by
             simp only [mass, Finset.mul_sum, Finset.sum_filter]
             apply Finset.sum_congr rfl; intro k _
             by_cases hk : d k = d i <;> simp [R,hk,he]
             ring
           _ = (R+R) i j := by
             simp only [R, Matrix.add_apply, Matrix.of_apply, ite_eq_left he]
             linear_combination (w i * w j) * cm (d i)
    · have z : (R+R) i j = 0 := by simp [R,he]
      rw [z]; apply Finset.sum_eq_zero; intro k _
      by_cases hk : d k = d i <;> simp [R, hk, he]
  let H : Mat n := 1 - R
  have ht : Hᵀ = H := by simp [H,rt]
  have horth : H ∈ orthogonalGroup (Fin n) ℝ := by
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial, ht]
    change (1-R)*(1-R) = 1; rw [sub_mul, one_mul, mul_sub, mul_one, rr]; abel
  have dot (a) : 2 * blockDot d w x a = mass d w a := by
    have eq := h a
    have e : mass d w a = 2 * blockDot d w x a - mass d x a + mass d y a := by
      simp only [mass, blockDot, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro i _; dsimp only [w, Pi.sub_apply]; ring
    rw [eq] at e; linarith
  have Rx (i) : (R *ᵥ x) i = c (d i) * w i * blockDot d w x (d i) := by
    simp only [mulVec, dotProduct, blockDot, Finset.mul_sum, Finset.sum_filter]
    apply Finset.sum_congr rfl; intro j _; by_cases he : d j = d i <;> simp [R,he,mul_assoc]
  refine ⟨⟨H,horth⟩, ?_, ?_⟩
  · funext i; change ((1-R) *ᵥ x) i = y i; rw [sub_mulVec, one_mulVec, Pi.sub_apply, Rx]
    by_cases hz : mass d w (d i) = 0
    · have le : w i ^ 2 ≤ mass d w (d i) := Finset.single_le_sum (fun j _ ↦ sq_nonneg (w j))
        (Finset.mem_filter.mpr ⟨Finset.mem_univ i,rfl⟩)
      have wi : w i = 0 := by rw [hz] at le; nlinarith
      change x i - y i = 0 at wi; simp [c,hz,sub_eq_zero.mp wi]
    · have half := dot (d i); dsimp only [c]; field_simp
      dsimp only [w, Pi.sub_apply] at *; linear_combination -(x i-y i) * half
  · apply Matrix.ext; intro i j; rw [mul_diagonal, diagonal_mul]
    by_cases he : d i = d j
    · rw [he, mul_comm]
    · have ne : i ≠ j := fun h ↦ he (congrArg d h)
      simp [H,R,Ne.symm he,ne]

private abbrev Orth (n : ℕ) := orthogonalGroup (Fin n) ℝ
private abbrev conj (Q : Orth n) := Unitary.conjStarAlgAut ℝ (Mat n) Q

private theorem conj_eq (Q : Orth n) (T : Mat n) : conj Q T = Q.val * T * Q.valᵀ := by
  change Q.val * T * star Q.val = Q.val * T * Q.valᵀ
  rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]

private theorem conj_cp (Q : Orth n) (T : Mat n) : (conj Q T).charpoly = T.charpoly := by
  rw [Unitary.conjStarAlgAut_apply, charpoly_mul_comm, ← Matrix.mul_assoc,
    Unitary.coe_star_mul_self, one_mul]

private theorem conj_outer (Q : Orth n) (v : V n) :
    conj Q (vecMulVec v v) = vecMulVec (Q.val *ᵥ v) (Q.val *ᵥ v) := by
  rw [conj_eq, mul_vecMulVec, vecMulVec_mul, vecMul_transpose]

/-- **Two spectra determine orthogonal similarity fixing a vector.** Let $A,B$ be real symmetric
$n\times n$ matrices and fix $u\in\mathbb R^n$. There is an orthogonal $Q$ with $Qu=u$ and
$B=QAQ^{\mathsf T}$ if and only if $A,B$ have the same characteristic polynomial and so do
$A+uu^{\mathsf T},B+uu^{\mathsf T}$. Eigenvalues may repeat, and $u$ may be zero.

Source: W. Wang and S. Wu, *On a generalization of the Johnson–Newman theorem to multiple rank-one
perturbations*, Electron. J. Linear Algebra 42 (2026), 411–416,
[DOI](https://doi.org/10.13001/ela.2026.10229),
[Theorem 1.2, p. 411](https://journals.uwyo.edu/index.php/ela/article/download/10229/7446#page=1).
They attribute the two-nonzero-vector version to Qiu, Ji, Mao and Wang [5]; Theorem 1.1 credits
Johnson and Newman for the all-ones vector. Take both vectors equal to $u$ and use the real
spectral theorem to express similarity by characteristic polynomials. The case $u=0$ is included
here. -/
theorem IsSymm.exists_orthogonal_fixing_iff_charpoly_rankOne {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsSymm) (hB : B.IsSymm) (u : Fin n → ℝ) :
    (∃ Q : orthogonalGroup (Fin n) ℝ, Q.val *ᵥ u = u ∧ B = Q.val * A * Q.valᵀ) ↔
      A.charpoly = B.charpoly ∧ (A + vecMulVec u u).charpoly = (B + vecMulVec u u).charpoly := by
  constructor
  · rintro ⟨Q, hu, he⟩
    have e : B = conj Q A := he.trans (conj_eq Q A).symm
    refine ⟨e ▸ (conj_cp Q A).symm, ?_⟩
    have up : conj Q (A + vecMulVec u u) = B + vecMulVec u u := by
      rw [map_add, conj_outer, hu, e]
    rw [← up, conj_cp]
  · rintro ⟨hab, hup⟩
    let a := isHermitian_iff_isSymm.mpr hA
    let b := isHermitian_iff_isSymm.mpr hB
    let P := a.eigenvectorUnitary
    let R := b.eigenvectorUnitary
    let d := a.eigenvalues
    let x : V n := (↑(star P) : Mat n) *ᵥ u
    let y : V n := (↑(star R) : Mat n) *ᵥ u
    have ha : conj (star P) A = diagonal d := by
      simpa [P,d,Function.comp_def] using a.conjStarAlgAut_star_eigenvectorUnitary
    have hb : conj (star R) B = diagonal d := by
      have hd := (a.eigenvalues_eq_eigenvalues_iff b).mpr hab
      simpa [R,d,hd,Function.comp_def] using b.conjStarAlgAut_star_eigenvectorUnitary
    have update (Q : Orth n) (T : Mat n) (ht : conj (star Q) T = diagonal d) :
        (T + vecMulVec u u).charpoly =
          (diagonal d + vecMulVec ((star Q).val *ᵥ u) ((star Q).val *ᵥ u)).charpoly := by
      rw [← conj_cp (star Q) (T + vecMulVec u u), map_add, conj_outer, ht]
    have fact : (diagonal d + vecMulVec x x).charpoly = (diagonal d + vecMulVec y y).charpoly :=
      (update P A ha).symm.trans (hup.trans (update R B hb))
    obtain ⟨W, hw, hc⟩ := match_blocks (weights fact)
    have stable : conj W (diagonal d) = diagonal d := by
      rw [Unitary.conjStarAlgAut_apply, hc.eq, Matrix.mul_assoc,
        show W.val * star W.val = 1 from Unitary.coe_mul_star_self W, mul_one]
    refine ⟨R * W * star P, ?_, ?_⟩
    · change (R.val * W.val * (star P).val) *ᵥ u = u
      rw [← mulVec_mulVec, ← mulVec_mulVec]; change R.val *ᵥ (W.val *ᵥ x) = u
      rw [hw]; change R.val *ᵥ ((star R).val *ᵥ u) = u
      rw [mulVec_mulVec, Unitary.coe_mul_star_self, one_mulVec]
    · rw [← conj_eq, Unitary.conjStarAlgAut_mul_apply, Unitary.conjStarAlgAut_mul_apply,
        ha, stable, ← hb, ← Unitary.conjStarAlgAut_mul_apply, Unitary.mul_star_self, map_one]
      rfl

end

end Matrix
