/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Algebra.Star.StarProjection
public import Mathlib.LinearAlgebra.UnitaryGroup
import MathlibExt.Analysis.Matrix.NormalSpectralTheorem
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Tactic.NoncommRing

/-!
# Commutators of two orthogonal projections

A projection determines a self-adjoint unitary by reflection. In the converse construction the
paired eigenvalues of the commutator determine two such reflections.
-/

namespace Matrix
namespace ProjectionCommutator

open scoped Matrix.Norms.L2Operator ComplexConjugate
open Finset Polynomial

private abbrev M (ι : Type*) := Matrix ι ι ℂ
private abbrev Realized {ι : Type*} [Fintype ι] (K : M ι) :=
  ∃ P Q : M ι, IsStarProjection P ∧ IsStarProjection Q ∧ P * Q - Q * P = K

private lemma from_symmetries {ι : Type*} [Fintype ι] [DecidableEq ι] (S T K : M ι)
    (s : star S = S) (t : star T = T) (ss : S * S = 1) (tt : T * T = 1)
    (comm : S * T - T * S = (4 : ℂ) • K) : Realized K := by
  let p (X : M ι) := (1 / 2 : ℂ) • (1 + X)
  have proj (X : M ι) (h : star X = X) (h' : X * X = 1) : IsStarProjection (p X) := by
    apply isStarProjection_iff'.mpr
    constructor
    · simp only [p, Matrix.smul_mul, Matrix.mul_smul, add_mul, mul_add, one_mul, mul_one,
        h']; module
    · change ((1 / 2 : ℂ) • (1 + X))ᴴ = _
      have hx : Xᴴ = X := h
      simp [p, hx]
  refine ⟨p S, p T, proj S s ss, proj T t tt, ?_⟩
  calc _ = (1 / 4 : ℂ) • (S * T - T * S) := by
            simp only [p, Matrix.smul_mul, Matrix.mul_smul, add_mul, mul_add, one_mul,
              mul_one]; module
       _ = K := by rw [comm, smul_smul]; norm_num

private lemma necessary {ι : Type*} [Fintype ι] [DecidableEq ι] (P Q : M ι)
    (hp : IsStarProjection P) (hq : IsStarProjection Q) :
    let K := P * Q - Q * P
    star K = -K ∧ ‖K‖ ≤ 1 / 2 ∧ ∃ U : unitaryGroup ι ℂ, U.val * K * U.valᴴ = -K := by
  intro K
  let S : unitaryGroup ι ℂ := ⟨2 * P - 1, hp.two_mul_sub_one_mem_unitary⟩
  let T : unitaryGroup ι ℂ := ⟨2 * Q - 1, hq.two_mul_sub_one_mem_unitary⟩
  have sk : star K = -K := by simp [K, star_mul, hp.isSelfAdjoint.star_eq, hq.isSelfAdjoint.star_eq]
  refine ⟨sk, ?_, S, ?_⟩
  · have id : (4 : ℝ) • K = (S * T).val - (T * S).val := by
      change _ = (2 * P - 1) * (2 * Q - 1) - (2 * Q - 1) * (2 * P - 1)
      norm_cast; dsimp only [K]; noncomm_ring
    have one (U : unitaryGroup ι ℂ) : ‖U.val‖ ≤ 1 := by
      nontriviality M ι; exact (CStarRing.norm_coe_unitary U).le
    have b := norm_sub_le (S * T).val (T * S).val
    rw [← id, norm_smul] at b; norm_num at b
    linarith [one S, one T]
  · have anti : S.val * K = -(K * S.val) := by
      change (2 * P - 1) * (P * Q - Q * P) = -((P * Q - Q * P) * (2 * P - 1))
      have ppq : P * (P * Q) = P * Q := by rw [← Matrix.mul_assoc, hp.isIdempotentElem.eq]
      noncomm_ring [hp.isIdempotentElem.eq, ppq]
    rw [anti, neg_mul, Matrix.mul_assoc,
      show S.val * S.valᴴ = 1 from mem_unitaryGroup_iff.mp S.prop, Matrix.mul_one]

private lemma pairing {ι : Type*} [Fintype ι] (d : ι → ℂ) (sk : ∀ i, star (d i) = -d i)
    (eq : univ.val.map d = univ.val.map (fun i ↦ -d i)) :
    ∃ e : Equiv.Perm ι, e.symm = e ∧ ∀ i, d (e i) = -d i := by
  classical
  have card (z : ℂ) : Fintype.card {i // d i = z} = Fintype.card {i // -d i = z} := by
    simp only [Fintype.card_subtype]; have h := congrArg (Multiset.count z) eq
    simpa only [Multiset.count_map, ← Finset.filter_val, Finset.card_val, eq_comm (a := z)] using h
  let fibers (z : ℂ) : {i // d i = z} ≃ {i // -d i = z} := Fintype.equivOfCardEq (card z)
  let f := Equiv.ofFiberEquiv fibers
  have flip (i) : d (f i) = -d i := by
    have h : -d (f i) = d i := Equiv.ofFiberEquiv_map fibers i
    exact neg_eq_iff_eq_neg.mp h
  have back (i) : d (f.symm i) = -d i := by simpa using (congrArg Neg.neg (flip (f.symm i))).symm
  let g (i : ι) := if 0 < (d i).im then f i else if (d i).im < 0 then f.symm i else i
  have invol : Function.Involutive g := by
    intro i; by_cases pos : 0 < (d i).im
    · simp [g, pos, flip, pos.not_gt]
    · by_cases neg : (d i).im < 0
      · simp [g, pos, neg, back]
      · simp [g, pos, neg]
  let e := invol.toPerm g
  refine ⟨e, invol.toPerm_symm, fun i ↦ ?_⟩
  change d (g i) = -d i
  by_cases pos : 0 < (d i).im
  · simp [g, pos, flip]
  by_cases neg : (d i).im < 0
  · simp [g, pos, neg, back]
  · simp only [g, ite_eq_right pos, ite_eq_right neg]
    have re := congrArg Complex.re (sk i); simp [RCLike.star_def] at re
    apply Complex.ext <;> simp <;> linarith

private lemma diagonal_realize {ι : Type*} [Fintype ι] [DecidableEq ι] (d : ι → ℂ)
    (sk : ∀ i, star (d i) = -d i) (bound : ∀ i, ‖d i‖ ≤ 1 / 2) (e : Equiv.Perm ι)
    (inv : e.symm = e) (flip : ∀ i, d (e i) = -d i) : Realized (diagonal d) := by
  classical
  let h (i : ι) : ℝ := √(1 - 4 * ‖d i‖ ^ 2)
  let u (i : ι) : ℂ := (h i : ℂ) + 2 * d i
  have hs (i) : h i ^ 2 = 1 - 4 * ‖d i‖ ^ 2 :=
    Real.sq_sqrt (by
      have b := (sq_le_sq₀ (norm_nonneg (d i)) (by norm_num : (0 : ℝ) ≤ 1 / 2)).mpr (bound i)
      nlinarith)
  have unit (i) : star (u i) * u i = 1 := by
    have z := Complex.normSq_eq_conj_mul_self (z := d i)
    change (↑(Complex.normSq (d i)) : ℂ) = star (d i) * d i at z
    rw [sk, neg_mul, Complex.normSq_eq_norm_sq] at z
    have r := congrArg Complex.ofReal (hs i)
    push_cast at r z
    change star ((h i : ℂ) + 2 * d i) * _ = 1
    rw [star_add, star_mul, sk, star_ofNat, RCLike.star_def, Complex.conj_ofReal]
    dsimp only [u]; linear_combination r - 4 * z
  have pair (i) : u (e i) = star (u i) := by
    simp only [u, h, flip, norm_neg, star_add, star_mul, sk, RCLike.star_def, Complex.conj_ofReal,
      map_ofNat]; ring
  let J := e.permMatrix ℂ
  let C := diagonal u
  have jstar : star J = J := by
    change (e.permMatrix ℂ)ᴴ = _; rw [conjTranspose_permMatrix]
    exact congrArg (fun x : Equiv.Perm ι ↦ x.permMatrix ℂ) inv
  have jj : J * J = 1 := by
    change e.permMatrix ℂ * e.permMatrix ℂ = _
    have h : e * e = 1 := by nth_rw 1 [← show e⁻¹ = e from inv]; exact inv_mul_cancel e
    rw [← permMatrix_mul, h, permMatrix_one]
  have jcj : J * C * J = star C := by
    apply ext_iff_mulVec.mpr; intro v
    rw [← mulVec_mulVec, ← mulVec_mulVec, permMatrix_mulVec, permMatrix_mulVec]
    funext i; change (C *ᵥ (v ∘ e)) (e i) = _
    rw [mulVec_diagonal, pair]; change _ = ((diagonal u)ᴴ *ᵥ v) i
    rw [diagonal_conjTranspose, mulVec_diagonal]
    have ee : e (e i) = i := by nth_rw 1 [← inv]; exact e.symm_apply_apply i
    simp only [Function.comp_apply, ee, Pi.star_apply]
  have cc : star C * C = 1 := by
    change (diagonal u)ᴴ * diagonal u = _
    rw [diagonal_conjTranspose, diagonal_mul_diagonal, ← diagonal_one]; congr 1; ext i; exact unit i
  have adj : star (J * C) = J * C := by
    rw [star_mul, jstar, ← jcj, Matrix.mul_assoc, Matrix.mul_assoc, jj, Matrix.mul_one]
  apply from_symmetries J (J * C) _ jstar adj jj
  · rw [← Matrix.mul_assoc (J * C), jcj, cc]
  · rw [← Matrix.mul_assoc J J, jj, Matrix.one_mul, jcj]
    ext i j; by_cases eq : i = j
    · subst j
      change diagonal u i i - (diagonal u)ᴴ i i = (4 : ℂ) * diagonal d i i
      rw [conjTranspose_apply, diagonal_apply_eq, diagonal_apply_eq]
      simp only [u, star_add, star_mul, sk, RCLike.star_def, Complex.conj_ofReal, map_ofNat]; ring
    · simp [C, star_eq_conjTranspose, diagonal_conjTranspose, eq]

private lemma char_conj {ι : Type*} [Fintype ι] [DecidableEq ι] (U : unitaryGroup ι ℂ) (X : M ι) :
    (U.val * X * star U.val).charpoly = X.charpoly := by
  rw [charpoly_mul_comm, ← Matrix.mul_assoc, mem_unitaryGroup_iff'.mp U.prop, Matrix.one_mul]

private lemma sufficient {ι : Type*} [Fintype ι] [DecidableEq ι] (K : M ι) (sk : star K = -K)
    (bound : ‖K‖ ≤ 1 / 2) (U : unitaryGroup ι ℂ) (flip : U.val * K * star U.val = -K) :
    Realized K := by
  classical
  have normal : IsStarNormal K := ⟨by simp only [sk, Commute, SemiconjBy, neg_mul, mul_neg]⟩
  obtain ⟨P, hp, d, eq⟩ := exists_unitary_diagonal_of_isStarNormal normal
  let V : unitaryGroup ι ℂ := ⟨P, hp⟩
  let F := Unitary.conjStarAlgAut ℂ (M ι) V
  have diagEq : F.symm K = diagonal d := eq
  have back : F (diagonal d) = K := by rw [← diagEq, F.apply_symm_apply]
  have adj : star (diagonal d) = -diagonal d := by
    rw [← diagEq, ← map_star F.symm, sk, map_neg]
  have ds (i) : star (d i) = -d i := by
    simpa [star_eq_conjTranspose, diagonal_conjTranspose] using congrFun (congrFun adj i) i
  have small : ‖diagonal d‖ ≤ 1 / 2 := by
    rw [← eq]; change ‖(star V).val * K * V.val‖ ≤ _
    simpa only [CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul] using bound
  rw [l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg (by norm_num)] at small
  have char : (diagonal d).charpoly = (diagonal fun i ↦ -d i).charpoly := by
    have h := char_conj U K
    rw [flip] at h
    calc _ = K.charpoly := by rw [← back]; exact (char_conj V _).symm
         _ = (-K).charpoly := h.symm
         _ = _ := by
           rw [← back, ← map_neg, ← diagonal_neg]; exact char_conj V _
  have roots (x : ι → ℂ) : (diagonal x).charpoly.roots = univ.val.map x := by
    rw [charpoly_diagonal]
    simpa only [Multiset.map_map, Function.comp_def, Finset.prod] using
      Polynomial.roots_multiset_prod_X_sub_C (univ.val.map x)
  obtain ⟨e, he, hd⟩ := pairing d ds ((roots d).symm.trans
    ((congrArg Polynomial.roots char).trans (roots _)))
  obtain ⟨A, B, a, b, h⟩ := diagonal_realize d ds small e he hd
  exact ⟨F A, F B, a.map F, b.map F, by rw [← map_mul, ← map_mul, ← map_sub, h, back]⟩

end ProjectionCommutator

open scoped Matrix.Norms.L2Operator in
/-- **Commutators of two orthogonal projections.** A finite complex matrix $K$ is a commutator
$PQ-QP$ of orthogonal projections if and only if it is skew-Hermitian, its Euclidean operator
norm is at most $1/2$, and it is unitarily similar to $-K$. The two ranges need not be orthogonal.

Source: L. W. Marcoux, H. Radjavi and Y. Zhang, *Around the closures of the set of commutators and
the set of differences of idempotent elements of B(H)*, preprint,
[arXiv:2205.09043v1, Theorem 5.2, p. 20](https://arxiv.org/pdf/2205.09043v1#page=20), crediting
Q. Li, *Commutators of orthogonal projections*, Nihonkai Math. J. 15 (2004), 93–99 (their [20];
not read). They state unitary equivalence to the adjoint on a complex Hilbert space; here the
adjoint equals the negative. -/
public theorem exists_isStarProjection_commutator_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : Matrix ι ι ℂ) :
    (∃ P Q : Matrix ι ι ℂ, IsStarProjection P ∧ IsStarProjection Q ∧ P * Q - Q * P = K) ↔
      Kᴴ = -K ∧ ‖K‖ ≤ 1 / 2 ∧ ∃ U : unitaryGroup ι ℂ, U.val * K * U.valᴴ = -K := by
  constructor
  · rintro ⟨P, Q, hp, hq, rfl⟩; exact ProjectionCommutator.necessary P Q hp hq
  · rintro ⟨sk, b, U, e⟩; exact ProjectionCommutator.sufficient K sk b U e

end Matrix
