/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.EllipticCurve.Isogeny
public import MathlibExt.AlgebraicGeometry.EllipticCurve.PointCount
public import Mathlib.Algebra.Field.ZMod
import MathlibExt.AlgebraicGeometry.EllipticCurve.DivisionPolynomialZSMul
import Mathlib.Tactic
namespace MetaMathlibExt
namespace SchoofPair
open WeierstrassCurve Affine Polynomial
private instance prime53 : Fact (Nat.Prime 53) := ⟨by decide⟩
private abbrev F := ZMod 53
variable {K : Type*} [Field K]
private abbrev Cfs := List F
private def put (a : F) (p : Cfs) : Cfs := if a = 0 ∧ p = [] then [] else a::p
private def pAdd : Cfs → Cfs → Cfs
  | [], q => q
  | p, [] => p
  | a::p, b::q => put (a + b) (pAdd p q)
private def pScale (a : F) : Cfs → Cfs
  | [] => []
  | b::p => put (a * b) (pScale a p)
private def pMul : Cfs → Cfs → Cfs
  | [], _ => []
  | a::p, q => pAdd (pScale a q) (put 0 (pMul p q))
private def pPow (p : Cfs) : ℕ → Cfs
  | 0 => [1]
  | n + 1 => pMul (pPow p n) p
private def pSub (p q : Cfs) := pAdd p (pScale (-1) q)
private def eval [Algebra F K] (x : K) : Cfs → K
  | [] => 0
  | a::p => algebraMap F K a + x * eval x p
private lemma putEq [Algebra F K] (x : K) (a : F) (p : Cfs) : eval x (put a p) = algebraMap
    F K a + x * eval x p := by
  unfold put; split_ifs with h
  · rcases h with ⟨rfl, rfl⟩; simp [eval]
  · rfl
private lemma addEq [Algebra F K] (x : K) (p q : Cfs) : eval x (pAdd p q) = eval x p + eval
    x q := by
  induction p generalizing q with
  | nil => simp [pAdd, eval]
  | cons a p ih => cases q <;> simp [pAdd, eval, putEq, ih]; ring
private lemma scaleEq [Algebra F K] (x : K) (a : F) (p : Cfs) : eval x (pScale a p) =
    algebraMap F K a * eval x p := by
  induction p with
  | nil => simp [pScale, eval]
  | cons b p ih => simp [pScale, putEq, eval, ih]; ring
private lemma mulEq [Algebra F K] (x : K) (p q : Cfs) : eval x (pMul p q) = eval x p * eval
    x q := by
  induction p with
  | nil => simp [pMul, eval]
  | cons a p ih => simp [pMul, putEq, scaleEq, addEq, ih, eval]; ring
private lemma powEq [Algebra F K] (x : K) (p : Cfs) (n : ℕ) : eval x (pPow p n) = eval x p ^ n := by
  induction n with
  | zero => simp [pPow, eval]
  | succ n ih => rw [pPow, mulEq, ih, pow_succ]
private lemma subEq [Algebra F K] (x : K) (p q : Cfs) :
    eval x (pSub p q) = eval x p - eval x q := by
  simp [pSub, addEq, scaleEq, sub_eq_add_neg]
private def xx : Cfs := [0, 1]
private def rhs : Cfs := [0, 10, 1, 1]
private abbrev E (K : Type*) [Field K] : WeierstrassCurve K := ⟨0, 1, 0, 10, 0⟩
private abbrev E' (K : Type*) [Field K] : WeierstrassCurve K := ⟨0, -2, 0, -39, 0⟩
private lemma reduceAt [Algebra F K] (x : K) (d a r h : Cfs) (ed : eval x d = 0)
    (e : pAdd (pMul h d) r = a) : eval x a = eval x r := by
  rw [←e, addEq, mulEq, ed, mul_zero, zero_add]
private lemma valX [Algebra F K] (x : K) : eval x xx = x := by simp [xx, eval]
private lemma rhsX [Algebra F K] (x : K) : eval x rhs = x ^ 3 + x ^ 2 + 10 * x := by
  simp [rhs, eval, map_ofNat]; ring
private def d3 : Cfs := [2, 0, 20, 19, 1]
private def d5 : Cfs := [31, 0, 4, 52, 13, 9, 19, 8, 20, 1, 0, 4, 1]
private def psiThree : Cfs := [-100, 0, 60, 4, 3]
private def psiFour : Cfs := [-2000, -400, -1000, 0, 100, 4, 2]
private def psiTwoSq : Cfs := [0, 40, 4, 4]
private lemma torsionRoot [Algebra F K] [DecidableEq K] {x y : K} (h : (E
    K).toAffine.Nonsingular x y)
    (n : ℕ) (hn : n = 3 ∨ n = 5) (kill : n • Point.some x y h = 0) : eval x (if n = 3 then
        d3 else d5) = 0 := by
  have ht : (n : ℤ) • Point.some x y h = 0 := by exact_mod_cast kill
  have ep := (Point.smul_some_eq_zero_iff (E K) h n).mp ht
  have sq := evalEval_ψ_sq (E K) h.1 (n : ℤ)
  have a3 : (E K).Ψ₃.eval x = eval x psiThree := by
    simp [Ψ₃, b₂, b₄, b₆, b₈, psiThree, eval, map_ofNat]; ring
  have a4 : (E K).preΨ₄.eval x = eval x psiFour := by
    simp [preΨ₄, b₂, b₄, b₆, b₈, psiFour, eval, map_ofNat]; ring
  have a2 : (E K).Ψ₂Sq.eval x = eval x psiTwoSq := by
    simp [Ψ₂Sq, b₂, b₄, b₆, psiTwoSq, eval, map_ofNat]; ring
  have c3 := congrArg (eval x) (by decide +kernel : psiThree = pScale 3 d3)
  have c5 := congrArg (eval x) (by decide +kernel : pSub (pMul psiFour (pPow psiTwoSq 2))
      (pPow psiThree 3) = pScale 5 d5)
  simp only [scaleEq, subEq, mulEq, powEq, map_ofNat] at c3 c5
  have nz3 : (3 : K) ≠ 0 := by
    simpa only [map_ofNat, map_zero] using (algebraMap F K).injective.ne (by decide : (3 : F) ≠ 0)
  have nz5 : (5 : K) ≠ 0 := by
    simpa only [map_ofNat, map_zero] using (algebraMap F K).injective.ne (by decide : (5 : F) ≠ 0)
  rcases hn with rfl|rfl
  · rw [ep, zero_pow (by decide)] at sq
    change 0 = Polynomial.eval x ((E K).ΨSq (3 : ℤ)) at sq
    rw [ΨSq_three, eval_pow, a3, c3, eq_comm, pow_eq_zero_iff (by decide)] at sq
    exact (mul_eq_zero.mp sq).resolve_left nz3
  · have fo := congrArg (Polynomial.eval x) ((E K).preΨ'_odd 0)
    norm_num [preΨ'_two, preΨ'_one, preΨ'_three, preΨ'_four, a3, a4, a2, eval_mul, eval_pow] at fo
    rw [ep, zero_pow (by decide), ΨSq_ofNat] at sq
    norm_num [fo, c5] at sq
    exact (mul_eq_zero.mp ((pow_eq_zero_iff (by decide : 2 ≠ 0)).mp sq.symm)).resolve_left nz5
set_option maxHeartbeats 1200000 in
-- Check the addition chain for both Frobenius coordinates modulo the division polynomial.
private lemma frob3 [Algebra F K] (x : K) (hd : eval x d3 = 0) :
    x ≠ x ^ 53 ∧ (x - x ^ 53) ^ 2 * (x ^ 2809 + x + x ^ 53 + 1) = (1 + (x ^ 3 + x ^ 2 + 10
        * x) ^ 26) ^ 2 * (x ^ 3 + x ^ 2 + 10 * x) ∧
    (x - x ^ 53) * ((x ^ 3 + x ^ 2 + 10 * x) ^ 1404 + 1) = (1 + (x ^ 3 + x ^ 2 + 10 * x) ^
        26) * (x - x ^ 2809) := by
  let ux2 : Cfs := [0, 0, 1]
  have eux2 : eval x ux2 = x ^ 2 := by
    rw [←reduceAt x d3 (pPow xx 2) ux2 [] hd (by decide +kernel)]
    simp only [powEq, valX]
  let ux5 : Cfs := [38, 51, 9, 23]
  have eux5 : eval x ux5 = x ^ 5 := by
    rw [←reduceAt x d3 (pMul (pPow ux2 2) xx) ux5 [34, 1] hd (by decide +kernel)]
    simp only [mulEq, powEq, valX, eux2, ←pow_mul, ←pow_succ]
  let ux10 : Cfs := [19, 42, 8, 52]
  have eux10 : eval x ux10 = x ^ 10 := by
    rw [←reduceAt x d3 (pPow ux5 2) ux10 [50, 9, 52] hd (by decide +kernel)]
    simp only [powEq, eux5, ←pow_mul]
  let ux21 : Cfs := [41, 12, 9, 52]
  have eux21 : eval x ux21 = x ^ 21 := by
    rw [←reduceAt x d3 (pMul (pPow ux10 2) xx) ux21 [6, 42, 18, 1] hd (by decide +kernel)]
    simp only [mulEq, powEq, valX, eux10, ←pow_mul, ←pow_succ]
  let ux43 : Cfs := [31, 42, 43, 22]
  have eux43 : eval x ux43 = x ^ 43 := by
    rw [←reduceAt x d3 (pMul (pPow ux21 2) xx) ux43 [11, 51, 16, 1] hd (by decide +kernel)]
    simp only [mulEq, powEq, valX, eux21, ←pow_mul, ←pow_succ]
  let ux87 : Cfs := [45, 4, 13, 17]
  have eux87 : eval x ux87 = x ^ 87 := by
    rw [←reduceAt x d3 (pMul (pPow ux43 2) xx) ux87 [4, 28, 10, 7] hd (by decide +kernel)]
    simp only [mulEq, powEq, valX, eux43, ←pow_mul, ←pow_succ]
  let ux175 : Cfs := [1, 41, 27, 43]
  have eux175 : eval x ux175 = x ^ 175 := by
    rw [←reduceAt x d3 (pMul (pPow ux87 2) xx) ux175 [26, 38, 39, 24] hd (by decide +kernel)]
    simp only [mulEq, powEq, valX, eux87, ←pow_mul, ←pow_succ]
  let ux351 : Cfs := [39, 26, 52, 9]
  have eux351 : eval x ux351 = x ^ 351 := by
    rw [←reduceAt x d3 (pMul (pPow ux175 2) xx) ux351 [7, 14, 51, 47] hd (by decide +kernel)]
    simp only [mulEq, powEq, valX, eux175, ←pow_mul, ←pow_succ]
  let ux702 : Cfs := [42, 1, 9, 11]
  have eux702 : eval x ux702 = x ^ 702 := by
    rw [←reduceAt x d3 (pPow ux351 2) ux702 [24, 33, 28] hd (by decide +kernel)]
    simp only [powEq, eux351, ←pow_mul]
  let ux1404 : Cfs := [18, 46, 15, 34]
  have eux1404 : eval x ux1404 = x ^ 1404 := by
    rw [←reduceAt x d3 (pPow ux702 2) ux1404 [25, 19, 15] hd (by decide +kernel)]
    simp only [powEq, eux702, ←pow_mul]
  let ux2809 : Cfs := [52, 31, 21, 28]
  have eux2809 : eval x ux2809 = x ^ 2809 := by
    rw [←reduceAt x d3 (pMul (pPow ux1404 2) xx) ux2809 [27, 14, 44, 43] hd (by decide +kernel)]
    simp only [mulEq, powEq, valX, eux1404, ←pow_mul, ←pow_succ]
  let uf2 : Cfs := [41, 34, 31, 34]
  have euf2 : eval x uf2 = (x ^ 3 + x ^ 2 + 10 * x) ^ 2 := by
    rw [←reduceAt x d3 (pPow rhs 2) uf2 [6, 36, 1] hd (by decide +kernel)]
    simp only [powEq, rhsX]
  let uf5 : Cfs := [3, 14, 29, 35]
  have euf5 : eval x uf5 = (x ^ 3 + x ^ 2 + 10 * x) ^ 5 := by
    rw [←reduceAt x d3 (pMul (pPow uf2 2) rhs) uf5 [25, 24, 47, 10, 9, 43] hd (by decide +kernel)]
    simp only [mulEq, powEq, rhsX, euf2, ←pow_mul, ←pow_succ]
  let uf10 : Cfs := [38, 15, 12, 51]
  have euf10 : eval x uf10 = (x ^ 3 + x ^ 2 + 10 * x) ^ 10 := by
    rw [←reduceAt x d3 (pPow uf5 2) uf10 [12, 8, 6] hd (by decide +kernel)]
    simp only [powEq, euf5, ←pow_mul]
  let uf21 : Cfs := [5, 46, 35, 50]
  have euf21 : eval x uf21 = (x ^ 3 + x ^ 2 + 10 * x) ^ 21 := by
    rw [←reduceAt x d3 (pMul (pPow uf10 2) rhs) uf21 [24, 42, 43, 50, 39, 4] hd (by decide +kernel)]
    simp only [mulEq, powEq, rhsX, euf10, ←pow_mul, ←pow_succ]
  let uf43 : Cfs := [0, 18, 27, 24]
  have euf43 : eval x uf43 = (x ^ 3 + x ^ 2 + 10 * x) ^ 43 := by
    rw [←reduceAt x d3 (pMul (pPow uf21 2) rhs) uf43 [0, 10, 20, 32, 52, 9] hd (by decide +kernel)]
    simp only [mulEq, powEq, rhsX, euf21, ←pow_mul, ←pow_succ]
  let uf87 : Cfs := [40, 1, 3, 20]
  have euf87 : eval x uf87 = (x ^ 3 + x ^ 2 + 10 * x) ^ 87 := by
    rw [←reduceAt x d3 (pMul (pPow uf43 2) rhs) uf87 [33, 26, 13, 3, 44, 46] hd (by decide +kernel)]
    simp only [mulEq, powEq, rhsX, euf43, ←pow_mul, ←pow_succ]
  let uf175 : Cfs := [6, 11, 44, 42]
  have euf175 : eval x uf175 = (x ^ 3 + x ^ 2 + 10 * x) ^ 175 := by
    rw [←reduceAt x d3 (pMul (pPow uf87 2) rhs) uf175 [50, 18, 42, 44, 22, 29] hd (by
        decide +kernel)]
    simp only [mulEq, powEq, rhsX, euf87, ←pow_mul, ←pow_succ]
  let uf351 : Cfs := [41, 23, 32, 28]
  have euf351 : eval x uf351 = (x ^ 3 + x ^ 2 + 10 * x) ^ 351 := by
    rw [←reduceAt x d3 (pMul (pPow uf175 2) rhs) uf351 [6, 36, 19, 36, 34, 15] hd (by
        decide +kernel)]
    simp only [mulEq, powEq, rhsX, euf175, ←pow_mul, ←pow_succ]
  let uf702 : Cfs := [45, 4, 12, 40]
  have euf702 : eval x uf702 = (x ^ 3 + x ^ 2 + 10 * x) ^ 702 := by
    rw [←reduceAt x d3 (pPow uf351 2) uf702 [23, 40, 42] hd (by decide +kernel)]
    simp only [powEq, euf351, ←pow_mul]
  let uf1404 : Cfs := [17, 39, 23, 13]
  have euf1404 : eval x uf1404 = (x ^ 3 + x ^ 2 + 10 * x) ^ 1404 := by
    rw [←reduceAt x d3 (pPow uf702 2) uf1404 [50, 28, 10] hd (by decide +kernel)]
    simp only [powEq, euf702, ←pow_mul]
  let ux3 : Cfs := [0, 0, 0, 1]
  have eux3 : eval x ux3 = x ^ 3 := by
    rw [←reduceAt x d3 (pMul (pPow xx 2) xx) ux3 [] hd (by decide +kernel)]
    simp only [mulEq, powEq, valX, ←pow_succ]
  let ux6 : Cfs := [7, 38, 15, 49]
  have eux6 : eval x ux6 = x ^ 6 := by
    rw [←reduceAt x d3 (pPow ux3 2) ux6 [23, 34, 1] hd (by decide +kernel)]
    simp only [powEq, eux3, ←pow_mul]
  let ux13 : Cfs := [1, 52, 12, 45]
  have eux13 : eval x ux13 = x ^ 13 := by
    rw [←reduceAt x d3 (pMul (pPow ux6 2) xx) ux13 [26, 25, 0, 16] hd (by decide +kernel)]
    simp only [mulEq, powEq, valX, eux6, ←pow_mul, ←pow_succ]
  let ux26 : Cfs := [41, 5, 32, 39]
  have eux26 : eval x ux26 = x ^ 26 := by
    rw [←reduceAt x d3 (pPow ux13 2) ux26 [33, 23, 11] hd (by decide +kernel)]
    simp only [powEq, eux13, ←pow_mul]
  let ux53 : Cfs := [16, 44, 5, 31]
  have eux53 : eval x ux53 = x ^ 53 := by
    rw [←reduceAt x d3 (pMul (pPow ux26 2) xx) ux53 [45, 50, 44, 37] hd (by decide +kernel)]
    simp only [mulEq, powEq, valX, eux26, ←pow_mul, ←pow_succ]
  let uf3 : Cfs := [43, 35, 1, 38]
  have euf3 : eval x uf3 = (x ^ 3 + x ^ 2 + 10 * x) ^ 3 := by
    rw [←reduceAt x d3 (pMul (pPow rhs 2) rhs) uf3 [5, 9, 29, 52, 37, 1] hd (by decide +kernel)]
    simp only [mulEq, powEq, rhsX, ←pow_succ]
  let uf6 : Cfs := [36, 13, 9, 2]
  have euf6 : eval x uf6 = (x ^ 3 + x ^ 2 + 10 * x) ^ 6 := by
    rw [←reduceAt x d3 (pPow uf3 2) uf6 [32, 41, 13] hd (by decide +kernel)]
    simp only [powEq, euf3, ←pow_mul]
  let uf13 : Cfs := [52, 34, 39, 2]
  have euf13 : eval x uf13 = (x ^ 3 + x ^ 2 + 10 * x) ^ 13 := by
    rw [←reduceAt x d3 (pMul (pPow uf6 2) rhs) uf13 [27, 50, 30, 18, 17, 4] hd (by decide +kernel)]
    simp only [mulEq, powEq, rhsX, euf6, ←pow_mul, ←pow_succ]
  let uf26 : Cfs := [46, 37, 36, 18]
  have euf26 : eval x uf26 = (x ^ 3 + x ^ 2 + 10 * x) ^ 26 := by
    rw [←reduceAt x d3 (pPow uf13 2) uf26 [4, 27, 4] hd (by decide +kernel)]
    simp only [powEq, euf13, ←pow_mul]
  have r0 := reduceAt x d3 (pSub (pMul [31, 25, 51, 52] (pSub xx ux53)) [1]) [] [43, 8, 31]
      hd (by decide +kernel)
  have r1 := reduceAt x d3 (pSub (pMul (pPow (pSub xx ux53) 2) (pAdd (pAdd (pAdd ux2809 xx)
      ux53) [1])) (pMul (pPow (pAdd [1] uf26) 2) rhs)) [] [34, 45, 39, 49, 3, 36]
      hd (by decide +kernel)
  have r2 := reduceAt x d3 (pSub (pMul (pSub xx ux53) (pAdd uf1404 [1])) (pMul (pAdd [1]
      uf26) (pSub xx ux2809))) [] [18, 14, 48] hd (by decide +kernel)
  simp only [subEq, mulEq, powEq, addEq, valX, rhsX, eval, map_ofNat, map_one, add_zero,
      mul_zero, eux2809, euf1404, eux53, euf26] at r0 r1 r2
  refine ⟨?_, sub_eq_zero.mp r1, sub_eq_zero.mp r2⟩
  intro he
  rw [sub_eq_zero.mpr he, mul_zero, zero_sub] at r0
  exact (neg_ne_zero.mpr one_ne_zero) r0
set_option maxHeartbeats 1200000 in
-- Check the addition chain for both Frobenius coordinates modulo the division polynomial.
private lemma frob5 [Algebra F K] (x : K) (hd : eval x d5 = 0) :
    x ^ 3 + x ^ 2 + 10 * x ≠ 0 ∧ 4 * (x ^ 3 + x ^ 2 + 10 * x) * (x ^ 2809 + 2 * x + 1) = (3
        * x ^ 2 + 2 * x + 10) ^ 2 ∧
    2 * (x ^ 3 + x ^ 2 + 10 * x) * ((x ^ 3 + x ^ 2 + 10 * x) ^ 1404 + 1) = (3 * x ^ 2 + 2 *
        x + 10) * (x - x ^ 2809) := by
  let ux2 : Cfs := [0, 0, 1]
  have eux2 : eval x ux2 = x ^ 2 := by
    rw [←reduceAt x d5 (pPow xx 2) ux2 [] hd (by decide +kernel)]
    simp only [powEq, valX]
  let ux5 : Cfs := [0, 0, 0, 0, 0, 1]
  have eux5 : eval x ux5 = x ^ 5 := by
    rw [←reduceAt x d5 (pMul (pPow ux2 2) xx) ux5 [] hd (by decide +kernel)]
    simp only [mulEq, powEq, valX, eux2, ←pow_mul, ←pow_succ]
  let ux10 : Cfs := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]
  have eux10 : eval x ux10 = x ^ 10 := by
    rw [←reduceAt x d5 (pPow ux5 2) ux10 [] hd (by decide +kernel)]
    simp only [powEq, eux5, ←pow_mul]
  let ux21 : Cfs := [41, 46, 41, 25, 9, 3, 27, 1, 50, 2, 19, 44]
  have eux21 : eval x ux21 = x ^ 21 := by
    rw [←reduceAt x d5 (pMul (pPow ux10 2) xx) ux21 [38, 31, 16, 46, 34, 32, 41, 16, 49, 1]
        hd (by decide +kernel)]
    simp only [mulEq, powEq, valX, eux10, ←pow_mul, ←pow_succ]
  let ux43 : Cfs := [38, 24, 17, 0, 48, 37, 26, 50, 6, 30, 16, 4]
  have eux43 : eval x ux43 = x ^ 43 := by
    rw [←reduceAt x d5 (pMul (pPow ux21 2) xx) ux43 [21, 9, 9, 48, 21, 19, 6, 12, 18, 21,
        23, 28] hd (by decide +kernel)]
    simp only [mulEq, powEq, valX, eux21, ←pow_mul, ←pow_succ]
  let ux87 : Cfs := [28, 13, 13, 36, 44, 5, 4, 41, 12, 24, 12, 23]
  have eux87 : eval x ux87 = x ^ 87 := by
    rw [←reduceAt x d5 (pMul (pPow ux43 2) xx) ux87 [35, 0, 18, 38, 25, 32, 45, 26, 32, 28,
        11, 16] hd (by decide +kernel)]
    simp only [mulEq, powEq, valX, eux43, ←pow_mul, ←pow_succ]
  let ux175 : Cfs := [23, 37, 11, 32, 42, 3, 41, 26, 36, 26, 47, 38]
  have eux175 : eval x ux175 = x ^ 175 := by
    rw [←reduceAt x d5 (pMul (pPow ux87 2) xx) ux175 [42, 7, 16, 1, 50, 49, 51, 49, 51, 31,
        26, 52] hd (by decide +kernel)]
    simp only [mulEq, powEq, valX, eux87, ←pow_mul, ←pow_succ]
  let ux351 : Cfs := [15, 25, 2, 6, 8, 5, 4, 35, 29, 29, 14, 51]
  have eux351 : eval x ux351 = x ^ 351 := by
    rw [←reduceAt x d5 (pMul (pPow ux175 2) xx) ux351 [32, 6, 49, 52, 30, 52, 49, 23, 15,
        16, 22, 13] hd (by decide +kernel)]
    simp only [mulEq, powEq, valX, eux175, ←pow_mul, ←pow_succ]
  let ux702 : Cfs := [39, 49, 20, 48, 51, 28, 17, 22, 30, 10, 51, 17]
  have eux702 : eval x ux702 = x ^ 702 := by
    rw [←reduceAt x d5 (pPow ux351 2) ux702 [6, 38, 7, 25, 12, 26, 14, 15, 50, 34, 4] hd
        (by decide +kernel)]
    simp only [powEq, eux351, ←pow_mul]
  let ux1404 : Cfs := [21, 46, 17, 21, 33, 36, 19, 2, 6, 40, 14, 33]
  have eux1404 : eval x ux1404 = x ^ 1404 := by
    rw [←reduceAt x d5 (pPow ux702 2) ux1404 [33, 50, 5, 48, 26, 49, 27, 30, 46, 48, 24] hd
        (by decide +kernel)]
    simp only [powEq, eux702, ←pow_mul]
  let ux2809 : Cfs := [23, 36, 31, 16, 35, 28, 10, 11, 15, 24, 38, 29]
  have eux2809 : eval x ux2809 = x ^ 2809 := by
    rw [←reduceAt x d5 (pMul (pPow ux1404 2) xx) ux2809 [42, 37, 20, 7, 28, 2, 22, 47, 50,
        28, 13, 29] hd (by decide +kernel)]
    simp only [mulEq, powEq, valX, eux1404, ←pow_mul, ←pow_succ]
  let uf2 : Cfs := [0, 0, 47, 20, 21, 2, 1]
  have euf2 : eval x uf2 = (x ^ 3 + x ^ 2 + 10 * x) ^ 2 := by
    rw [←reduceAt x d5 (pPow rhs 2) uf2 [] hd (by decide +kernel)]
    simp only [powEq, rhsX]
  let uf5 : Cfs := [41, 13, 29, 48, 35, 29, 2, 45, 48, 46, 43, 19]
  have euf5 : eval x uf5 = (x ^ 3 + x ^ 2 + 10 * x) ^ 5 := by
    rw [←reduceAt x d5 (pMul (pPow uf2 2) rhs) uf5 [38, 3, 1, 1] hd (by decide +kernel)]
    simp only [mulEq, powEq, rhsX, euf2, ←pow_mul, ←pow_succ]
  let uf10 : Cfs := [46, 11, 15, 26, 20, 47, 2, 36, 32, 14, 28, 1]
  have euf10 : eval x uf10 = (x ^ 3 + x ^ 2 + 10 * x) ^ 10 := by
    rw [←reduceAt x d5 (pPow uf5 2) uf10 [10, 46, 12, 32, 20, 6, 39, 7, 28, 31, 43] hd (by
        decide +kernel)]
    simp only [powEq, euf5, ←pow_mul]
  let uf21 : Cfs := [49, 30, 38, 12, 11, 46, 17, 35, 42, 12, 48, 9]
  have euf21 : eval x uf21 = (x ^ 3 + x ^ 2 + 10 * x) ^ 21 := by
    rw [←reduceAt x d5 (pMul (pPow uf10 2) rhs) uf21 [48, 8, 18, 33, 39, 7, 18, 26, 2, 15,
        32, 30, 0, 1] hd (by decide +kernel)]
    simp only [mulEq, powEq, rhsX, euf10, ←pow_mul, ←pow_succ]
  let uf43 : Cfs := [40, 26, 26, 7, 8, 7, 28, 36, 19, 10, 46, 16]
  have euf43 : eval x uf43 = (x ^ 3 + x ^ 2 + 10 * x) ^ 43 := by
    rw [←reduceAt x d5 (pMul (pPow uf21 2) rhs) uf43 [50, 18, 3, 8, 47, 42, 46, 23, 14, 50,
        52, 14, 38, 28] hd (by decide +kernel)]
    simp only [mulEq, powEq, rhsX, euf21, ←pow_mul, ←pow_succ]
  let uf87 : Cfs := [39, 24, 13, 28, 34, 33, 8, 5, 35, 28, 22, 41]
  have euf87 : eval x uf87 = (x ^ 3 + x ^ 2 + 10 * x) ^ 87 := by
    rw [←reduceAt x d5 (pMul (pPow uf43 2) rhs) uf87 [9, 11, 32, 50, 17, 24, 2, 23, 42, 46,
        4, 48, 15, 44] hd (by decide +kernel)]
    simp only [mulEq, powEq, rhsX, euf43, ←pow_mul, ←pow_succ]
  let uf175 : Cfs := [9, 19, 40, 11, 46, 46, 37, 48, 34, 28, 43, 4]
  have euf175 : eval x uf175 = (x ^ 3 + x ^ 2 + 10 * x) ^ 175 := by
    rw [←reduceAt x d5 (pMul (pPow uf87 2) rhs) uf175 [51, 25, 33, 34, 44, 38, 6, 23, 13,
        3, 3, 6, 47, 38] hd (by decide +kernel)]
    simp only [mulEq, powEq, rhsX, euf87, ←pow_mul, ←pow_succ]
  let uf351 : Cfs := [14, 52, 7, 19, 17, 30, 44, 50, 45, 5, 17, 8]
  have euf351 : eval x uf351 = (x ^ 3 + x ^ 2 + 10 * x) ^ 351 := by
    rw [←reduceAt x d5 (pMul (pPow uf175 2) rhs) uf351 [44, 33, 13, 5, 18, 18, 18, 8, 8,
        36, 8, 15, 31, 16] hd (by decide +kernel)]
    simp only [mulEq, powEq, rhsX, euf175, ←pow_mul, ←pow_succ]
  let uf702 : Cfs := [46, 35, 50, 52, 25, 41, 33, 48, 47, 33, 11, 40]
  have euf702 : eval x uf702 = (x ^ 3 + x ^ 2 + 10 * x) ^ 702 := by
    rw [←reduceAt x d5 (pPow uf351 2) uf702 [51, 39, 5, 39, 42, 28, 38, 30, 40, 16, 11] hd
        (by decide +kernel)]
    simp only [powEq, euf351, ←pow_mul]
  let uf1404 : Cfs := [32, 36, 12, 48, 3, 25, 22, 23, 20, 20, 12]
  have euf1404 : eval x uf1404 = (x ^ 3 + x ^ 2 + 10 * x) ^ 1404 := by
    rw [←reduceAt x d5 (pPow uf702 2) uf1404 [45, 48, 21, 25, 35, 5, 13, 35, 37, 45, 10] hd
        (by decide +kernel)]
    simp only [powEq, euf702, ←pow_mul]
  have r0 := reduceAt x d5 (pSub (pMul [7, 51, 24, 45, 20, 6, 22, 44, 26, 16, 33, 49] rhs)
      [1]) [] [41, 45, 49] hd (by decide +kernel)
  have r1 := reduceAt x d5 (pSub (pMul (pMul [4] rhs) (pAdd (pAdd ux2809 (pMul [2] xx))
      [1])) (pPow (pAdd (pAdd (pMul [3] (pPow xx 2)) (pMul [2] xx)) [10]) 2)) [] [19, 16, 10]
      hd (by decide +kernel)
  have r2 := reduceAt x d5 (pSub (pMul (pMul [2] rhs) (pAdd uf1404 [1])) (pMul (pAdd (pAdd
      (pMul [3] (pPow xx 2)) (pMul [2] xx)) [10]) (pSub xx ux2809))) [] [4, 5]
      hd (by decide +kernel)
  simp only [subEq, mulEq, powEq, addEq, valX, rhsX, eval, map_ofNat, map_one, add_zero,
      mul_zero, eux2809, euf1404] at r0 r1 r2
  refine ⟨?_, sub_eq_zero.mp r1, sub_eq_zero.mp r2⟩
  intro he; rw [he, mul_zero, zero_sub] at r0; exact (neg_ne_zero.mpr one_ne_zero) r0
private lemma powers {x y : K} (h : (E K).toAffine.Nonsingular x y) :
    let f := x ^ 3 + x ^ 2 + 10 * x
    y ^ 2 = f ∧ y ^ 53 = y * f ^ 26 ∧ y ^ 2809 = y * f ^ 1404 := by
  have yy : y ^ 2 = x ^ 3 + x ^ 2 + 10 * x := by simpa [Affine.equation_iff] using h.1
  refine ⟨yy, ?_, ?_⟩ <;> rw [←yy, ←pow_mul] <;> ring
private lemma secantY {u v d n m Y z x : K} (hd : d ≠ 0) (hm : m = u * n / d)
    (hY : Y = u * v) (h : d * (v + 1) = n * (x - z)) : -(m * (z - x) + u) - 0 * z - 0 = Y := by
  rw [hm, hY]; field_simp [hd]; linear_combination -u * h
private lemma tangentY {u v n m Y z x f : K} (hu : u ≠ 0) (h2 : (2 : K) ≠ 0)
    (hm : m = n / (2 * u)) (hY : Y = u * v) (hf : u ^ 2 = f) (h : 2 * f * (v + 1) = n * (x
        - z)) : -(m * (z - x) + u) - 0 * z - 0 = Y := by
  rw [hm, hY]; field_simp [hu, h2]; linear_combination -h - 2 * (v + 1) * hf
private lemma geom3 [Algebra F K] [DecidableEq K] {x y : K}
    (h : (E K).toAffine.Nonsingular x y) (h1 : (E K).toAffine.Nonsingular (x ^ 53) (y ^ 53))
    (h2 : (E K).toAffine.Nonsingular (x ^ 2809) (y ^ 2809)) (kill : (3 : ℕ) • Point.some x
        y h = 0) :
    Point.some x y h - Point.some _ _ h1 = Point.some _ _ h2 := by
  obtain ⟨hx, A, B⟩ := frob3 x (torsionRoot h 3 (Or.inl rfl) kill)
  let V := (E K).toAffine; let X := x ^ 53; let Z := x ^ 2809; let f := x ^ 3 + x ^ 2 + 10 * x
  let n := 1 + f ^ 26; let d := x - X; let m := y * n / d
  obtain ⟨yy, yp, ypp⟩ := powers h
  have nz : d ≠ 0 := sub_ne_zero.mpr hx
  change d ^ 2 * (Z + x + X + 1) = n ^ 2 * f at A
  change d * (f ^ 1404 + 1) = n * (x - Z) at B
  change y ^ 2 = f at yy
  change y ^ 53 = y * f ^ 26 at yp
  change y ^ 2809 = y * f ^ 1404 at ypp
  have sl : V.slope x X y (V.negY X (y ^ 53)) = m := by
    rw [Affine.slope_of_X_ne hx]; dsimp only [m, n, d, Affine.negY, V, E]; rw [yp]; ring
  have ex : V.addX x X (V.slope x X y (V.negY X (y ^ 53))) = Z := by
    rw [sl]
    change m ^ 2 + 0 * m - 1 - x - X = Z
    unfold m
    field_simp [nz]
    linear_combination n ^ 2 * yy - A
  have ey : V.addY x X y (V.slope x X y (V.negY X (y ^ 53))) = y ^ 2809 := by
    rw [Affine.addY, Affine.negAddY, ex, sl]; change -(m * (Z - x) + y) - 0 * Z - 0 = y ^ 2809
    exact secantY nz rfl ypp B
  rw [sub_eq_add_neg, Point.neg_some, Point.add_of_X_ne hx]
  simpa only [Point.some.injEq] using And.intro ex ey
private lemma geom5 [Algebra F K] [DecidableEq K] {x y : K}
    (h : (E K).toAffine.Nonsingular x y) (h2 : (E K).toAffine.Nonsingular (x ^ 2809) (y ^ 2809))
    (kill : (5 : ℕ) • Point.some x y h = 0) : (2 : ℕ) • Point.some x y h = Point.some _ _ h2 := by
  obtain ⟨hf, A, B⟩ := frob5 x (torsionRoot h 5 (Or.inr rfl) kill)
  let V := (E K).toAffine; let f := x ^ 3 + x ^ 2 + 10 * x; let n := 3 * x ^ 2 + 2 * x + 10
  let Z := x ^ 2809; let m := n / (2 * y)
  obtain ⟨yy, _, ypp⟩ := powers h
  change y ^ 2 = f at yy; change y ^ 2809 = y * f ^ 1404 at ypp
  change 4 * f * (Z + 2 * x + 1) = n ^ 2 at A; change 2 * f * (f ^ 1404 + 1) = n * (x - Z) at B
  have two : (2 : K) ≠ 0 := by
    simpa only [map_ofNat, map_zero] using (algebraMap F K).injective.ne (by decide : (2 : F) ≠ 0)
  change f ≠ 0 at hf
  have hy : y ≠ 0 := fun e => hf (by rw [←yy, e, zero_pow (by decide)])
  have negy : V.negY x y = -y := by simp [Affine.negY, V]
  have ne : y ≠ V.negY x y := by
    rw [negy]; intro e; apply (mul_ne_zero two hy); linear_combination e
  have sl : V.slope x x y y = m := by
    rw [Affine.slope_of_Y_ne rfl ne, negy]
    change (3 * x ^ 2 + 2 * 1 * x + 10 - 0 * y) / (y- -y) = n / (2 * y)
    unfold n
    congr 1 <;> ring
  have ex : V.addX x x (V.slope x x y y) = Z := by
    rw [sl]
    change m ^ 2 + 0 * m - 1 - x - x = Z
    unfold m
    field_simp [hy, two]
    linear_combination -A - 4 * (Z + 2 * x + 1) * yy
  have ey : V.addY x x y (V.slope x x y y) = y ^ 2809 := by
    rw [Affine.addY, Affine.negAddY, ex, sl]; change -(m * (Z - x) + y) - 0 * Z - 0 = y ^ 2809
    exact tangentY hy two rfl ypp yy B
  rw [two_nsmul, Point.add_self_of_Y_ne ne]; simpa only [Point.some.injEq] using And.intro ex ey
private def xy {F : Type*} [Field F] {W : WeierstrassCurve F} : W.toAffine.Point → Option (F × F)
  | .zero => none
  | .some x y _ => some (x, y)
private def op {F : Type*} [Field F] [DecidableEq F] (W : WeierstrassCurve F) :
    Option (F × F) → Option (F × F) → Option (F × F)
  | none, P => P
  | P, none => P
  | some (x, y), some (z, w) => if x = z ∧ y = W.toAffine.negY z w then none else
    let m := W.toAffine.slope x z y w
    some (W.toAffine.addX x z m, W.toAffine.addY x z y m)
private lemma xyAdd {F : Type*} [Field F] [DecidableEq F] {W : WeierstrassCurve F}
    (P Q : W.toAffine.Point) : xy (P + Q) = op W (xy P) (xy Q) := by
  cases P with
  | zero => change xy (0 + Q) = _; rw [zero_add]; rfl
  | some x y h => cases Q with
    | zero => change xy ((Affine.Point.some x y h) + 0) = _; rw [add_zero]; rfl
    | some z w h' =>
      by_cases e : x = z ∧ y = W.toAffine.negY z w
      · rw [Affine.Point.add_of_Y_eq e.1 e.2]; simp only [xy, op, ite_eq_left e]
      · rw [Affine.Point.add_some e]; simp only [xy, op, ite_eq_right e]
private def multiple {F : Type*} [Field F] [DecidableEq F] (W : WeierstrassCurve F)
    (P : Option (F × F)) : ℕ → Option (F × F)
  | 0 => none
  | n + 1 => op W (multiple W P n) P
private lemma xyMul {F : Type*} [Field F] [DecidableEq F] {W : WeierstrassCurve F}
    (P : W.toAffine.Point) (n : ℕ) : xy (n • P) = multiple W (xy P) n := by
  induction n with
  | zero => simp [multiple, xy]
  | succ n h => rw [succ_nsmul, xyAdd, h]; rfl
private instance smoothE : (E F).IsElliptic := ⟨isUnit_iff_ne_zero.mpr (by decide +kernel)⟩
private instance smoothE' : (E' F).IsElliptic := ⟨isUnit_iff_ne_zero.mpr (by decide +kernel)⟩
private lemma ci {W : WeierstrassCurve F} : Function.Injective (xy (W := W)) := by
  intro P Q; cases P <;> cases Q <;> simp [xy, Point.some.injEq]
private def num (c b : F) := (Finset.univ.filter (fun z : F × F => z.2 ^ 2 = z.1 ^ 3 + c *
    z.1 ^ 2 + b * z.1)).card
private lemma size (c b : F) (V : WeierstrassCurve F) [V.IsElliptic] (hc : V = ⟨0, c, 0, b, 0⟩) :
    Nat.card V.toAffine.Point = num c b + 1 := by
  classical
  rw [Affine.natCard_point_eq_natCard_affineSolutions_add_one, Nat.card_eq_fintype_card]
  apply congrArg (· + 1)
  have eq : {v : F × F // V.toAffine.Equation v.1 v.2} ≃ {v : F × F // v.2 ^ 2 = v.1 ^ 3 +
      c * v.1 ^ 2 + b * v.1} :=
    Equiv.subtypeEquivRight fun _ => by simp [hc, Affine.equation_iff]
  rw [Fintype.card_congr eq, Fintype.card_subtype]; rfl
private def P₀ : (E F).toAffine.Point := Point.mk (x := 3) (y := 15) (by
    rw [Affine.equation_iff]; decide +kernel)
private def Q₀ : (E' F).toAffine.Point := Point.mk (x := 1) (y := 15) (by
    rw [Affine.equation_iff]; decide +kernel)
private def T₀ : (E' F).toAffine.Point := Point.mk (x := 0) (y := 0) (by
    rw [Affine.equation_iff]; decide +kernel)
private def sourceGrid (i : Fin 64) := multiple (E F) (some (3, 15)) i.val
private def targetGrid (i : Fin 32 × Fin 2) := op (E' F) (multiple (E' F) (some (1, 15)) i.1.val)
  (multiple (E' F) (some (0, 0)) i.2.val)
private lemma groupChecks : Function.Bijective (fun i : Fin 64 => i.val • P₀) ∧
    Function.Bijective (fun i : Fin 32 × Fin 2 => i.1.val • Q₀ + i.2.val • T₀) := by
  have g (i : Fin 64) : xy (i.val • P₀) = sourceGrid i := xyMul ..
  have h (i : Fin 32 × Fin 2) : xy (i.1.val • Q₀ + i.2.val • T₀) = targetGrid i := by
    rw [xyAdd, xyMul, xyMul]; rfl
  have inject1 := (by decide +kernel : ∀ i j : Fin 64, sourceGrid i = sourceGrid j → i = j)
  have inject2 := (by decide +kernel : ∀ i j : Fin 32 × Fin 2, targetGrid i = targetGrid j → i = j)
  have card1 := (size 1 10 (E F) rfl).trans (by decide +kernel : num 1 10 + 1 = 64)
  have card2 := (size (-2) (-39) (E' F) rfl).trans (by decide +kernel : num (-2) (-39) + 1 = 64)
  have sur {A B : Type} [Finite A] [Finite B] (f : A → B) (inj : Function.Injective f)
      (card : Nat.card A = Nat.card B) : Function.Bijective f := by
    classical
    let fiA := Fintype.ofFinite A; let fiB := Fintype.ofFinite B
    exact (Fintype.bijective_iff_injective_and_card f).mpr ⟨inj, by simpa
        [Nat.card_eq_fintype_card] using card⟩
  constructor
  · refine sur (fun i : Fin 64 => i.val • P₀) ?_ (by rw [card1]; simp)
    intro i j e; exact inject1 _ _ ((g i).symm.trans ((congrArg xy e).trans (g j)))
  · refine sur (fun i : Fin 32 × Fin 2 => i.1.val • Q₀ + i.2.val • T₀) ?_ (by rw [card2]; simp)
    intro i j e; exact inject2 _ _ ((h i).symm.trans ((congrArg xy e).trans (h j)))
private lemma degreeTwo : ∃ φ : (E F).Isogeny (E' F),
    let x := genericX (E F) F; let y := genericY (E F) F
    φ.point.xc = x + 1 + 10 / x ∧ φ.point.yc = (1 - 10 / x ^ 2) * y := by
  let L := (E F).toAffine.FunctionField
  let v := (E F).valuationAtInfinity
  let x : L := genericX (E F) F; let y : L := genericY (E F) F
  have vx : 1 < v x := by
    rw [show v x = WithZero.exp 2 from (E F).valuationAtInfinity_affineX,
        ←WithZero.exp_zero, WithZero.exp_lt_exp]
    norm_num
  have xn : x ≠ 0 := by intro e; rw [e, map_zero] at vx; exact (not_lt_of_ge zero_le_one) vx
  have vt : v (10 : L) = 1 := by
    simpa only [map_ofNat] using (E F).valuationAtInfinity_algebraMap_constant (by decide :
        (10 : F) ≠ 0)
  have v1 : v (x + 1) = v x := v.map_add_eq_of_lt_left (by rwa [map_one])
  have vv : v (x + 1 + 10 / x) = v x := by
    rw [v.map_add_eq_of_lt_left, v1]
    rw [Valuation.map_div, vt, v1]
    exact ((div_lt_one₀ (zero_lt_one.trans vx)).mpr vx).trans vx
  have bs (alg : Algebra F L) : @Affine.baseChange F _ (E F) L _ alg = (E L).toAffine := by
    ext <;> simp [Affine.baseChange, WeierstrassCurve.baseChange, WeierstrassCurve.map, map_ofNat]
  have bt (alg : Algebra F L) : @Affine.baseChange F _ (E' F) L _ alg = (E' L).toAffine := by
    ext <;> simp [Affine.baseChange, WeierstrassCurve.baseChange, WeierstrassCurve.map, map_ofNat]
  have src {alg : Algebra F L} {a b : L} :
      (@Affine.baseChange F _ (E F) L _ alg).Equation a b ↔
        (E L).toAffine.Equation a b := by
    rw [bs]
  have tgt {alg : Algebra F L} {a b : L} :
      (@Affine.baseChange F _ (E' F) L _ alg).Equation a b ↔
        (E' L).toAffine.Equation a b := by
    rw [bt]
  have eq : (E L).toAffine.Equation x y := src.mp (generic_equation (E F) F)
  have yy : y ^ 2 = x ^ 3 + x ^ 2 + 10 * x := by simpa [Affine.equation_iff] using eq
  have im : (E' L).toAffine.Equation (x + 1 + 10 / x) ((1 - 10 / x ^ 2) * y) := by
    simp only [Affine.equation_iff, E', zero_mul, add_zero]
    rw [mul_pow, yy]
    field_simp [xn]
    ring
  refine ⟨⟨Point.mk (tgt.mpr im), ?_⟩, rfl, rfl⟩
  · exact Or.inr (show 1 < v (x + 1 + 10 / x) from vv ▸ vx)
private lemma moves [Algebra F K] [CharP K 53] [DecidableEq K] (R : (E K).toAffine.Point) :
    ∃ π : (E K).toAffine.Point → (E K).toAffine.Point,
      (∀ P, xy (π P) = (xy P).map (fun (x, y) => (x ^ 53, y ^ 53))) ∧
      (3 • R = 0 → π (π R) = R - π R) ∧ (5 • R = 0 → π (π R) = 2 • R) := by
  have char53 : CharP K 53 := inferInstance
  have ell : (E K).IsElliptic := by
    have v := (algebraMap F K).injective.ne (show (E F).Δ ≠ 0 by decide +kernel)
    exact ⟨isUnit_iff_ne_zero.mpr (by simpa [WeierstrassCurve.Δ, b₂, b₄, b₆, b₈, map_ofNat]
        using v)⟩
  have ns {x y : K} (h : (E K).toAffine.Nonsingular x y) : (E K).toAffine.Nonsingular (x ^
      53) (y ^ 53) := by
    apply equation_iff_nonsingular.mp
    have eq : y ^ 2 = x ^ 3 + x ^ 2 + 10 * x := by simpa [Affine.equation_iff] using h.1
    have qe := congrArg (frobenius K 53) eq
    simpa [Affine.equation_iff, ←frobenius_def, map_ofNat] using qe
  let π : (E K).toAffine.Point → (E K).toAffine.Point := fun P => match P with
    | .zero => .zero | .some x y h => .some (x ^ 53) (y ^ 53) (ns h)
  refine ⟨π, fun P => by cases P <;> rfl, ?_⟩
  cases R with
  | zero =>
    change (_ → (0 : (E K).toAffine.Point) = 0 - 0) ∧ (_ → (0 : (E K).toAffine.Point) = 2 • 0)
    simp
  | some x y h =>
    have hpp : (E K).toAffine.Nonsingular (x ^ 2809) (y ^ 2809) := by
      simpa [←pow_mul] using ns (ns h)
    have pp : π (π (.some _ _ h)) = Point.some _ _ hpp := by
      simp only [π, Point.some.injEq]; constructor <;> rw [←pow_mul]
    rw [pp]
    exact ⟨fun kill => (geom3 h (ns h) hpp kill).symm, fun kill => (geom5 h hpp kill).symm⟩
private lemma sizes : Nat.card (E F).toAffine.Point = 64 ∧ Nat.card (E' F).toAffine.Point = 64 :=
  ⟨(size 1 10 _ rfl).trans (by decide +kernel), (size (-2) (-39) _ rfl).trans (by decide +kernel)⟩
end SchoofPair
open SchoofPair WeierstrassCurve Affine
/-- **Schoof residues for an isogenous pair of order sixty-four over the field of 53 elements.**
The curves $y^2=x^3+x^2+10x$ and $y^2=x^3-2x^2+14x$ are linked by the two-isogeny
with abscissa $x+1+10/x$ and ordinate $(1-10/x^2)y$. On the first curve the square of
Frobenius acts by $1-\pi$ on the three-torsion and by doubling on the five-torsion.
The trace residues modulo two, three and five are $0,2,0$. They determine $-10$ in the
Hasse interval. Both curves have 64 points, but $(3,15)$ generates the first group, while
the second has cyclic factors of orders 32 and two generated by $(1,15)$ and $(0,0)$.
The sixteenth multiple of $(1,15)$ is $(28,0)$.
Source: derived from the counterexample posed as an exercise in Andrew Sutherland,
MIT 18.783 Elliptic Curves, Spring 2021, Problem Set 7, Problem 1(a,b), p. 1,
<https://math.mit.edu/classes/18.783/2021/ProblemSet7.pdf#page=1>. The pair, signed torsion
relations and group generators are derived here. -/
public theorem schoof_residues_and_group_structures_of_the_order_sixty_four_pair :
    letI primeF : Fact (Nat.Prime 53) := ⟨by decide⟩
    let E (K : Type) [Field K] : WeierstrassCurve K := ⟨0, 1, 0, 10, 0⟩
    let W : WeierstrassCurve (ZMod 53) := ⟨0, -2, 0, -39, 0⟩
    let V := E (ZMod 53)
    (∃ (_el : V.IsElliptic) (_el' : W.IsElliptic), ∃ φ : V.Isogeny W,
      let x := genericX V (ZMod 53); let y := genericY V (ZMod 53)
      φ.point.xc = x + 1 + 10 / x ∧ φ.point.yc = (1 - 10 / x ^ 2) * y) ∧
    (∀ (K : Type) [Field K] [Algebra (ZMod 53) K] [CharP K 53] [DecidableEq K],
      ∀ R : (E K).toAffine.Point, ∃ π : (E K).toAffine.Point → (E K).toAffine.Point,
        (∀ P, (match π P with | .zero => none | .some x y _ => some (x, y)) =
          (match P with | .zero => none | .some x y _ => some (x ^ 53, y ^ 53))) ∧
        (3 • R = 0 → π (π R) = R - π R) ∧ (5 • R = 0 → π (π R) = 2 • R)) ∧
    Nat.card V.toAffine.Point = 64 ∧ Nat.card W.toAffine.Point = 64 ∧
        V.toAffine.frobeniusTrace = -10 ∧
    (∀ t : ℤ, -14 ≤ t → t ≤ 14 → t%2 = 0 → t%3 = 2 → t%5 = 0 → t = -10) ∧
    ∃ h : V.toAffine.Nonsingular 3 15, ∃ k : W.toAffine.Nonsingular 1 15,
      ∃ t : W.toAffine.Nonsingular 0 0, let P := Point.some 3 15 h
        let Q := Point.some 1 15 k
        let T := Point.some 0 0 t
        64 • P = 0 ∧ 32 • Q = 0 ∧ 2 • T = 0 ∧ (16 • Q).xc = 28 ∧ (16 • Q).yc = 0 ∧
        Function.Bijective (fun i : Fin 64 => i.val • P) ∧
        Function.Bijective (fun i : Fin 32 × Fin 2 => i.1.val • Q + i.2.val • T) := by
  refine ⟨⟨smoothE, smoothE', degreeTwo⟩, ?_, sizes.1, sizes.2, ?_, by omega, ?_⟩
  · intro K field alg ch dec R; obtain ⟨π, h, h3, h5⟩ := moves R
    refine ⟨π, ?_, h3, h5⟩; intro P; have e := h P
    cases hP : P <;> rw [hP] at e <;> cases hp : π _ <;> rw [hp] at e <;> exact e
  · rw [Affine.frobeniusTrace_eq, Nat.card_zmod, sizes.1]; norm_num
  · refine ⟨_, _, _, ci ?_, ci ?_, ci ?_, ?_, ?_, groupChecks⟩
    · exact (xyMul P₀ 64).trans (by decide +kernel)
    · exact (xyMul Q₀ 32).trans (by decide +kernel)
    · exact (xyMul T₀ 2).trans (by decide +kernel)
    · change (16 • Q₀).xc = 28
      have e : xy (16 • Q₀) = some (28, 0) := (xyMul Q₀ 16).trans (by decide +kernel)
      cases k : 16 • Q₀ <;> rw [k] at e
      · contradiction
      · exact (Prod.mk.inj (Option.some.inj e)).1
    · change (16 • Q₀).yc = 0
      have e : xy (16 • Q₀) = some (28, 0) := (xyMul Q₀ 16).trans (by decide +kernel)
      cases k : 16 • Q₀ <;> rw [k] at e
      · contradiction
      · exact (Prod.mk.inj (Option.some.inj e)).2
end MetaMathlibExt
