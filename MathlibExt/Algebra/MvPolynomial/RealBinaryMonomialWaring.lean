/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Analysis.Calculus.LocalExtr.Polynomial
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Real signed Waring rank of a binary monomial -/

public section
namespace MvPolynomial
namespace RealBinaryWaring
open Finset Function
private abbrev R := Polynomial ℝ
private abbrev F := MvPolynomial (Fin 2) ℝ
private abbrev rep (a b r : ℕ) := ∃ c u v : Fin r → ℝ,
  (X 0 : F) ^ a * X 1 ^ b = ∑ i, C (c i) * (C (u i) * X 0 + C (v i) * X 1) ^ (a + b)

-- Count distinct real roots. Rolle's theorem preserves maximal distinct-root count
-- under differentiation and excludes any common root with the derivative.
private lemma count_le (p : R) : p.roots.toFinset.card ≤ p.natDegree :=
  (Multiset.toFinset_card_le _).trans p.card_roots'

private lemma roll (p : R) (full : p.roots.toFinset.card = p.natDegree) :
    p.derivative.roots.toFinset.card = p.derivative.natDegree := by
  have h := p.card_roots_toFinset_le_derivative
  have le := count_le p.derivative
  rw [full] at h; rw [Polynomial.natDegree_derivative] at le ⊢; omega

private lemma iter_full (p : R) (full : p.roots.toFinset.card = p.natDegree) (k : ℕ) :
    let q := Polynomial.derivative^[k] p
    q.roots.toFinset.card = q.natDegree ∧ q.natDegree = p.natDegree - k := by
  induction k with
  | zero => simpa using full
  | succ k ih =>
    rw [iterate_succ_apply']
    exact ⟨roll _ ih.1, by rw [Polynomial.natDegree_derivative, ih.2]; omega⟩

private lemma no_adjacent (p : R) (hp : p ≠ 0) (full : p.roots.toFinset.card = p.natDegree)
    {k : ℕ} (hk : k ≤ p.natDegree) : ¬ (p.coeff k = 0 ∧ p.coeff (k + 1) = 0) := by
  rintro ⟨c0, c1⟩
  by_cases top : k = p.natDegree
  · rw [top, Polynomial.coeff_natDegree] at c0; exact hp (Polynomial.leadingCoeff_eq_zero.mp c0)
  let q := Polynomial.derivative^[k] p
  obtain ⟨fq, dq⟩ := iter_full p full k
  have qpos : 0 < q.natDegree := by dsimp [q]; omega
  have der : q.derivative ≠ 0 := by simpa using qpos.ne'
  have qr : (0 : ℝ) ∈ q.roots.toFinset := by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots (Polynomial.ne_zero_of_natDegree_gt qpos)]
    change q.eval 0 = 0; rw [← Polynomial.coeff_zero_eq_eval_zero]
    simp [q, Polynomial.coeff_iterate_derivative, c0]
  have dr : (0 : ℝ) ∈ q.derivative.roots.toFinset := by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots der]; change q.derivative.eval 0 = 0
    rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_derivative]
    simp [q, Polynomial.coeff_iterate_derivative, Nat.add_comm 1, c1]
  have little : (q.derivative.roots.toFinset \ q.roots.toFinset).card <
      q.derivative.roots.toFinset.card := by
    apply card_lt_card; apply Finset.ssubset_iff_subset_ne.mpr
    exact ⟨sdiff_subset, fun e ↦ (notMem_sdiff_of_mem_right qr) (e ▸ dr)⟩
  have count := q.card_roots_toFinset_le_card_roots_derivative_sdiff_roots_succ
  have dd := count_le q.derivative
  change q.roots.toFinset.card = q.natDegree at fq
  rw [Polynomial.natDegree_derivative] at dd; omega

private lemma coeff_power (u v : ℝ) (d j : ℕ) :
    ((Polynomial.C u * Polynomial.X + Polynomial.C v : R) ^ d).coeff j =
      (d.choose j : ℝ) * u ^ j * v ^ (d - j) := by
  rw [add_pow, Polynomial.finsetSum_coeff]
  have term (k : ℕ) : (((Polynomial.C u * Polynomial.X : R) ^ k * Polynomial.C v ^ (d - k) *
      (d.choose k : R))).coeff j = if k = j then (d.choose k : ℝ) * u ^ k * v ^ (d - k) else 0 := by
    rw [mul_pow, ← Polynomial.C_pow, ← Polynomial.C_pow, ← Polynomial.C_eq_natCast]
    have eq : (Polynomial.C (u ^ k) * Polynomial.X ^ k * Polynomial.C (v ^ (d - k)) *
        Polynomial.C (d.choose k : ℝ) : R) = Polynomial.C ((d.choose k : ℝ) * u ^ k * v ^ (d - k)) *
          Polynomial.X ^ k := by rw [map_mul, map_mul]; ring
    rw [eq, Polynomial.coeff_C_mul_X_pow]; simp [eq_comm]
  simp_rw [term]; by_cases h : j ≤ d
  · simp [mem_range.mpr (Nat.lt_succ_of_le h)]
  · simp [Nat.choose_eq_zero_of_lt (Nat.not_le.mp h)]

private lemma moment {a b r : ℕ} (c u v : Fin r → ℝ)
    (e : (X 0 : F) ^ a * X 1 ^ b = ∑ i, C (c i) * (C (u i) * X 0 + C (v i) * X 1) ^ (a + b))
    {j : ℕ} (hj : j ≤ a + b) :
    (∑ i, c i * u i ^ j * v i ^ (a + b - j)) =
      if j = a then (↑((a + b).choose a) : ℝ)⁻¹ else 0 := by
  let eval : F →ₐ[ℝ] R := aeval (![Polynomial.X, 1] : Fin 2 → R)
  have p : (Polynomial.X : R) ^ a = ∑ i, Polynomial.C (c i) *
      (Polynomial.C (u i) * Polynomial.X + Polynomial.C (v i)) ^ (a + b) := by
    simpa [eval, map_sum, Polynomial.algebraMap_eq] using congrArg eval e
  have coef := congrArg (fun q : R ↦ q.coeff j) p
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul,
    coeff_power] at coef
  have left : (↑((a + b).choose j) : ℝ) * (∑ i, c i * u i ^ j * v i ^ (a + b - j)) =
      if j = a then 1 else 0 := by
    rw [mul_sum]; convert coef.symm using 1
    · apply sum_congr rfl; intro i _; ring
  have n : (↑((a + b).choose j) : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hj).ne'
  split_ifs with h
  · subst j; rw [ite_eq_left rfl] at left
    exact eq_inv_of_mul_eq_one_left ((mul_comm _ _).trans left)
  · rw [ite_eq_right h] at left; exact (mul_eq_zero.mp left).resolve_left n

-- Evaluate the degree-d homogenization of a univariate test polynomial on each
-- summand. The weighted sum extracts one coefficient of the test polynomial.
private lemma annihilate {a b r : ℕ} (c u v : Fin r → ℝ)
    (e : (X 0 : F) ^ a * X 1 ^ b = ∑ i, C (c i) * (C (u i) * X 0 + C (v i) * X 1) ^ (a + b))
    (p : R) (deg : p.natDegree ≤ a + b)
    (finiteRoots : ∀ i, v i ≠ 0 → p.eval (u i / v i) = 0)
    (infty : ∀ i, v i = 0 → p.coeff (a + b) = 0) : p.coeff a = 0 := by
  let d := a + b
  let hval (i : Fin r) := ∑ j ∈ range (d + 1), p.coeff j * u i ^ j * v i ^ (d - j)
  have z (i) : hval i = 0 := by
    by_cases vi : v i = 0
    · dsimp [hval]; apply sum_eq_zero; intro j hj
      by_cases jd : j = d
      · simp [jd, infty i vi, d]
      · simp [vi, zero_pow (show d - j ≠ 0 by have := mem_range.mp hj; omega)]
    · have value := Polynomial.eval_eq_sum_range' (p := p) (n := d + 1)
        (by dsimp [d]; omega) (u i / v i)
      rw [finiteRoots i vi] at value
      calc hval i = (∑ j ∈ range (d + 1), p.coeff j * (u i / v i) ^ j) * v i ^ d := by
             rw [sum_mul]; apply sum_congr rfl; intro j hj
             have jd : j ≤ d := Nat.le_of_lt_succ (mem_range.mp hj)
             have pow_split : v i ^ d = v i ^ (d - j) * v i ^ j := by
               rw [← pow_add, Nat.sub_add_cancel jd]
             rw [div_pow, pow_split]
             field_simp
           _ = 0 := by rw [← value, zero_mul]
  have h : ∑ i, c i * hval i = p.coeff a * (↑(d.choose a) : ℝ)⁻¹ := by
    simp only [hval, mul_sum]; rw [sum_comm]
    calc _ = ∑ j ∈ range (d + 1), p.coeff j * (∑ i, c i * u i ^ j * v i ^ (d - j)) := by
             apply sum_congr rfl; intro j _; rw [mul_sum]; apply sum_congr rfl; intro i _; ring
         _ = _ := by
           apply Eq.trans (sum_congr rfl fun j hj ↦ congrArg (p.coeff j * ·)
             (moment c u v e (Nat.le_of_lt_succ (mem_range.mp hj))))
           simp [mul_ite, mem_range.mpr (show a < d + 1 by dsimp [d]; omega), d]
  have bin : (↑(d.choose a) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (show a ≤ d by dsimp [d]; omega)).ne'
  simpa [z, bin] using h.symm

private lemma lower {a b r : ℕ} (ha : 0 < a) (hb : 0 < b) (h : rep a b r) : a + b ≤ r := by
  classical
  by_contra! bad
  obtain ⟨c, u, v, e⟩ := h
  let d := a + b
  let s := univ.filter fun i ↦ v i ≠ 0
  let nodes := s.image fun i ↦ u i / v i
  let k := if s = univ then d - 1 else d - 2
  have nle : nodes.card ≤ k := by
    have bound := Finset.card_image_le (s := s) (f := fun i ↦ u i / v i)
    by_cases hs : s = univ
    · simp only [k, ite_eq_left hs]; dsimp [nodes]; rw [hs] at bound ⊢
      simp at bound; dsimp [d]; omega
    · have small := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ s, hs⟩)
      simp only [card_univ, Fintype.card_fin] at small
      dsimp [nodes, k, d]; rw [ite_eq_right hs]; omega
  obtain ⟨t, sub, card⟩ := Infinite.exists_superset_card_eq nodes k nle
  let q : R := Lagrange.nodal t id
  have deg : q.natDegree = k := by simp [q, card]
  have full : q.roots.toFinset.card = q.natDegree := by
    simp [q, Lagrange.nodal, Polynomial.roots_prod_X_sub_C]
  have roots (i) (hi : v i ≠ 0) : q.eval (u i / v i) = 0 :=
    Lagrange.eval_nodal_at_node (v := id)
      (sub (mem_image.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩, rfl⟩))
  have small : k + 1 ≤ d := by dsimp [k, d]; split_ifs <;> omega
  have infdeg (i) (hi : v i = 0) : k + 1 < d := by
    have notin : i ∉ s := by simp [s, hi]
    have proper : s ≠ univ := fun eq ↦ notin (eq ▸ mem_univ _)
    simp [k, proper]; dsimp [d]; omega
  have q0 := annihilate c u v e q (by dsimp [d] at *; omega) roots (fun i hi ↦
    Polynomial.coeff_eq_zero_of_natDegree_lt (by have := infdeg i hi; omega))
  have xdeg : (Polynomial.X * q).natDegree ≤ k + 1 := by
    grw [Polynomial.natDegree_mul_le]; simp [deg]; omega
  have q1 := annihilate c u v e (Polynomial.X * q) (by omega)
    (fun i hi ↦ by simp [roots i hi])
    (fun i hi ↦ Polynomial.coeff_eq_zero_of_natDegree_lt (by have := infdeg i hi; omega))
  let j := a - 1
  have aj : j + 1 = a := by dsimp [j]; omega
  rw [← aj, Polynomial.coeff_X_mul] at q1
  have jk : j ≤ q.natDegree := by rw [deg]; dsimp [j, k, d]; split_ifs <;> omega
  exact no_adjacent q Lagrange.nodal_ne_zero full jk ⟨q1, aj ▸ q0⟩

private lemma upper {a b : ℕ} (hb : 0 < b) : rep a b (a + b) := by
  classical
  let d := a + b
  let node (i : Fin d) : ℝ := i.val
  let q : R := Lagrange.nodal univ node
  have deg : q.natDegree = d := by simp [q]
  have full : q.roots.toFinset.card = d := by
    have eq : q.roots = univ.val.map node := by
      dsimp [q, Lagrange.nodal]; rw [Polynomial.roots_prod]; · simp
      exact prod_ne_zero_iff.mpr fun i _ ↦ Polynomial.X_sub_C_ne_zero _
    have injNode : Injective node := by
      intro i j h; apply Fin.ext; dsimp [node] at h; exact_mod_cast h
    have distinct : q.roots.toFinset = univ.image node := by
      ext x; rw [eq, Multiset.mem_toFinset, Multiset.mem_map, mem_image]; rfl
    rw [distinct, card_image_of_injective _ injNode, card_univ, Fintype.card_fin]
  obtain ⟨derRoots, derDeg⟩ := iter_full q (full.trans deg.symm) a
  have positive : 0 < (Polynomial.derivative^[a] q).roots.toFinset.card := by
    rw [derRoots, derDeg, deg]; omega
  obtain ⟨t, ht⟩ := card_pos.mp positive
  have vanish : ((Polynomial.taylor t) q).coeff a = 0 := by
    have root := Polynomial.isRoot_of_mem_roots (Multiset.mem_toFinset.mp ht)
    rw [Polynomial.taylor_coeff]; change (Polynomial.derivative^[a] q).eval t = 0 at root
    rw [← Polynomial.factorial_smul_hasseDeriv] at root
    simpa [Polynomial.eval_smul, nsmul_eq_mul, Nat.factorial_ne_zero] using root
  let Q := (Polynomial.taylor t) q
  let z (i : Fin d) : ℝ := node i - t
  have mon : Q.Monic := by change Q.leadingCoeff = 1; simp [Q, q, Lagrange.nodal_monic.leadingCoeff]
  have degree : Q.natDegree = d := by simp [Q, deg]
  have at_nodes (i) : Q.eval (z i) = 0 := by
    dsimp [Q, Polynomial.taylor_apply, z]
    simp [Polynomial.eval_comp, q, Lagrange.eval_nodal_at_node]
  have inj : Injective z := by
    intro i j h; have eq : node i = node j := sub_left_inj.mp h
    dsimp [node] at eq; apply Fin.ext; exact_mod_cast eq
  let weight (i : Fin d) := (Lagrange.basis univ z i).coeff a
  have quad (p : R) (le : p.natDegree ≤ d) : p.coeff a = ∑ i, weight i * p.eval (z i) := by
    let h := p - Polynomial.C (p.coeff d) * Q
    have hdeg : h.degree < (d : WithBot ℕ) := by
      apply (Polynomial.degree_lt_iff_coeff_zero _ _).mpr; intro k hk
      change (p - Polynomial.C (p.coeff d) * Q).coeff k = 0
      rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul]
      rcases eq_or_lt_of_le hk with rfl | gt
      · rw [← degree, mon.coeff_natDegree, mul_one, sub_self]
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < k),
          Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : Q.natDegree < k)]; ring
    have interp := Lagrange.eq_interpolate (s := univ) inj.injOn (by simpa using hdeg)
    have coef := congrArg (fun f : R ↦ f.coeff a) interp
    simpa [h, weight, Lagrange.interpolate_apply, Polynomial.finsetSum_coeff, vanish, Q,
      Polynomial.coeff_C_mul, at_nodes, mul_comm] using coef
  let N : ℝ := (a + b).choose a
  have nz : N ≠ 0 := by dsimp [N]; exact_mod_cast (Nat.choose_pos (show a ≤ a + b by omega)).ne'
  refine ⟨fun i ↦ weight i / N, z, fun _ ↦ 1, ?_⟩
  apply MvPolynomial.funext; intro w
  let H : R := (Polynomial.C (w 0) * Polynomial.X + Polynomial.C (w 1)) ^ (a + b)
  have hdeg : H.natDegree ≤ d := by
    dsimp [H]; grw [Polynomial.natDegree_pow_le, Polynomial.natDegree_add_le,
      Polynomial.natDegree_mul_le]; simp [d]
  have form := quad H hdeg
  rw [show H.coeff a = _ from coeff_power _ _ _ _, Nat.add_sub_cancel_left] at form
  simp only [MvPolynomial.eval_mul, MvPolynomial.eval_pow, MvPolynomial.eval_X,
    MvPolynomial.eval_C, MvPolynomial.eval_sum]
  calc _ = (N * w 0 ^ a * w 1 ^ b) / N := by field_simp
       _ = _ := by
         change (↑((a + b).choose a) * w 0 ^ a * w 1 ^ b) / N = _
         rw [form, Finset.sum_div]; apply sum_congr rfl; intro i _
         simp [H, Polynomial.eval_pow, MvPolynomial.eval_add, MvPolynomial.eval_mul]; ring

end RealBinaryWaring

open RealBinaryWaring in
/-- **The real Waring rank of a binary monomial.** For positive integers $a,b$, the least
number of signed real multiples of $(a+b)$th powers of real homogeneous linear forms that
sum to $x^ay^b$ is $a+b$. The coefficients multiplying the powers may be positive or negative.

Source: G. Blekherman and R. Sinn, *Real Rank with Respect to Varieties*, Linear Algebra Appl.
505 (2016), 344–360, [DOI](https://doi.org/10.1016/j.laa.2016.04.035), read in
[arXiv:1511.07044v1](https://arxiv.org/pdf/1511.07044v1), introduction p. 1 for real
projective rank and §2, Definition 2.1 and Theorem 2.2, p. 8. For $a+b\ge3$ this is the
hyperbolic binary monomial case; they credit the hyperbolic-to-maximal-rank direction to
Reznick [16, Corollary 4.11] (not read). The quadratic case $xy$ is proved here. -/
theorem isLeast_real_waring_binary_monomial (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    IsLeast {r : ℕ | ∃ c u v : Fin r → ℝ,
      (X 0 : MvPolynomial (Fin 2) ℝ) ^ a * X 1 ^ b =
        ∑ i, C (c i) * (C (u i) * X 0 + C (v i) * X 1) ^ (a + b)} (a + b) := by
  exact ⟨upper hb, fun _ h ↦ lower ha hb h⟩

end MvPolynomial
