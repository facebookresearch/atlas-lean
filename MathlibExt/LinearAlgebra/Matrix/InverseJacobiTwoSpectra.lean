/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.Basic.Real.Basic
import MathlibExt.LinearAlgebra.Matrix.BorderedDeterminant
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith

/-! # Inverse Jacobi reconstruction from two strictly interlacing spectra

Polynomial division peels off the bottom diagonal entry and the square of the bottom
subdiagonal entry. Strict alternation supplies the roots of the next principal block and
makes that square positive. Repeating this step recovers the matrix in its original order.
-/

public section

open Finset Polynomial

namespace Matrix
namespace InverseJacobi

private noncomputable abbrev poly {n : ℕ} (a : Fin n → ℝ) : ℝ[X] := ∏ i, (X - C (a i))
private lemma monic {n : ℕ} (a : Fin n → ℝ) : (poly a).Monic := monic_prod_X_sub_C _ _
private lemma nd {n : ℕ} (a : Fin n → ℝ) : (poly a).natDegree = n := by
  rw [poly, natDegree_prod_of_monic _ _ (fun i _ ↦ monic_X_sub_C (a i))]; simp
private lemma deg {n : ℕ} (a : Fin n → ℝ) : (poly a).degree = n := by
  rw [degree_eq_natDegree (monic a).ne_zero, nd]
private lemma valPoly {n : ℕ} (a : Fin n → ℝ) (x : ℝ) : (poly a).eval x = ∏ i, (x - a i) := by
  simp [poly, eval_prod]
private lemma root {n : ℕ} (a : Fin n → ℝ) (i : Fin n) : (poly a).eval (a i) = 0 := by
  rw [valPoly]; exact prod_eq_zero (mem_univ i) (sub_self _)

private abbrev inter {n : ℕ} (a : Fin n → ℝ) (b : Fin (n + 1) → ℝ) :=
  ∀ i, b i.castSucc < a i ∧ a i < b i.succ

private lemma between {n : ℕ} {a : Fin (n + 1) → ℝ} {b : Fin (n + 2) → ℝ} (h : inter a b) :
    ∃ (d e : ℝ) (z : Fin n → ℝ), 0 < e ∧ inter z a ∧
      poly b = (X - C d) * poly a - C (e ^ 2) * poly z := by
  classical
  let P := poly a
  let Q := poly b
  let R := -(Q %ₘ P)
  have hPP : P.Monic := monic a
  have hQQ : Q.Monic := monic b
  have remdeg : R.degree < P.degree := by simpa [R] using degree_modByMonic_lt Q hPP
  have quo : (Q /ₘ P).Monic := by
    have hle : P.degree ≤ Q.degree := by
      rw [show P.degree = _ from deg a, show Q.degree = _ from deg b]
      exact_mod_cast Nat.le_succ (n + 1)
    rw [Monic, leadingCoeff_divByMonic_of_monic hPP hle]; exact hQQ
  have hquot := quo.eq_X_add_C (by rw [natDegree_divByMonic _ hPP, nd, nd]; omega)
  let d := -(Q /ₘ P).coeff 0
  have base : Q = (X - C d) * P - R := by
    have hd : X - C d = Q /ₘ P := by
      calc X - C d = X + C ((Q /ₘ P).coeff 0) := by simp [d]
           _ = _ := hquot.symm
    rw [hd]
    dsimp only [R]; linear_combination -(modByMonic_add_div Q P)
  have atA (i : Fin (n + 1)) : R.eval (a i) = -(Q.eval (a i)) := by
    have eq := congrArg (Polynomial.eval (a i)) base
    simp only [eval_sub, eval_mul, show P.eval (a i) = 0 from root a i, mul_zero, zero_sub] at eq
    linear_combination eq
  have mb : StrictMono b := Fin.strictMono_iff_lt_succ.mpr fun i ↦ (h i).1.trans (h i).2
  have ma : StrictMono a := Fin.strictMono_iff_lt_succ.mpr fun i ↦
    (h i.castSucc).2.trans (h i.succ).1
  have adjacent (i : Fin n) : a i.castSucc < a i.succ := ma (Nat.lt_succ_self i.val)
  -- Precisely one large root separates consecutive small roots. That factor changes
  -- sign across the gap; every other pair of factors has positive product.
  have sign (i : Fin n) : R.eval (a i.castSucc) * R.eval (a i.succ) < 0 := by
    rw [atA, atA, neg_mul_neg, valPoly, valPoly, ← prod_mul_distrib]
    let mid := i.castSucc.succ
    let g (j : Fin (n + 2)) := (a i.castSucc - b j) * (a i.succ - b j)
    change (∏ j, g j) < 0
    rw [← mul_prod_erase univ g (mem_univ mid)]
    apply mul_neg_of_neg_of_pos
    · exact mul_neg_of_neg_of_pos (sub_neg.mpr (h i.castSucc).2) (sub_pos.mpr (h i.succ).1)
    · apply prod_pos; intro j hj
      rcases lt_or_gt_of_ne (ne_of_mem_erase hj) with lt | gt
      · have hle : j ≤ i.castSucc.castSucc := by
          change j.val ≤ i.val; change j.val < i.val + 1 at lt; omega
        have e := (mb.monotone hle).trans_lt (h i.castSucc).1
        exact mul_pos (sub_pos.mpr e) (sub_pos.mpr (e.trans (adjacent i)))
      · have hle : i.succ.succ ≤ j := by
          change i.val + 1 + 1 ≤ j.val; change i.val + 1 < j.val at gt; omega
        have e := (h i.succ).2.trans_le (mb.monotone hle)
        exact mul_pos_of_neg_of_neg (sub_neg.mpr ((adjacent i).trans e)) (sub_neg.mpr e)
  have roots (i : Fin n) : ∃ x ∈ Set.Ioo (a i.castSucc) (a i.succ), R.eval x = 0 := by
    have lt := (adjacent i).le
    rcases mul_neg_iff.mp (sign i) with ⟨hp, hn⟩ | ⟨hn, hp⟩
    · exact intermediate_value_Ioo' lt R.continuous.continuousOn
        (show 0 ∈ Set.Ioo _ _ from ⟨hn, hp⟩)
    · exact intermediate_value_Ioo lt R.continuous.continuousOn (show 0 ∈ Set.Ioo _ _ from ⟨hn, hp⟩)
  choose z hz he using roots
  have mz : StrictMono z := by
    intro i j hij
    have hle : i.succ ≤ j.castSucc := by exact hij
    exact (hz i).2.trans_le ((ma.monotone hle).trans (hz j).1.le)
  have dv : poly z ∣ R := Fintype.prod_dvd_of_coprime (pairwise_coprime_X_sub_C mz.injective)
    (fun i ↦ dvd_iff_isRoot.mpr (he i))
  have rdeg : R.natDegree ≤ n := by
    by_cases hr : R = 0
    · simp [hr]
    rw [degree_eq_natDegree hr, show P.degree = _ from deg a] at remdeg
    exact Nat.le_of_lt_succ (WithBot.coe_lt_coe.mp remdeg)
  have hr := eq_mul_leadingCoeff_of_monic_of_dvd_of_natDegree_le (monic z) dv
    (by simpa [nd] using rdeg)
  let last := a (Fin.last n)
  have pos : 0 < R.eval last := by
    rw [show R.eval last = -Q.eval last from atA _, valPoly, Fin.prod_univ_castSucc, neg_pos]
    apply mul_neg_of_pos_of_neg
    · apply prod_pos; intro j _
      have le := mb.monotone (Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last j))
      exact sub_pos.mpr (le.trans_lt (h (Fin.last n)).1)
    · exact sub_neg.mpr (h (Fin.last n)).2
  have pz : 0 < (poly z).eval last := by
    rw [valPoly]; apply prod_pos; intro j _
    exact sub_pos.mpr ((hz j).2.trans_le (ma.monotone (Fin.le_last _)))
  have lc : 0 < R.leadingCoeff := by
    have eq := congrArg (Polynomial.eval last) hr
    rw [eval_mul, eval_C] at eq; rw [eq] at pos; exact pos_of_mul_pos_right pos pz.le
  refine ⟨d, Real.sqrt R.leadingCoeff, z, Real.sqrt_pos.mpr lc, hz, ?_⟩
  rw [Real.sq_sqrt lc.le, mul_comm (C _), ← hr]; exact base

private abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ
private abbrev head {n : ℕ} (J : Mat (n + 1)) : Mat n := J.submatrix Fin.castSucc Fin.castSucc
private abbrev shape {n : ℕ} (J : Mat (n + 1)) := J.IsSymm ∧
  (∀ i j, i.val + 1 < j.val → J i j = 0) ∧ ∀ i : Fin n, 0 < J i.succ i.castSucc

private noncomputable def border {n : ℕ} (K : Mat (n + 1)) (d e : ℝ) : Mat (n + 2) :=
  of fun i j ↦ Fin.lastCases (Fin.lastCases d (fun s ↦ if s = Fin.last n then e else 0) j)
    (fun r ↦ Fin.lastCases (if r = Fin.last n then e else 0) (fun s ↦ K r s) j) i

private lemma border_head {n : ℕ} (K : Mat (n + 1)) (d e : ℝ) : head (border K d e) = K := by
  ext i j; simp [head, border]

private lemma shape_head {n : ℕ} {J : Mat (n + 2)} (h : shape J) : shape (head J) :=
  ⟨h.1.submatrix _, fun i j hlt ↦ h.2.1 i.castSucc j.castSucc hlt, fun i ↦ h.2.2 i.castSucc⟩

private lemma shape_border {n : ℕ} {K : Mat (n + 1)} (h : shape K) {d e : ℝ} (he : 0 < e) :
    shape (border K d e) := by
  refine ⟨?_, ?_, ?_⟩
  · ext i j; refine Fin.lastCases ?_ (fun r ↦ ?_) i <;> refine Fin.lastCases ?_ (fun t ↦ ?_) j
    all_goals simp [border, transpose_apply, h.1.apply]
  · intro i j; refine Fin.lastCases ?_ (fun r ↦ ?_) i <;> refine Fin.lastCases ?_ (fun t ↦ ?_) j
    all_goals simp only [border, of_apply, Fin.lastCases_last, Fin.lastCases_castSucc,
      Fin.val_castSucc, Fin.val_last]
    · omega
    · have := t.isLt; omega
    · intro lt; have hn : r ≠ Fin.last n := fun eq ↦ by subst r; simp at lt
      simp [hn]
    · exact h.2.1 r t
  · intro i; refine Fin.lastCases ?_ (fun t ↦ ?_) i
    · simpa [border] using he
    · change 0 < border K d e t.succ.castSucc t.castSucc.castSucc
      have eq := congrArg (fun T : Mat (n + 1) ↦ 0 < T t.succ t.castSucc) (border_head K d e)
      exact eq.mpr (h.2.2 t)

private lemma reconstruct {n : ℕ} {J : Mat (n + 2)} (h : shape J) :
    J = border (head J) (J (Fin.last _) (Fin.last _)) (J (Fin.last _) (Fin.last n).castSucc) := by
  have lastcol (r : Fin (n + 1)) : J r.castSucc (Fin.last _) =
      (if r = Fin.last n then J (Fin.last _) (Fin.last n).castSucc else 0) := by
    by_cases eq : r = Fin.last n
    · subst r; simpa using h.1.apply (Fin.last (n + 1)) (Fin.last n).castSucc
    · have lt := Fin.lt_last_iff_ne_last.mpr eq
      rw [ite_eq_right eq]; apply h.2.1
      change r.val + 1 < n + 1; exact Nat.succ_lt_succ lt
  ext i j; refine Fin.lastCases ?_ (fun r ↦ ?_) i <;> refine Fin.lastCases ?_ (fun t ↦ ?_) j
  · simp [border]
  · simpa [border] using (h.1.apply _ _).trans (lastcol t)
  · simpa [border] using lastcol r
  · simp [border, head]

-- The last diagonal cofactor is the characteristic polynomial with that endpoint removed.
private lemma cofactor {n : ℕ} (K : Mat (n + 1)) :
    K.charmatrix.adjugate (Fin.last n) (Fin.last n) = (head K).charpoly := by
  rw [adjugate_fin_succ_eq_det_submatrix, Fin.succAbove_last, Fin.val_last,
    show n + n = 2 * n by omega, pow_mul, neg_one_sq, one_pow, one_mul, charpoly]
  congr 1; ext i j : 1; by_cases h : i = j
  · subst j; simp [head, submatrix_apply]
  · simp [head, submatrix_apply, charmatrix_apply_ne, h, (Fin.castSucc_injective _).ne h]

private lemma recurrence {n : ℕ} (K : Mat (n + 1)) (d e : ℝ) :
    (border K d e).charpoly = (X - C d) * K.charpoly - C (e ^ 2) * (head K).charpoly := by
  let M := (border K d e).charmatrix
  have top : M.submatrix Fin.castSucc Fin.castSucc = K.charmatrix := by
    ext i j : 1; by_cases h : i = j
    · subst j; simp [M, border, submatrix_apply]
    · simp [M, border, submatrix_apply, charmatrix_apply_ne, h, (Fin.castSucc_injective _).ne h]
  have off (i : Fin (n + 1)) : M (Fin.last _) i.castSucc = if i = Fin.last n then -C e else 0 := by
    simp only [M, charmatrix_apply_ne _ _ _ (Fin.castSucc_lt_last i).ne.symm, border, of_apply,
      Fin.lastCases_last, Fin.lastCases_castSucc]; split <;> simp
  have off' (i : Fin (n + 1)) : M i.castSucc (Fin.last _) = if i = Fin.last n then -C e else 0 := by
    simp only [M, charmatrix_apply_ne _ _ _ (Fin.castSucc_lt_last i).ne, border, of_apply,
      Fin.lastCases_last, Fin.lastCases_castSucc]; split <;> simp
  have corner : M (Fin.last _) (Fin.last _) = X - C d := by simp [M, border]
  change M.det = _
  rw [det_eq_corner_mul_det_sub_sum_adjugate M, top, corner]
  simp only [off, off', ite_mul, mul_ite, mul_zero, zero_mul, sum_ite_eq', mem_univ, ite_true,
    cofactor, map_pow, charpoly]; ring

-- Monic division recovers the last diagonal and the *scaled* predecessor polynomial.
-- Monicity of the predecessor determines the scale, hence positivity determines the edge.
private lemma division_data {n : ℕ} (a : Fin (n + 1) → ℝ) {Q P : ℝ[X]} {d e : ℝ}
    (he : 0 < e) (hdeg : P.degree = n) (h : Q = (X - C d) * poly a - C (e ^ 2) * P) :
    Q /ₘ poly a = X - C d ∧ -(Q %ₘ poly a) = C (e ^ 2) * P := by
  have hrem : (-(C (e ^ 2) * P)).degree < (poly a).degree := by
    rw [degree_neg, degree_C_mul (pow_ne_zero _ he.ne'), hdeg, deg]
    exact_mod_cast Nat.lt_succ_self n
  obtain ⟨q, r⟩ := div_modByMonic_unique (f := Q) (X - C d) (-(C (e ^ 2) * P)) (monic a)
    ⟨by rw [h]; ring, hrem⟩
  exact ⟨q, by rw [r, neg_neg]⟩

private lemma inverse_pair {n : ℕ} (a : Fin n → ℝ) (b : Fin (n + 1) → ℝ) (h : inter a b) :
    ∃! J : Mat (n + 1), shape J ∧ J.charpoly = poly b ∧ (head J).charpoly = poly a := by
  induction n with
  | zero =>
    let J := diagonal b
    refine ⟨J, ⟨⟨isSymm_diagonal _, fun i j h ↦ by have := i.isLt; have := j.isLt; omega,
      fun i ↦ Fin.elim0 i⟩, charpoly_diagonal _, ?_⟩, ?_⟩
    · simp [charpoly, poly]
    · rintro M ⟨_, hp, _⟩
      have eq : M 0 0 = b 0 := by
        have ht : M.trace = (diagonal b).trace := by
          rw [M.trace_eq_neg_charpoly_nextCoeff, hp,
            show poly b = _ from (charpoly_diagonal b).symm,
            ← trace_eq_neg_charpoly_nextCoeff]
        simpa [Matrix.trace, Fin.sum_univ_one] using ht
      ext i j; fin_cases i; fin_cases j; exact eq.trans (diagonal_apply_eq ..).symm
  | succ n ih =>
    obtain ⟨d, e, z, he, hz, hp⟩ := between h
    obtain ⟨K, ⟨hk, hχ, hprev⟩, uniq⟩ := ih z a hz
    refine ⟨border K d e, ⟨shape_border hk he, ?_, by rw [border_head, hχ]⟩, ?_⟩
    · rw [recurrence, hχ, hprev]; exact hp.symm
    · rintro J ⟨hj, hjχ, leadχ⟩
      let d' := J (Fin.last _) (Fin.last _)
      let e' := J (Fin.last _) (Fin.last n).castSucc
      have he' : 0 < e' := hj.2.2 (Fin.last n)
      have reconstruct' : J = border (head J) d' e' := reconstruct hj
      have r : poly b = (X - C d') * poly a - C (e' ^ 2) * (head (head J)).charpoly := by
        calc
          poly b = (border (head J) d' e').charpoly :=
            hjχ.symm.trans (congrArg charpoly reconstruct')
          _ = _ := by rw [recurrence, leadχ]
      obtain ⟨q₀, r₀⟩ := division_data a he (deg z) hp
      obtain ⟨q₁, r₁⟩ := division_data a he' (by simp [charpoly_degree_eq_dim]) r
      have hd : d' = d := by
        have := congrArg (Polynomial.eval 0) (q₁.symm.trans q₀); simpa using this
      have scale := congrArg Polynomial.leadingCoeff (r₁.symm.trans r₀)
      simp only [(head (head J)).charpoly_monic.leadingCoeff_C_mul,
        (monic z).leadingCoeff_C_mul] at scale
      have edge : e' = e := (sq_eq_sq₀ he'.le he.le).mp scale
      have hc : (head (head J)).charpoly = poly z := by
        rw [edge] at r₁
        exact mul_left_cancel₀ (C_ne_zero.mpr (pow_ne_zero 2 he.ne')) (r₁.symm.trans r₀)
      have hK := uniq (head J) ⟨shape_head hj, leadχ, hc⟩
      exact reconstruct'.trans (by rw [hK, hd, edge])

end InverseJacobi

/-- **Inverse Jacobi reconstruction from two endpoint spectra.**
Given $n + 1$ real numbers $b_0,\ldots,b_n$ and $n$ real numbers $a_0,\ldots,a_{n-1}$ with
$b_i<a_i<b_{i+1}$ for every $i$, there exists exactly one real symmetric tridiagonal matrix
of order $n + 1$ with positive subdiagonal whose eigenvalue list is $b$ and whose leading
principal block of order $n$ has eigenvalue list $a$. Both lists specify the characteristic
polynomials, including their multiplicities. The deleted coordinate is the last one.

Source: J. Michor and G. Teschl, *Reconstructing Jacobi matrices from three spectra*, in
*Spectral Methods for Operators of Mathematical Physics* (2004), 151–154,
doi:10.1007/978-3-0348-7947-7_9, §2, Theorem 2.1 and the endpoint specialization,
pp. 2–3 of arXiv:math/0211051v1 (https://arxiv.org/pdf/math/0211051v1). The order-one
case with an empty leading block is included here. -/
theorem existsUnique_jacobi_of_strict_interlacing {n : ℕ} (a : Fin n → ℝ)
    (b : Fin (n + 1) → ℝ) (h : ∀ i, b i.castSucc < a i ∧ a i < b i.succ) :
    ∃! J : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ, J.IsSymm ∧
      (∀ i j, i.val + 1 < j.val → J i j = 0) ∧ (∀ i : Fin n, 0 < J i.succ i.castSucc) ∧
      J.charpoly = ∏ i, (X - C (b i)) ∧
        (J.submatrix Fin.castSucc Fin.castSucc).charpoly = ∏ i, (X - C (a i)) := by
  obtain ⟨M, ⟨⟨hs, ht, he⟩, hM, hm⟩, hu⟩ := InverseJacobi.inverse_pair a b h
  refine ⟨M, ⟨hs, ht, he, hM, hm⟩, ?_⟩
  rintro J ⟨hs', ht', he', hJ, hj⟩; exact hu J ⟨⟨hs', ht', he'⟩, hJ, hj⟩

end Matrix
