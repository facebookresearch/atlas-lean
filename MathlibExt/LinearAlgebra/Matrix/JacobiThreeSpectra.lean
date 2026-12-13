/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Lagrange
import MathlibExt.LinearAlgebra.Matrix.BorderedDeterminant
import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Reconstruction of a Jacobi matrix from three disjoint spectra

The sign of each residue is fixed by strict interlacing. Its label specifies to which of the
two endpoint spectral measures it belongs; an endpoint recurrence reconstructs each half.
-/

public noncomputable section
namespace Matrix.JacobiInverse
open Polynomial Finset Real Matrix
open scoped Polynomial

private abbrev prodP {ι : Type*} [Fintype ι] (x : ι → ℝ) : ℝ[X] := ∏ i, (X - C (x i))

private def deleted {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → ℝ) (i : ι) : ℝ[X] :=
  ∏ j ∈ univ.erase i, (X - C (x j))

private def mix {ι : Type*} [Fintype ι] [DecidableEq ι] (x w : ι → ℝ) : ℝ[X] :=
  ∑ i, C (w i) * deleted x i

private abbrev total {ι : Type*} [Fintype ι] (w : ι → ℝ) := ∑ i, w i

private lemma prod_degree {k : ℕ} (x : Fin k → ℝ) : (prodP x).IsMonicOfDegree k := by
  exact ⟨by rw [prodP, natDegree_prod_of_monic _ _ (fun i _ ↦ monic_X_sub_C _)]; simp,
    monic_prod_X_sub_C ..⟩

private lemma omit_degree {k : ℕ} (x : Fin (k + 1) → ℝ) (j : Fin (k + 1)) :
    (deleted x j).IsMonicOfDegree k := by
  unfold deleted; refine ⟨?_, monic_prod_X_sub_C ..⟩
  rw [natDegree_prod_of_monic _ _ (fun i _ ↦ monic_X_sub_C _)]; simp

private lemma mix_size {k : ℕ} (x w : Fin (k + 1) → ℝ) :
    (mix x w).natDegree ≤ k ∧ (mix x w).coeff k = total w := by
  refine ⟨natDegree_sum_le_of_forall_le _ _ (fun i _ ↦ (natDegree_C_mul_le ..).trans
    (omit_degree x i).natDegree_eq.le), ?_⟩
  simp only [mix, finsetSum_coeff, coeff_C_mul, total]; apply sum_congr rfl; intro i _
  rw [((isMonicOfDegree_iff ..).mp (omit_degree x i)).2, mul_one]

private lemma eval_omit_ne {ι} [Fintype ι] [DecidableEq ι] (x : ι → ℝ) {i j : ι} (h : i ≠ j) :
    (deleted x i).eval (x j) = 0 := by
  simp only [deleted, eval_prod, eval_sub, eval_X, eval_C]
  exact prod_eq_zero (mem_erase.mpr ⟨h.symm, mem_univ _⟩) (sub_self _)

private lemma mix_eval {ι} [Fintype ι] [DecidableEq ι] (x w : ι → ℝ) (i : ι) :
    (mix x w).eval (x i) = w i * (deleted x i).eval (x i) := by
  simp only [mix, eval_finsetSum, eval_mul, eval_C]; apply Fintype.sum_eq_single i
  intro j h; rw [eval_omit_ne x h, mul_zero]

private lemma prod_at {ι} [Fintype ι] (x : ι → ℝ) (i : ι) : (prodP x).eval (x i) = 0 := by
  classical
  simp only [prodP, eval_prod, eval_sub, eval_X, eval_C]
  exact prod_eq_zero (mem_univ i) (sub_self _)

private lemma prod_sign {ι : Type*} {s : Finset ι} {f : ι → ℝ} (hne : ∀ i ∈ s, f i ≠ 0) :
    0 < (-1 : ℝ) ^ ((s.filter (fun i ↦ f i < 0)).card) * ∏ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hp := ih fun j hj ↦ hne j (mem_insert_of_mem hj)
    rcases (hne i (mem_insert_self ..)).lt_or_gt with h | h
    · simp [filter_insert, h, hi, pow_succ]; nlinarith only [mul_neg_of_neg_of_pos h hp]
    · simp [filter_insert, h.not_gt, hi]; nlinarith only [mul_pos h hp]

private lemma sign_at {k : ℕ} {x : Fin (k + 1) → ℝ} (mono : StrictMono x) (i : Fin (k + 1)) :
    0 < (-1 : ℝ) ^ (k - i.val) * (deleted x i).eval (x i) := by
  classical
  have nz (j) (hj : j ∈ univ.erase i) : x i - x j ≠ 0 := sub_ne_zero.mpr (mono.injective.ne
    (mem_erase.mp hj).1.symm)
  have e := prod_sign nz
  have f : (univ.erase i).filter (fun j ↦ x i - x j < 0) = Ioi i := by
    ext j; simp [sub_neg, mono.lt_iff_lt]; omega
  rw [f, Fin.card_Ioi] at e
  simpa [deleted, eval_prod] using e

private abbrev Alternates {k : ℕ} (l : Fin (k + 1) → ℝ) (x : Fin k → ℝ) :=
  ∀ i : Fin k, l i.castSucc < x i ∧ x i < l i.succ

private lemma residue_pos {k : ℕ} {l : Fin (k + 2) → ℝ} {x : Fin (k + 1) → ℝ}
    (lm : StrictMono l) (xm : StrictMono x) (alt : Alternates l x) (i : Fin (k + 1)) :
    0 < -(prodP l).eval (x i) / (deleted x i).eval (x i) := by
  classical
  have sep (j : Fin (k + 2)) : x i < l j ↔ i.val < j.val := by
    constructor
    · intro h; by_contra! t; exact (not_lt_of_ge (lm.monotone (show j ≤ i.castSucc from t)))
        ((alt i).1.trans h)
    · intro t; exact (alt i).2.trans_le (lm.monotone (show i.succ ≤ j from t))
  have nz (j : Fin (k + 2)) (_ : j ∈ univ) : x i - l j ≠ 0 := by
    by_cases t : i.val < j.val
    · exact sub_ne_zero.mpr ((sep j).mpr t).ne
    · exact sub_ne_zero.mpr (ne_of_gt ((lm.monotone
        (show j ≤ i.castSucc from Nat.le_of_not_gt t)).trans_lt (alt i).1))
  have f : univ.filter (fun j ↦ x i - l j < 0) = Ioi i.castSucc := by
    ext j; simp [sub_neg, sep]; rfl
  have e := prod_sign nz; rw [f, Fin.card_Ioi] at e; have t := sign_at xm i
  have a : 0 < (-1 : ℝ) ^ ((k - i.val) + 1) * (prodP l).eval (x i) := by
    have count : k + 2 - 1 - i.castSucc.val = (k - i.val) + 1 := by
      simp only [Fin.val_castSucc]; omega
    simpa only [count, prodP, eval_prod, eval_sub, eval_X, eval_C] using e
  rw [pow_succ] at a
  have b : 0 < ((-1 : ℝ) ^ (k - i.val) * (-(prodP l).eval (x i))) / ((-1) ^ (k - i.val) *
    (deleted x i).eval (x i)) :=
    div_pos (by linarith only [a]) t
  rwa [mul_div_mul_left _ _ (pow_ne_zero _ (by norm_num))] at b

-- Clear the denominators: matching the leading two coefficients leaves a polynomial
-- of degree strictly less than the number of interpolation nodes.
private lemma interpolate_center {k : ℕ} {l : Fin (k + 2) → ℝ} {x : Fin (k + 1) → ℝ}
    (lm : StrictMono l) (xm : StrictMono x) (alt : Alternates l x) :
    ∃ d : ℝ, ∃ w : Fin (k + 1) → ℝ, (∀ i, 0 < w i) ∧
      prodP l = (X - C d) * prodP x - mix x w := by
  classical
  let P := prodP l; let Q := prodP x; let d := total l - total x
  let w (i) := -P.eval (x i) / (deleted x i).eval (x i)
  have eq : ((X - C d) * Q - P).degree < (↑(k + 1) : WithBot ℕ) := by
    let A := (X - C d) * Q
    have am : A.IsMonicOfDegree (k + 2) := by
      change ((X - C d) * prodP x).IsMonicOfDegree (k + 2)
      rw [show k + 2 = 1 + (k + 1) by omega]
      exact (show (X - C d).IsMonicOfDegree 1 from ⟨natDegree_X_sub_C d,
        monic_X_sub_C _⟩).mul (prod_degree x)
    have pm : P.IsMonicOfDegree (k + 2) := prod_degree l
    have same : A.nextCoeff = P.nextCoeff := by
      rw [show A = (X - C d) * prodP x from rfl,
        Monic.nextCoeff_mul (monic_X_sub_C _) (prod_degree x).monic,
        nextCoeff_X_sub_C, prod_X_sub_C_nextCoeff, show P = prodP l from rfl,
          prod_X_sub_C_nextCoeff]; dsimp [d, total]; ring
    by_cases z : A - P = 0
    · change (A - P).degree < _; simp [z]
    · apply (natDegree_lt_iff_degree_lt z).mp
      have small := am.natDegree_sub_lt (by omega) pm
      by_contra! big; have h : (A - P).natDegree = k + 1 := by omega
      have coeffA := am.natDegree_eq; have coeffP := pm.natDegree_eq
      have same' : A.coeff (k + 1) = P.coeff (k + 1) := by
        simpa [Polynomial.nextCoeff, coeffA, coeffP, P] using same
      have ne := leadingCoeff_ne_zero.mpr z
      rw [← coeff_natDegree, h, coeff_sub, same', sub_self] at ne; exact ne rfl
  refine ⟨d, w, residue_pos lm xm alt, ?_⟩
  suffices e : (X - C d) * Q - P = mix x w by linear_combination - e
  apply Polynomial.eq_of_degrees_lt_of_eval_index_eq (s := univ) xm.injective.injOn
  · simpa using eq
  · rw [card_univ, Fintype.card_fin]
    exact degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le (mix_size x w).1))
  · intro i _; have nz := ne_of_gt (sign_at xm i)
    have non : (deleted x i).eval (x i) ≠ 0 := fun h ↦ nz (by rw [h, mul_zero])
    simp [Q, P, eval_sub, eval_mul, prod_at, mix_eval, w, non]

-- Adjacent residues have the same sign but the deleted products alternate in sign.
-- This puts a zero of the normalized numerator in each open gap.
private lemma mix_roots {k : ℕ} {x w : Fin (k + 1) → ℝ} (xm : StrictMono x)
    (wp : ∀ i, 0 < w i) (one : total w = 1) :
    ∃ z : Fin k → ℝ, StrictMono z ∧ Alternates x z ∧ mix x w = prodP z := by
  classical
  have mon : (mix x w).IsMonicOfDegree k := (isMonicOfDegree_iff ..).mpr
    ⟨(mix_size x w).1, (mix_size x w).2.trans one⟩
  have sign (i : Fin (k + 1)) : 0 < (-1 : ℝ) ^ (k - i.val) * (mix x w).eval (x i) := by
    rw [mix_eval, mul_left_comm]; exact mul_pos (wp i) (sign_at xm i)
  have cut (i : Fin k) : ∃ r ∈ Set.Ioo (x i.castSucc) (x i.succ), (mix x w).eval r = 0 := by
    let f := (mix x w).eval
    have a := sign i.castSucc; have b := sign i.succ
    have cast : k - i.castSucc.val = (k - i.succ.val) + 1 := by
      simp only [Fin.val_castSucc, Fin.val_succ]; omega
    rw [cast, pow_succ] at a
    let t := (-1 : ℝ) ^ (k - i.succ.val)
    have neg : t * f (x i.castSucc) < 0 := by
      change 0 < t * -1 * f (x i.castSucc) at a; linarith only [a]
    have pos : 0 < t * f (x i.succ) := b
    have h := intermediate_value_Icc (xm i.castSucc_lt_succ).le
      (continuous_const.mul (mix x w).differentiable.continuous).continuousOn
      (show (0 : ℝ) ∈ Set.Icc (t * f (x i.castSucc)) (t * f (x i.succ)) from ⟨neg.le, pos.le⟩)
    obtain ⟨r, ⟨lr, rr⟩, eq⟩ := h
    change t * f r = 0 at eq
    exact ⟨r, ⟨lt_of_le_of_ne lr (fun e ↦ neg.ne (e ▸ eq)),
      lt_of_le_of_ne rr (fun e ↦ pos.ne' (e ▸ eq))⟩,
      (mul_eq_zero.mp eq).resolve_left (pow_ne_zero _ (by norm_num))⟩
  choose z gap zero using cut
  have strict : StrictMono z := by
    intro i j ij; exact (gap i).2.trans_le ((xm.monotone (show i.succ ≤ j.castSucc from ij)).trans
      (gap j).1.le)
  refine ⟨z, strict, gap, ?_⟩
  apply sub_eq_zero.mp; by_contra ne
  have diff := degree_sub_lt_left (p := mix x w) (q := prodP z)
    (by rw [degree_eq_natDegree mon.monic.ne_zero,
      degree_eq_natDegree (prod_degree z).monic.ne_zero, mon.natDegree_eq,
      (prod_degree z).natDegree_eq])
    mon.monic.ne_zero (mon.leadingCoeff_eq.trans (prod_degree z).leadingCoeff_eq.symm)
  rw [degree_eq_natDegree mon.monic.ne_zero, mon.natDegree_eq] at diff
  exact ne (eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ strict.injective (fun i ↦ by simp [zero,
    prod_at])
    (by simpa using (natDegree_lt_iff_degree_lt ne).mpr diff))

private abbrev Sq (k : ℕ) := Matrix (Fin k) (Fin k) ℝ

private abbrev trim {k : ℕ} (A : Sq (k + 1)) := A.submatrix Fin.castSucc Fin.castSucc

private def grow {k : ℕ} (A : Sq (k + 1)) (a d : ℝ) : Sq (k + 2) := of fun i j ↦
  Fin.lastCases (Fin.lastCases d (fun u ↦ if u = Fin.last k then a else 0) j)
    (fun u ↦ Fin.lastCases (if u = Fin.last k then a else 0) (A u) j) i

private lemma char_sub {i j : Type*} [Fintype i] [Fintype j] [DecidableEq i] [DecidableEq j] (A :
  Matrix i i ℝ)
    (g : j → i) (hg : Function.Injective g) :
    (A.submatrix g g).charmatrix = A.charmatrix.submatrix g g := by
  ext k l; by_cases e : k = l
  · subst l; simp [submatrix_apply]
  · simp [submatrix_apply, e, hg.ne e]

private lemma trim_grow {k : ℕ} (A : Sq (k + 1)) (a d : ℝ) : trim (grow A a d) = A := by
  ext; simp [trim, grow, submatrix_apply]

private lemma adj_last {k : ℕ} (A : Sq (k + 1)) :
    A.charmatrix.adjugate (Fin.last k) (Fin.last k) = (trim A).charpoly := by
  rw [adjugate_fin_succ_eq_det_submatrix]; simp [Fin.succAbove_last, show k + k = 2 * k by omega,
    pow_mul, Matrix.charpoly, trim, char_sub _ _ (Fin.castSucc_injective _)]

private lemma char_grow {k : ℕ} (A : Sq (k + 1)) (a d : ℝ) : (grow A a d).charpoly =
    (X - C d) * A.charpoly - C (a ^ 2) * (trim A).charpoly := by
  let M := (grow A a d).charmatrix
  have sub : M.submatrix Fin.castSucc Fin.castSucc = A.charmatrix :=
    (char_sub _ _ (Fin.castSucc_injective _)).symm.trans (congrArg charmatrix (trim_grow A a d))
  have last : M (Fin.last _) (Fin.last _) = X - C d := by simp [M, grow]
  have bot (j : Fin (k + 1)) : M (Fin.last _) j.castSucc = if j = Fin.last k then - C a else 0 := by
    simp [M, ne_of_gt j.castSucc_lt_last, grow]; split_ifs <;> simp
  have top (j : Fin (k + 1)) : M j.castSucc (Fin.last _) = if j = Fin.last k then - C a else 0 := by
    simp [M, ne_of_lt j.castSucc_lt_last, grow]; split_ifs <;> simp
  have e := det_eq_corner_mul_det_sub_sum_adjugate M
  change M.det = _; dsimp only at e; rw [e, sub, last]; simp_rw [bot, top]
  simp [ite_mul, mul_ite, adj_last, Matrix.charpoly, map_pow]; ring

/-- **Positive Jacobi shape.** A real matrix in its specified linear order is symmetric, vanishes
more than one step above the diagonal, and has strictly positive adjacent entries. Symmetry
imposes the corresponding conditions below the diagonal.

Source: J. Michor and G. Teschl, *Reconstructing Jacobi matrices from three spectra*, in
*Spectral Methods for Operators of Mathematical Physics* (2004), 151–154,
[DOI](https://doi.org/10.1007/978-3-0348-7947-7_9), read in
[arXiv:math/0211051v1](https://arxiv.org/pdf/math/0211051v1), §1, (1.1), p. 1. -/
@[expose] def PositiveJacobi {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) : Prop :=
  A.IsSymm ∧ (∀ i j : Fin m, i.val + 1 < j.val → A i j = 0) ∧
    ∀ i j : Fin m, i.val + 1 = j.val → 0 < A i j

private lemma sym {m : ℕ} {A : Sq m} (h : PositiveJacobi A) (i j) : A i j = A j i := congrFun
  (congrFun h.1 j) i

private lemma trim_shape {m : ℕ} {A : Sq (m + 1)} (h : PositiveJacobi A) : PositiveJacobi
  (trim A) := by
  refine ⟨?_, fun i j e ↦ h.2.1 i.castSucc j.castSucc e, fun i j e ↦ h.2.2 i.castSucc j.castSucc e⟩
  ext i j; exact sym h j.castSucc i.castSucc

private lemma grow_shape {k : ℕ} {A : Sq (k + 1)} (h : PositiveJacobi A) {a d : ℝ} (ap : 0 < a) :
    PositiveJacobi (grow A a d) := by
  constructor
  · ext i j; change grow A a d j i = grow A a d i j
    refine Fin.lastCases ?_ (fun u ↦ ?_) i <;> refine Fin.lastCases ?_ (fun v ↦ ?_) j <;>
      simp [grow, sym h]
  constructor
  · intro i j; refine Fin.lastCases ?_ (fun u ↦ ?_) i <;> refine Fin.lastCases ?_ (fun v ↦ ?_) j <;>
      simp only [grow, of_apply, Fin.lastCases_last, Fin.lastCases_castSucc, Fin.val_last,
        Fin.val_castSucc]
    all_goals first
      | omega
      | (intro far; rw [ite_eq_right (by intro eq; subst u; simp at far)])
      | exact h.2.1 _ _
  · intro i j; refine Fin.lastCases ?_ (fun u ↦ ?_) i <;> refine Fin.lastCases ?_ (fun v ↦ ?_) j <;>
      simp only [grow, of_apply, Fin.lastCases_last, Fin.lastCases_castSucc, Fin.val_last,
        Fin.val_castSucc]
    all_goals first
      | omega
      | (intro eq; rw [ite_eq_left (Fin.ext (by simp; omega))]; exact ap)
      | exact h.2.2 _ _

private lemma regrow {k : ℕ} {A : Sq (k + 2)} (h : PositiveJacobi A) :
    ∃ a > 0, ∃ d, A = grow (trim A) a d := by
  let u := Fin.last k; let v := Fin.last (k + 1)
  refine ⟨A u.castSucc v, h.2.2 _ _ rfl, A v v, ?_⟩
  have line (i : Fin (k + 1)) : A i.castSucc v = if i = u then A u.castSucc v else 0 := by
    split_ifs with eq
    · rw [eq]
    · apply h.2.1; have : i.val ≠ k := fun t ↦ eq (Fin.ext t); change i.val + 1 < k + 1; omega
  ext i j; refine Fin.lastCases ?_ (fun u' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun v' ↦ ?_) j <;>
    simp only [grow, of_apply, Fin.lastCases_last, Fin.lastCases_castSucc]
  exacts [rfl, (sym h _ _).trans (line _), line _, rfl]

private lemma char_degree {k : ℕ} (A : Sq k) : A.charpoly.IsMonicOfDegree k :=
  ⟨by simp, A.charpoly_monic⟩

private lemma normalized {k : ℕ} {x w : Fin (k + 1) → ℝ} (xm : StrictMono x) (wp : ∀ i, 0 < w i) :
    ∃ a : ℝ, 0 < a ∧ ∃ z : Fin k → ℝ, StrictMono z ∧ Alternates x z ∧ mix x w = C
      (a ^ 2) * prodP z := by
  let W := total w; have pos : 0 < W := sum_pos (fun i _ ↦ wp i) univ_nonempty
  let v (i) := w i / W
  have one : total v = 1 := by
    change (∑ i, w i * W⁻¹) = 1
    rw [← Finset.sum_mul]
    exact mul_inv_cancel₀ pos.ne'
  obtain ⟨z, zm, gap, hz⟩ := mix_roots xm (fun i ↦ div_pos (wp i) pos) one
  refine ⟨sqrt W, sqrt_pos.mpr pos, z, zm, gap, ?_⟩
  rw [sq_sqrt pos.le, ← hz]; simp only [mix, mul_sum, ← mul_assoc, ← map_mul]
  apply sum_congr rfl; intro i _; have e : W * v i = w i := by dsimp [v]; field_simp [pos.ne']
  rw [e]

private lemma scalar_unique {k : ℕ} {P Q : ℝ[X]} (pm : P.IsMonicOfDegree k) (qm :
  Q.IsMonicOfDegree k)
    {a c : ℝ} (ap : 0 < a) (cp : 0 < c) (eq : C (a ^ 2) * P = C (c ^ 2) * Q) : a = c ∧ P = Q := by
  have v := congrArg (fun f : ℝ[X] ↦ f.coeff k) eq
  simp only [coeff_C_mul, ((isMonicOfDegree_iff ..).mp pm).2, ((isMonicOfDegree_iff ..).mp qm).2,
    mul_one] at v
  have ac := (sq_eq_sq₀ ap.le cp.le).mp v; subst c
  exact ⟨rfl, mul_left_cancel₀ (C_ne_zero.mpr (pow_ne_zero 2 ap.ne')) eq⟩

private lemma recover_step {k : ℕ} {Q R S : ℝ[X]} (qm : Q.IsMonicOfDegree (k + 1))
    (rm : R.IsMonicOfDegree k) (sm : S.IsMonicOfDegree k) {a c d e : ℝ} (ap : 0 < a) (cp : 0 < c)
    (eq : (X - C d) * Q - C (a ^ 2) * R = (X - C e) * Q - C (c ^ 2) * S) : d = e ∧ a = c ∧ R = S :=
      by
  have h : C (e - d) * Q = C (a ^ 2) * R - C (c ^ 2) * S := by rw [map_sub]; linear_combination eq
  have cf := congrArg (fun f : ℝ[X] ↦ f.coeff (k + 1)) h
  simp only [coeff_sub, coeff_C_mul, ((isMonicOfDegree_iff ..).mp qm).2, mul_one] at cf
  rw [coeff_eq_zero_of_natDegree_lt (by rw [rm.natDegree_eq]; omega : R.natDegree < k + 1),
    coeff_eq_zero_of_natDegree_lt (by rw [sm.natDegree_eq]; omega : S.natDegree < k + 1)] at cf
  simp only [mul_zero, sub_zero] at cf
  have de := (sub_eq_zero.mp cf).symm; subst e
  exact ⟨rfl, scalar_unique rm sm ap cp (sub_right_injective eq)⟩

-- Endpoint inverse recursion: all eliminations use monic polynomials and positive square roots.

private lemma endpoint (k : ℕ) (l : Fin (k + 1) → ℝ) (x : Fin k → ℝ)
    (lm : StrictMono l) (xm : StrictMono x) (gap : Alternates l x) :
    ∃! A : Sq (k + 1), PositiveJacobi A ∧ A.charpoly = prodP l ∧ (trim A).charpoly = prodP x := by
  induction k with
  | zero =>
    let A : Sq 1 := of fun _ _ ↦ l 0
    have ch (B : Sq 1) : B.charpoly = X - C (B 0 0) := by
      rw [Matrix.charpoly, det_fin_one, charmatrix_apply_eq]
    refine ⟨A, ⟨⟨by ext; rfl, by intro i j lt; omega, by intro i j eq; omega⟩, by simp [A, ch,
      prodP], by simp [prodP]⟩, ?_⟩
    rintro B ⟨_, h, _⟩; rw [ch] at h; change X - C (B 0 0) = ∏ i : Fin 1, (X - C (l i)) at h
    rw [Fin.prod_univ_one] at h
    have e := C_injective (sub_right_injective h); ext i j
    simpa [A, show i = 0 from Fin.ext (by omega), show j = 0 from Fin.ext (by omega)] using e
  | succ k ih =>
    obtain ⟨d, w, wp, poly⟩ := interpolate_center lm xm gap
    obtain ⟨a, ap, z, zm, g, split⟩ := normalized xm wp
    obtain ⟨A, ⟨shape, full, minor⟩, uniq⟩ := ih x z xm zm g
    rw [split] at poly
    refine ⟨grow A a d, ⟨grow_shape shape ap, by rw [char_grow, full, minor, poly],
      by rw [trim_grow, full]⟩, ?_⟩
    rintro H ⟨hs, hfull, hminor⟩; obtain ⟨c, cp, e, form⟩ := regrow hs
    let B := trim H
    have grou : H = grow B c e := form
    have poly' := (char_grow B c e).symm.trans ((congrArg charpoly grou).symm.trans hfull)
    have bm : B.charpoly = prodP x := hminor
    rw [bm, poly] at poly'
    obtain ⟨de, aa, bb⟩ := recover_step (prod_degree x) (char_degree (trim B))
      (prod_degree z) cp ap poly'
    have BA : B = A := uniq _ ⟨trim_shape hs, bm, bb⟩
    rw [grou, de, aa, BA]

private lemma root_factor {ι} [Fintype ι] [DecidableEq ι] (x : ι → ℝ) (i : ι) :
    (X - C (x i)) * deleted x i = prodP x := by
  rw [mul_comm]; exact prod_erase_mul _ _ (mem_univ i)

private lemma split_data {l r : ℕ} (x w : Fin ((l + 1) + (r + 1)) → ℝ)
    (e : Fin (l + 1) ⊕ Fin (r + 1) ≃ Fin ((l + 1) + (r + 1))) :
    let u := fun i ↦ x (e (.inl i)); let v := fun i ↦ x (e (.inr i))
    prodP x = prodP u * prodP v ∧ mix x w =
      mix u (fun i ↦ w (e (.inl i))) * prodP v + mix v (fun i ↦ w (e (.inr i))) * prodP u := by
  intro u v; have eq : prodP x = prodP u * prodP v := by
    rw [prodP, ← e.prod_comp (fun i ↦ X - C (x i)), Fintype.prod_sum_type]
  refine ⟨eq, ?_⟩
  have dl (i) : deleted x (e (.inl i)) = deleted u i * prodP v := by
    apply mul_left_cancel₀ (X_sub_C_ne_zero (u i)); rw [← mul_assoc, root_factor]
    exact (root_factor x _).trans eq
  have dr (i) : deleted x (e (.inr i)) = deleted v i * prodP u := by
    apply mul_left_cancel₀ (X_sub_C_ne_zero (v i)); rw [← mul_assoc, root_factor]
    exact (root_factor x _).trans (eq.trans (mul_comm ..))
  unfold mix; rw [← e.sum_comp (fun i ↦ C (w i) * deleted x i), Fintype.sum_sum_type, sum_mul,
    sum_mul]
  simp only [dl, dr, mul_assoc]

private abbrev Side (l r : ℕ) := Fin (l + 1) ⊕ Fin (r + 1)

private abbrev Site (l r : ℕ) := Side l r ⊕ Fin 1

private def armVec {l r : ℕ} (a c : ℝ) : Side l r → ℝ :=
  Sum.elim (fun i ↦ if i = Fin.last l then a else 0) (fun i ↦ if i = Fin.last r then c else 0)

private def raw {l r : ℕ} (A : Sq (l + 1)) (B : Sq (r + 1)) (a c d : ℝ) : Matrix (Site l r)
  (Site l r) ℝ :=
  fromBlocks (fromBlocks A 0 0 B) (of fun i _ ↦ armVec a c i)
    (of fun _ j ↦ armVec a c j) (of fun _ _ ↦ d)

-- A polynomial adjugate computation at the cut. The diagonal block determinant is monic.

private lemma raw_char {l r : ℕ} (A : Sq (l + 1)) (B : Sq (r + 1)) (a c d : ℝ) :
    (raw A B a c d).charpoly = (X - C d) * (A.charpoly * B.charpoly) -
      C (a ^ 2) * (trim A).charpoly * B.charpoly - C (c ^ 2) * (trim B).charpoly * A.charpoly := by
  classical
  let P := A.charmatrix; let Q := B.charmatrix
  let K := fromBlocks P 0 0 Q
  let dc := A.charpoly * B.charpoly
  let J := fromBlocks (B.charpoly • P.adjugate) 0 0 (A.charpoly • Q.adjugate)
  have kd : K.det = dc := det_fromBlocks_zero₂₁ ..
  have kn : dc ≠ 0 := mul_ne_zero A.charpoly_monic.ne_zero B.charpoly_monic.ne_zero
  have cert : K * J = dc • 1 := by
    simp only [K, J, dc, fromBlocks_multiply, Matrix.mul_smul, mul_adjugate, smul_smul,
      P, Q, Matrix.charpoly, mul_comm]
    ext i j; cases i <;> cases j <;> simp [fromBlocks, Matrix.one_apply]
  let U : Matrix (Side l r) (Fin 1) ℝ[X] := of fun i _ ↦ -C (armVec a c i)
  let V : Matrix (Fin 1) (Side l r) ℝ[X] := of fun _ i ↦ -C (armVec a c i)
  let Z : Matrix (Fin 1) (Fin 1) ℝ[X] := of fun _ _ ↦ X - C d
  have form : (raw A B a c d).charmatrix = fromBlocks K U V Z := by
    rw [raw, charmatrix_fromBlocks, charmatrix_fromBlocks]; congr 1
    · simp [K, P, Q]
    · ext i j; have eq : i = j := Subsingleton.elim ..; subst j; simp [Z]
  let E := dc • Z - V * (J * U)
  have mult : fromBlocks K U V Z * fromBlocks 1 (-(J * U)) 0 (dc • 1) = fromBlocks K 0 V E := by
    rw [fromBlocks_multiply]; simp [← Matrix.mul_assoc, cert, Matrix.smul_mul, Matrix.mul_smul, E,
      sub_eq_add_neg, add_comm]
  have dets := congrArg det mult
  rw [det_mul, det_fromBlocks_zero₂₁, det_fromBlocks_zero₁₂, kd, det_smul, det_one, det_one] at dets
  have scalar : (raw A B a c d).charpoly = E 0 0 := by
    rw [Matrix.charpoly, form]; apply mul_right_cancel₀ kn
    simpa [det_fin_one, mul_comm dc] using dets
  rw [scalar]; change dc * (X - C d) - (V * (J * U)) 0 0 = _
  have calcV : (V * (J * U)) 0 0 = C (a ^ 2) * (trim A).charpoly * B.charpoly + C (c ^ 2) *
    (trim B).charpoly * A.charpoly := by
    simp [V, U, J, Matrix.mul_apply, Fintype.sum_sum_type, armVec, fromBlocks, apply_ite C,
      ite_mul, mul_ite, P, Q, adj_last, map_pow]; ring
  rw [calcV]; dsimp [dc]; ring

-- Physical ordering: the left block is read left-to-right and the right block right-to-left,
-- so each cut-adjacent entry is the last index of its arm.

private abbrev size (l r : ℕ) := (l + 1) + (r + 1) + 1

private def order (l r : ℕ) : Site l r ≃ Fin (size l r) :=
  (Equiv.sumCongr (Equiv.sumCongr (Equiv.refl _) Fin.revPerm) (Equiv.refl _)).trans
    ((Equiv.sumAssoc _ _ _).trans ((Equiv.sumCongr (Equiv.refl _)
      ((Equiv.sumComm _ _).trans finSumFinEquiv)).trans
      (finSumFinEquiv.trans (finCongr (by dsimp [size]; omega)))))

private def li (l r : ℕ) (i : Fin (l + 1)) : Fin (size l r) := ⟨i.val, by dsimp [size]; omega⟩

private def ri (l r : ℕ) (i : Fin (r + 1)) : Fin (size l r) := ⟨l + 2 + i.val,
  by dsimp [size]; omega⟩

private def ci (l r : ℕ) : Fin (size l r) := ⟨l + 1, by dsimp [size]; omega⟩

private lemma ord_l {l r} (i : Fin (l + 1)) : order l r (.inl (.inl i)) = li l r i := by rfl

private lemma ord_r {l r} (i : Fin (r + 1)) : order l r (.inl (.inr i)) = ri l r i.rev := by
  apply Fin.ext; simp [order, ri]; omega

private lemma ord_c {l r} (i : Fin 1) : order l r (.inr i) = ci l r := by
  apply Fin.ext; simp [order, ci]

private abbrev assembled {l r : ℕ} (A : Sq (l + 1)) (B : Sq (r + 1)) (a c d : ℝ) :=
  reindex (order l r) (order l r) (raw A B a c d)

private lemma at_ord {l r : ℕ} (A : Sq (l + 1)) (B : Sq (r + 1)) (a c d : ℝ) (i j : Site l r) :
    assembled A B a c d (order l r i) (order l r j) = raw A B a c d i j := by
      simp [assembled, reindex_apply]

private abbrev leftB {l r} (H : Sq (size l r)) := H.submatrix (li l r) (li l r)

private abbrev rightB {l r} (H : Sq (size l r)) := H.submatrix (fun i : Fin (r + 1) ↦ ri l r i.rev)
  (fun i : Fin (r + 1) ↦ ri l r i.rev)

private lemma blocks {l r} (A : Sq (l + 1)) (B : Sq (r + 1)) (a c d : ℝ) :
    leftB (assembled A B a c d) = A ∧ rightB (assembled A B a c d) = B := by
  constructor
  · ext i j; change assembled A B a c d (li l r i) (li l r j) = _; rw [← ord_l, ← ord_l, at_ord]
    rfl
  · ext i j; change assembled A B a c d (ri l r i.rev) (ri l r j.rev) = _
    rw [← ord_r, ← ord_r, at_ord]; rfl

private lemma side_shapes {l r} {H : Sq (size l r)} (h : PositiveJacobi H) :
    PositiveJacobi (leftB H) ∧ PositiveJacobi (rightB H) := by
  constructor
  · refine ⟨?_, fun i j far ↦ h.2.1 _ _ far, fun i j adj ↦ h.2.2 _ _ adj⟩
    ext i j; exact sym h _ _
  · refine ⟨?_, ?_, ?_⟩
    · ext i j; exact sym h _ _
    · intro i j far; change H _ _ = 0; rw [sym h]; apply h.2.1
      change l + 2 + (r + 1 - (j.val + 1)) + 1 < l + 2 + (r + 1 - (i.val + 1)); omega
    · intro i j adj; change 0 < H _ _; rw [sym h]; apply h.2.2
      change l + 2 + (r + 1 - (j.val + 1)) + 1 = l + 2 + (r + 1 - (i.val + 1)); omega

private lemma assembled_shape {l r} {A : Sq (l + 1)} {B : Sq (r + 1)} (ha : PositiveJacobi A)
    (hb : PositiveJacobi B) {a c d : ℝ} (ap : 0 < a) (cp : 0 < c) : PositiveJacobi
      (assembled A B a c d) := by
  let e := order l r
  constructor
  · ext i j; obtain ⟨i, rfl⟩ := e.surjective i; obtain ⟨j, rfl⟩ := e.surjective j
    change assembled A B a c d _ _ = assembled A B a c d _ _; simp only [e, at_ord]
    rcases i with (i|i)|i <;> rcases j with (j|j)|j <;> simp [raw, armVec, sym ha, sym hb]
  have lastL (i : Fin (l + 1)) : i = Fin.last l ↔ i.val = l := Fin.ext_iff
  have lastR (i : Fin (r + 1)) : i = Fin.last r ↔ i.val = r := Fin.ext_iff
  constructor
  · intro i j; obtain ⟨i, rfl⟩ := e.surjective i; obtain ⟨j, rfl⟩ := e.surjective j
    dsimp only [e]; rw [at_ord]
    rcases i with (i|i)|i <;> rcases j with (j|j)|j <;>
      simp only [ord_l, ord_r, ord_c, li, ri, ci, Fin.val_rev, raw, armVec, fromBlocks, of_apply,
        Sum.elim_inl, Sum.elim_inr, Matrix.zero_apply, lastL, lastR]
    all_goals first | exact ha.2.1 _ _ | omega | (intro _; trivial) |
      (intro _; split_ifs <;> first | rfl | omega) | (intro h; rw [sym hb]; apply hb.2.1; omega)
  · intro i j; obtain ⟨i, rfl⟩ := e.surjective i; obtain ⟨j, rfl⟩ := e.surjective j
    dsimp only [e]; rw [at_ord]
    rcases i with (i|i)|i <;> rcases j with (j|j)|j <;>
      simp only [ord_l, ord_r, ord_c, li, ri, ci, Fin.val_rev, raw, armVec, fromBlocks, of_apply,
        Sum.elim_inl, Sum.elim_inr, Matrix.zero_apply, lastL, lastR]
    all_goals first
      | exact ha.2.2 _ _
      | omega
      | (intro h; split_ifs <;> first | assumption | omega)
      | (intro h; rw [sym hb]; apply hb.2.2; omega)

private lemma decompose {l r} {H : Sq (size l r)} (h : PositiveJacobi H) :
    ∃ a > 0, ∃ c > 0, ∃ d, H = assembled (leftB H) (rightB H) a c d := by
  let a := H (li l r (Fin.last l)) (ci l r); let c := H (ci l r) (ri l r 0)
  refine ⟨a, h.2.2 _ _ rfl, c, h.2.2 _ _ (by rfl), H (ci l r) (ci l r), ?_⟩
  have L (i : Fin (l + 1)) : H (li l r i) (ci l r) = if i = Fin.last l then a else 0 := by
    split_ifs with e
    · rw [e]
    · apply h.2.1; change i.val + 1 < l + 1; have := Fin.ext_iff.not.mp e; simp at this; omega
  have R (i : Fin (r + 1)) : H (ci l r) (ri l r i.rev) = if i = Fin.last r then c else 0 := by
    split_ifs with e
    · simp [e, c]
    · apply h.2.1; change l + 1 + 1 < l + 2 + (r + 1 - (i.val + 1)); have := Fin.ext_iff.not.mp e
      simp at this; omega
  have sep (i : Fin (l + 1)) (j : Fin (r + 1)) : H (li l r i) (ri l r j.rev) = 0 := by
    apply h.2.1; change i.val + 1 < l + 2 + j.rev.val; omega
  ext i j; obtain ⟨i, rfl⟩ := (order l r).surjective i; obtain ⟨j, rfl⟩ := (order l r).surjective j
  rw [at_ord]; rcases i with (i|i)|i <;> rcases j with (j|j)|j <;>
    simp only [ord_l, ord_r, ord_c, raw, armVec, fromBlocks, of_apply, Sum.elim_inl, Sum.elim_inr,
      Matrix.zero_apply]
  all_goals first
    | rfl | apply L | apply R | apply sep
    | (rw [sym h]; first | apply L | apply R | apply sep)

-- Evaluating at one arm's roots kills the other arm, so the two weighted numerators
-- are determined separately even though only their sum enters the full determinant.

private lemma isolate {k : ℕ} {j : ℕ} {u : Fin (k + 1) → ℝ} {v : Fin (j + 1) → ℝ}
    (um : StrictMono u) (dis : ∀ i t, u i ≠ v t) {S S' T T' : ℝ[X]} {d e : ℝ}
    (sb : S.natDegree ≤ k) (sb' : S'.natDegree ≤ k)
    (eq : (X - C d) * (prodP u * prodP v) - S * prodP v - T * prodP u =
      (X - C e) * (prodP u * prodP v) - S' * prodP v - T' * prodP u) : S = S' := by
  apply Polynomial.eq_of_degrees_lt_of_eval_index_eq (s := univ) um.injective.injOn
  · rw [card_univ, Fintype.card_fin]
    exact degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le sb))
  · rw [card_univ, Fintype.card_fin]
    exact degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le sb'))
  · intro i _; have t := congrArg (Polynomial.eval (u i)) eq
    have nz : (prodP v).eval (u i) ≠ 0 := by
      simp only [prodP, eval_prod, eval_sub, eval_X, eval_C]
      exact prod_ne_zero_iff.mpr fun j _ ↦ sub_ne_zero.mpr (dis i j)
    simp only [eval_sub, eval_mul, prod_at, zero_mul, mul_zero, sub_zero, zero_sub, neg_inj] at t
    exact mul_right_cancel₀ nz t

private lemma unsplit {l r} {u : Fin (l + 1) → ℝ} {v : Fin (r + 1) → ℝ}
    (um : StrictMono u) (vm : StrictMono v) (dis : ∀ i j, u i ≠ v j)
    {P P' Q Q' : ℝ[X]} (pm : P.IsMonicOfDegree l) (pm' : P'.IsMonicOfDegree l)
    (qm : Q.IsMonicOfDegree r) (qm' : Q'.IsMonicOfDegree r)
    {a a' c c' d d' : ℝ} (ap : 0 < a) (ap' : 0 < a') (cp : 0 < c) (cp' : 0 < c')
    (eq : (X - C d) * (prodP u * prodP v) - C (a ^ 2) * P * prodP v - C (c ^ 2) * Q * prodP u =
      (X - C d') * (prodP u * prodP v) - C (a' ^ 2) * P' * prodP v - C (c' ^ 2) * Q' * prodP u) :
    a = a' ∧ P = P' ∧ c = c' ∧ Q = Q' ∧ d = d' := by
  have leq := isolate um dis ((natDegree_C_mul_le ..).trans pm.natDegree_eq.le)
    ((natDegree_C_mul_le ..).trans pm'.natDegree_eq.le) eq
  have req : C (c ^ 2) * Q = C (c' ^ 2) * Q' := by
    apply isolate vm (fun j i ↦ (dis i j).symm) ((natDegree_C_mul_le ..).trans qm.natDegree_eq.le)
      ((natDegree_C_mul_le ..).trans qm'.natDegree_eq.le) (d := d) (e := d')
      (T := C (a ^ 2) * P) (T' := C (a' ^ 2) * P')
    linear_combination eq
  obtain ⟨rfl, rfl⟩ := scalar_unique pm pm' ap ap' leq
  obtain ⟨rfl, rfl⟩ := scalar_unique qm qm' cp cp' req
  have nz := mul_ne_zero (prod_degree u).monic.ne_zero (prod_degree v).monic.ne_zero
  exact ⟨rfl, rfl, rfl, rfl, C_injective (sub_right_injective (mul_right_cancel₀ nz
    (sub_left_injective (sub_left_injective eq))))⟩

private lemma cut_char {l r} (H : Sq (size l r)) : (rightB H).charpoly =
    (H.submatrix (ri l r) (ri l r)).charpoly := by
  exact charpoly_reindex (@Fin.revPerm (r + 1)) (H.submatrix (ri l r) (ri l r))

/-- **Interior three-spectra reconstruction for Jacobi matrices.** Delete the site after the
first $l+1$ entries of a real symmetric tridiagonal matrix with positive subdiagonal. Its
left and right blocks have sizes $l+1$ and $r+1$. Let the proposed full eigenvalues be
$\lambda_1<\cdots<\lambda_N$, where $N=l+r+3$, and let the sorted block eigenvalues satisfy
$\lambda_j<\mu_j<\lambda_{j+1}$. A bijection labels each $\mu_j$ as a left or a right
eigenvalue. If each labeled list is in increasing order, there exists exactly one such
matrix with the specified three spectra, in the specified coordinate order. Each spectrum
is expressed by its monic characteristic polynomial. Shared block eigenvalues are excluded.

Source: J. Michor and G. Teschl, *Reconstructing Jacobi matrices from three spectra*, in
*Spectral Methods for Operators of Mathematical Physics* (2004), 151–154,
[DOI](https://doi.org/10.1007/978-3-0348-7947-7_9), read in
[arXiv:math/0211051v1](https://arxiv.org/pdf/math/0211051v1), Theorem 2.1, the strictly
interlacing case with disjoint left and right spectra, (2.7)–(2.10), pp. 2–3. -/
theorem existsUnique_of_three_spectra {l r : ℕ}
    (full : Fin ((l + 1) + (r + 1) + 1) → ℝ) (x : Fin ((l + 1) + (r + 1)) → ℝ)
    (label : Fin (l + 1) ⊕ Fin (r + 1) ≃ Fin ((l + 1) + (r + 1)))
    (fm : StrictMono full) (xm : StrictMono x)
    (gap : ∀ i, full i.castSucc < x i ∧ x i < full i.succ)
    (left : StrictMono (fun i ↦ x (label (.inl i))))
    (right : StrictMono (fun j ↦ x (label (.inr j)))) :
    ∃! H : Matrix (Fin ((l + 1) + (r + 1) + 1)) (Fin ((l + 1) + (r + 1) + 1)) ℝ,
      PositiveJacobi H ∧ H.charpoly = ∏ i, (X - C (full i)) ∧
      (H.submatrix (fun i : Fin (l + 1) ↦ ⟨i.val, by omega⟩)
        (fun i : Fin (l + 1) ↦ ⟨i.val, by omega⟩)).charpoly =
        ∏ i, (X - C (x (label (.inl i)))) ∧
      (H.submatrix (fun j : Fin (r + 1) ↦ ⟨l + 2 + j.val, by omega⟩)
        (fun j : Fin (r + 1) ↦ ⟨l + 2 + j.val, by omega⟩)).charpoly =
        ∏ j, (X - C (x (label (.inr j)))) := by
  let u := fun i ↦ x (label (.inl i)); let v := fun j ↦ x (label (.inr j))
  obtain ⟨d, w, wp, poly⟩ := interpolate_center fm xm gap
  obtain ⟨split, mixed⟩ := split_data x w label
  obtain ⟨a, ap, s, sm, sg, lc⟩ := normalized left (fun i ↦ wp (label (.inl i)))
  obtain ⟨c, cp, t, tm, tg, rc⟩ := normalized right (fun j ↦ wp (label (.inr j)))
  obtain ⟨A, ⟨ha, fu, sa⟩, ua⟩ := endpoint l u s left sm sg
  obtain ⟨B, ⟨hb, fv, sb⟩, ub⟩ := endpoint r v t right tm tg
  have de : ∀ i j, u i ≠ v j := fun i j eq ↦ Sum.inl_ne_inr (label.injective (xm.injective eq))
  let H := assembled A B a c d
  have gl : prodP full = (X - C d) * (prodP u * prodP v) -
      C (a ^ 2) * prodP s * prodP v - C (c ^ 2) * prodP t * prodP u := by
    refine poly.trans ((congrArg₂ (fun p q : ℝ[X] ↦ (X - C d) * p - q) split mixed).trans ?_)
    rw [lc, rc]; dsimp only [u, v]; ring
  have fH : H.charpoly = prodP full := by
    rw [show H.charpoly = (raw A B a c d).charpoly from charpoly_reindex .., raw_char, fu, fv, sa,
      sb, gl]
  have bl := blocks A B a c d
  refine ⟨H, ⟨assembled_shape ha hb ap cp, fH, ?_, ?_⟩, ?_⟩
  · exact (congrArg charpoly bl.1).trans fu
  · exact (cut_char H).symm.trans ((congrArg charpoly bl.2).trans fv)
  rintro M ⟨hs, mf, ml, mr⟩
  obtain ⟨a', ap', c', cp', d', form⟩ := decompose hs
  let L := leftB M; let R := rightB M
  have fL : L.charpoly = prodP u := ml
  have fR : R.charpoly = prodP v := (cut_char M).trans mr
  have frm : M = assembled L R a' c' d' := form
  have spec := (raw_char L R a' c' d').symm.trans ((charpoly_reindex (order l r) _).symm.trans
    ((congrArg charpoly frm).symm.trans mf))
  have both := spec.trans gl
  rw [fL, fR] at both
  obtain ⟨aa, ss, cc, tt, dd⟩ := unsplit left right de (char_degree (trim L)) (prod_degree s)
    (char_degree (trim R)) (prod_degree t) ap' ap cp' cp both
  have LA : L = A := ua _ ⟨(side_shapes hs).1, fL, ss⟩
  have RB : R = B := ub _ ⟨(side_shapes hs).2, fR, tt⟩
  rw [frm, aa, cc, dd, LA, RB]

end Matrix.JacobiInverse
