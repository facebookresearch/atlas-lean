/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.MvPolynomial.Stable
public import Mathlib.LinearAlgebra.Matrix.Permanent

import Mathlib.Data.Fin.Tuple.Sort

/-!
# The monotone column permanent theorem

Brändén, Haglund, Visontai, and Wagner, *Proof of the monotone column permanent conjecture*
(arXiv:1010.2565v2). The multivariate proof is adapted from the formalization in
`FormalizedPapers.Combinatorics.BrandenHaglundVisontaiWagner2010.MonotoneColumnPermanent`.
The univariate theorem follows by setting all column variables equal.
-/

@[expose] public section

open scoped BigOperators ComplexConjugate

namespace Matrix

attribute [local instance] Classical.propDecidable

private def UpperRight (z : ℂ) : Prop :=
  0 < z.im ∨ z.im = 0 ∧ 0 < z.re

private lemma upperRight_ne_zero {z : ℂ} (hz : UpperRight z) : z ≠ 0 := by
  rintro rfl
  rcases hz with h | ⟨_, h⟩ <;> exact (lt_irrefl (0 : ℝ)) h

private lemma upperRight_one : UpperRight 1 := by
  exact Or.inr ⟨by simp, by simp⟩

private lemma upperRight_add {z w : ℂ} (hz : UpperRight z) (hw : UpperRight w) :
    UpperRight (z + w) := by
  rcases hz with hz | ⟨hz, hz'⟩ <;> rcases hw with hw | ⟨hw, hw'⟩
  · exact Or.inl (by simpa using add_pos hz hw)
  · exact Or.inl (by simpa [Complex.add_im, hw] using hz)
  · exact Or.inl (by simpa [Complex.add_im, hz] using hw)
  · exact Or.inr ⟨by simp [hz, hw], by simpa using add_pos hz' hw'⟩

private lemma upperRight_pos_mul {z : ℂ} (hz : UpperRight z) {c : ℝ} (hc : 0 < c) :
    UpperRight ((c : ℂ) * z) := by
  rcases hz with hz | ⟨hz, hz'⟩
  · exact Or.inl (by simpa using mul_pos hc hz)
  · exact Or.inr ⟨by simp [hz], by simpa using mul_pos hc hz'⟩

private lemma upperRight_neg_of_not {z : ℂ} (hz : z ≠ 0) (hn : ¬ UpperRight z) :
    UpperRight (-z) := by
  have him : z.im ≤ 0 := le_of_not_gt (fun h => hn (Or.inl h))
  rcases him.lt_or_eq with hi | hi
  · exact Or.inl (by simpa using neg_pos.mpr hi)
  · have hr : z.re < 0 := by
      have hle : z.re ≤ 0 := le_of_not_gt (fun h => hn (Or.inr ⟨hi, h⟩))
      refine hle.lt_of_ne ?_
      intro h
      apply hz
      exact Complex.ext h hi
    exact Or.inr ⟨by simp [hi], by simpa using neg_pos.mpr hr⟩

private lemma upperRight_conj_inv {z : ℂ} (hz : UpperRight z) : UpperRight (conj z⁻¹) := by
  have hn : 0 < Complex.normSq z := Complex.normSq_pos.mpr (upperRight_ne_zero hz)
  rcases hz with hz | ⟨hz, hz'⟩
  · apply Or.inl
    simpa [Complex.inv_im] using div_pos hz hn
  · apply Or.inr
    constructor
    · simp [Complex.inv_im, hz]
    · simpa [Complex.inv_re] using div_pos hz' hn

private lemma upperRight_multiset_sum (s : Multiset ℂ)
    (hs : ∀ z ∈ s, UpperRight z) : s.sum = 0 ∨ UpperRight s.sum := by
  induction s using Multiset.induction_on with
  | empty => exact Or.inl rfl
  | cons a s ih =>
    have ha := hs a (Multiset.mem_cons_self a s)
    have hb := ih (fun z hz => hs z (Multiset.mem_cons_of_mem hz))
    rw [Multiset.sum_cons]
    rcases hb with hb | hb
    · exact Or.inr (by simpa [hb] using ha)
    · exact Or.inr (upperRight_add ha hb)

private lemma polynomial_sector_operator (p : Polynomial ℂ)
    (h0 : p.eval 0 ≠ 0)
    (hp : ∀ t : ℂ, UpperRight t → p.eval t ≠ 0)
    {a : ℂ} (ha : UpperRight a) {c : ℝ} (hc : 0 < c) :
    (c : ℂ) * p.eval 0 + a * p.derivative.eval 0 ≠ 0 := by
  have hp0 : p ≠ 0 := by
    intro h
    simp [h] at h0
  have hs : conj (p.derivative.eval 0 / p.eval 0) = 0 ∨
      UpperRight (conj (p.derivative.eval 0 / p.eval 0)) := by
    rw [(IsAlgClosed.splits p).eval_derivative_div_eval_of_ne_zero h0]
    rw [map_multiset_sum]
    apply upperRight_multiset_sum
    intro z hz
    rcases Multiset.mem_map.mp hz with ⟨v, hv, rfl⟩
    rcases Multiset.mem_map.mp hv with ⟨r, hr, rfl⟩
    have he : p.eval r = 0 := (Polynomial.mem_roots hp0).mp hr
    have hr0 : r ≠ 0 := by
      intro h
      exact h0 (h ▸ he)
    have hrn : ¬ UpperRight r := fun h => hp r h he
    simpa using upperRight_conj_inv (upperRight_neg_of_not hr0 hrn)
  have ht : UpperRight (conj ((c : ℂ) / a)) := by
    simpa [div_eq_mul_inv] using upperRight_pos_mul (upperRight_conj_inv ha) hc
  have hsum : UpperRight (conj ((c : ℂ) / a + p.derivative.eval 0 / p.eval 0)) := by
    rw [map_add]
    rcases hs with hs | hs
    · simpa [hs] using ht
    · exact upperRight_add ht hs
  have hne : (c : ℂ) / a + p.derivative.eval 0 / p.eval 0 ≠ 0 := by
    intro h
    exact upperRight_ne_zero hsum (by simp [h])
  have hf : (c : ℂ) * p.eval 0 + a * p.derivative.eval 0 =
      (a * p.eval 0) * ((c : ℂ) / a + p.derivative.eval 0 / p.eval 0) := by
    field_simp [upperRight_ne_zero ha, h0]
  rw [hf]
  exact mul_ne_zero (mul_ne_zero (upperRight_ne_zero ha) h0) hne

private lemma permanent_map {ι R S : Type*} [Fintype ι] [DecidableEq ι]
    [CommSemiring R] [CommSemiring S] (f : R →+* S) (M : Matrix ι ι R) :
    f M.permanent = Matrix.permanent (fun i j => f (M i j)) := by
  simp only [Matrix.permanent, map_sum, map_prod]

private lemma permanent_insertion {R : Type*} [CommSemiring R] {n : ℕ}
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) R) :
    M.permanent = ∑ e : Equiv.Perm (Fin n),
      ((M 0 0 * ∏ j, M (e j).succ j.succ) +
      ∑ j : Fin n, M (e j).succ 0 * M 0 j.succ *
        ∏ k ∈ Finset.univ.erase j, M (e k).succ k.succ) := by
  classical
  rw [Matrix.permanent,
    ← Equiv.sum_comp (Equiv.Perm.decomposeFin.symm :
      Fin (n + 1) × Equiv.Perm (Fin n) ≃ Equiv.Perm (Fin (n + 1))),
    Fintype.sum_prod_type, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  rw [Fin.sum_univ_succ]
  congr 1
  · simp [Fin.prod_univ_succ]
  · rw [← Equiv.sum_comp e]
    apply Finset.sum_congr rfl
    intro j _
    rw [Fin.prod_univ_succ]
    simp only [Equiv.Perm.decomposeFin_symm_apply_zero,
      Equiv.Perm.decomposeFin_symm_apply_succ]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
    simp only [Equiv.swap_apply_right]
    rw [mul_assoc]
    congr 2
    apply Finset.prod_congr rfl
    intro k hk
    rw [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) ?_]
    exact fun h => (Finset.ne_of_mem_erase hk) (e.injective (Fin.succ_injective _ h))

private def FerrersShape {n : ℕ} (B : Fin n → Fin n → Prop) : Prop :=
  (∀ i i' j, i ≤ i' → B i j → B i' j) ∧
  (∀ i j j', j ≤ j' → B i j' → B i j)

private noncomputable abbrev ferrersEntry {n : ℕ} (B : Fin n → Fin n → Prop)
    {R : Type*} (x y : Fin n → R) : Matrix (Fin n) (Fin n) R :=
  fun i j => if B i j then y j else x i

private lemma ferrers_dual_shape {n : ℕ} {B : Fin n → Fin n → Prop} (hB : FerrersShape B) :
    FerrersShape (fun i j => ¬ B j i) := by
  constructor
  · intro i i' j hii' hi hb
    exact hi (hB.2 j i i' hii' hb)
  · intro i j j' hjj' hj hb
    exact hj (hB.1 j j' i hjj' hb)

private lemma ferrers_dual_permanent {R : Type*} [CommSemiring R] {n : ℕ}
    (B : Fin n → Fin n → Prop) (x y : Fin n → R) :
    (ferrersEntry (fun i j => ¬ B j i) y x).permanent =
      (ferrersEntry B x y).permanent := by
  classical
  have he : ferrersEntry (fun i j => ¬ B j i) y x = (ferrersEntry B x y).transpose := by
    ext i j
    simp [ferrersEntry, Matrix.transpose_apply]
  rw [he, Matrix.permanent_transpose]

private noncomputable def ferrersLine {n : ℕ} (B : Fin (n + 1) → Fin (n + 1) → Prop)
    (x y : Fin (n + 1) → ℂ) : Polynomial ℂ :=
  Matrix.permanent (fun i j : Fin n =>
    Polynomial.C (ferrersEntry B x y i.succ j.succ) +
      if B i.succ 0 then Polynomial.X else 0)

private lemma ferrersLine_eval {n : ℕ} (B : Fin (n + 1) → Fin (n + 1) → Prop)
    (hB : FerrersShape B) (x y : Fin (n + 1) → ℂ) (t : ℂ) :
    (ferrersLine B x y).eval t =
      (ferrersEntry (fun i j : Fin n => B i.succ j.succ)
        (fun i => x i.succ + if B i.succ 0 then t else 0)
        (fun j => y j.succ + t)).permanent := by
  classical
  simp only [ferrersLine, Matrix.permanent, Polynomial.eval_finsetSum, Polynomial.eval_prod]
  apply Finset.sum_congr rfl
  intro e _
  apply Finset.prod_congr rfl
  intro j _
  by_cases hij : B (e j).succ j.succ
  · have hi : B (e j).succ 0 := hB.2 _ _ _ (Fin.zero_le _) hij
    simp [ferrersEntry, hij, hi]
  · simp only [ferrersEntry, ite_eq_right hij, Polynomial.eval_add, Polynomial.eval_C]
    split_ifs <;> simp

private lemma ferrersLine_zero {n : ℕ} (B : Fin (n + 1) → Fin (n + 1) → Prop)
    (x y : Fin (n + 1) → ℂ) :
    (ferrersLine B x y).eval 0 =
      Matrix.permanent (fun i j : Fin n => ferrersEntry B x y i.succ j.succ) := by
  classical
  simp only [ferrersLine, Matrix.permanent, Polynomial.eval_finsetSum, Polynomial.eval_prod]
  apply Finset.sum_congr rfl
  intro e _
  apply Finset.prod_congr rfl
  intro j _
  by_cases hi : B (e j).succ 0 <;> simp [hi]

private lemma ferrersLine_derivative {n : ℕ} (B : Fin (n + 1) → Fin (n + 1) → Prop)
    (x y : Fin (n + 1) → ℂ) :
    (ferrersLine B x y).derivative.eval 0 =
      ∑ e : Equiv.Perm (Fin n), ∑ j : Fin n,
        if B (e j).succ 0 then
          ∏ k ∈ Finset.univ.erase j, ferrersEntry B x y (e k).succ k.succ else 0 := by
  classical
  simp only [ferrersLine, Matrix.permanent, Polynomial.derivative_sum,
    Polynomial.derivative_prod_finset, Polynomial.eval_finsetSum,
    Polynomial.eval_mul, Polynomial.eval_prod]
  apply Finset.sum_congr rfl
  intro e _
  apply Finset.sum_congr rfl
  intro j _
  have he : ∀ k : Fin n,
      (Polynomial.C (ferrersEntry B x y (e k).succ k.succ) +
        if B (e k).succ 0 then Polynomial.X else 0).eval 0 =
          ferrersEntry B x y (e k).succ k.succ := by
    intro k
    split_ifs <;> simp
  simp only [he]
  split_ifs <;> simp

private lemma ferrers_recurrence {n : ℕ} (B : Fin (n + 1) → Fin (n + 1) → Prop)
    (hB : FerrersShape B) (h00 : ¬ B 0 0) (x y : Fin (n + 1) → ℂ) :
    (ferrersEntry B x y).permanent = x 0 *
      (((1 + ∑ i : Fin n, if B i.succ 0 then 0 else 1 : ℝ) : ℂ) *
        (ferrersLine B x y).eval 0 + y 0 * (ferrersLine B x y).derivative.eval 0) := by
  classical
  have hrow : ∀ j, ¬ B 0 j := fun j hj => h00 (hB.2 0 0 j (Fin.zero_le j) hj)
  have heq (e : Equiv.Perm (Fin n)) (j : Fin n) :
      ferrersEntry B x y (e j).succ 0 * ferrersEntry B x y 0 j.succ *
          (∏ k ∈ Finset.univ.erase j, ferrersEntry B x y (e k).succ k.succ) =
      x 0 * ((if B (e j).succ 0 then 0 else 1) *
          (∏ k, ferrersEntry B x y (e k).succ k.succ) +
        y 0 * (if B (e j).succ 0 then
          ∏ k ∈ Finset.univ.erase j, ferrersEntry B x y (e k).succ k.succ else 0)) := by
    by_cases hj : B (e j).succ 0
    · simp [ferrersEntry, hj, hrow, mul_comm, mul_assoc]
    · have hij : ¬ B (e j).succ j.succ := fun h => hj (hB.2 _ _ _ (Fin.zero_le _) h)
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
      simp [ferrersEntry, hj, hij, hrow, mul_comm, mul_assoc]
  have hs (e : Equiv.Perm (Fin n)) :
      (∑ j : Fin n, if B (e j).succ 0 then (0 : ℂ) else 1) =
        ∑ i : Fin n, if B i.succ 0 then (0 : ℂ) else 1 :=
    Equiv.sum_comp e (fun i : Fin n => if B i.succ 0 then (0 : ℂ) else 1)
  rw [permanent_insertion, ferrersLine_zero, ferrersLine_derivative]
  push_cast
  simp only [apply_ite Complex.ofReal, Complex.ofReal_zero, Complex.ofReal_one,
    Matrix.permanent]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  rw [show ferrersEntry B x y 0 0 = x 0 by simp [ferrersEntry, h00]]
  simp_rw [heq, ← Finset.mul_sum, Finset.sum_add_distrib,
    ← Finset.sum_mul, ← Finset.mul_sum, hs]
  ring

private lemma ferrers_nonzero : ∀ (n : ℕ) (B : Fin n → Fin n → Prop), FerrersShape B →
    ∀ x y : Fin n → ℂ, (∀ i, UpperRight (x i)) → (∀ j, UpperRight (y j)) →
      (ferrersEntry B x y).permanent ≠ 0 := by
  intro n
  induction n with
  | zero =>
    intro B hB x y hx hy
    simp [Matrix.permanent]
  | succ n ih =>
    have step (B : Fin (n + 1) → Fin (n + 1) → Prop)
        (hB : FerrersShape B) (h00 : ¬ B 0 0)
        (x y : Fin (n + 1) → ℂ) (hx : ∀ i, UpperRight (x i))
        (hy : ∀ j, UpperRight (y j)) : (ferrersEntry B x y).permanent ≠ 0 := by
      have hb : FerrersShape (fun i j : Fin n => B i.succ j.succ) := by
        exact ⟨fun i i' j hi => hB.1 _ _ _ (Fin.succ_le_succ_iff.mpr hi),
          fun i j j' hj => hB.2 _ _ _ (Fin.succ_le_succ_iff.mpr hj)⟩
      have hp0 : (ferrersLine B x y).eval 0 ≠ 0 := by
        rw [ferrersLine_zero]
        exact ih _ hb (fun i => x i.succ) (fun j => y j.succ)
          (fun i => hx i.succ) (fun j => hy j.succ)
      have hp : ∀ t : ℂ, UpperRight t → (ferrersLine B x y).eval t ≠ 0 := by
        intro t ht
        rw [ferrersLine_eval B hB]
        apply ih _ hb
        · intro i
          split_ifs
          · exact upperRight_add (hx _) ht
          · simpa using hx i.succ
        · intro j
          exact upperRight_add (hy _) ht
      have hc : 0 < (1 + ∑ i : Fin n, if B i.succ 0 then 0 else 1 : ℝ) := by
        have hh : 0 ≤ ∑ i : Fin n, if B i.succ 0 then (0 : ℝ) else 1 := by
          apply Finset.sum_nonneg
          intro i _
          split_ifs <;> positivity
        linarith
      rw [ferrers_recurrence B hB h00]
      exact mul_ne_zero (upperRight_ne_zero (hx 0))
        (polynomial_sector_operator _ hp0 hp (hy 0) hc)
    intro B hB x y hx hy
    by_cases h00 : B 0 0
    · rw [← ferrers_dual_permanent B x y]
      exact step _ (ferrers_dual_shape hB) (not_not.mpr h00) y x hy hx
    · exact step B hB h00 x y hx hy

private lemma permanent_mul_columns {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommSemiring R] (M : Matrix ι ι R) (c : ι → R) :
    Matrix.permanent (fun i j => c j * M i j) = (∏ j, c j) * M.permanent := by
  simp only [Matrix.permanent, Finset.prod_mul_distrib, Finset.mul_sum]

private lemma permanent_reindex {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommSemiring R] (M : Matrix ι ι R) (r c : Equiv.Perm ι) :
    (M.submatrix r c).permanent = M.permanent := by
  change ((M.submatrix id c).submatrix r id).permanent = _
  rw [Matrix.permanent_permute_cols, Matrix.permanent_permute_rows]

private lemma binary_columns_nonzero (n : ℕ) (k : Fin n → ℕ) (w : Fin n → ℂ)
    (hw : ∀ j, 0 < (w j).im) :
    Matrix.permanent (fun i j : Fin n => w j + if i.val < k j then 1 else 0) ≠ 0 := by
  classical
  let e : Equiv.Perm (Fin n) := Fin.revPerm.trans (Tuple.sort k)
  have he : Antitone (fun j => k (e j)) := by
    intro j j' hj
    exact Tuple.monotone_sort k (Fin.rev_le_rev.mpr hj)
  let B : Fin n → Fin n → Prop := fun i j => i.rev.val < k (e j)
  have hB : FerrersShape B := by
    constructor
    · intro i i' j hii' hij
      exact lt_of_le_of_lt (Fin.rev_le_rev.mpr hii') hij
    · intro i j j' hjj' hij
      exact lt_of_lt_of_le hij (he hjj')
  have hw0 (j : Fin n) : w j ≠ 0 := upperRight_ne_zero (Or.inl (hw j))
  have hy (j : Fin n) : UpperRight (conj (1 + (w (e j))⁻¹)) := by
    simpa using upperRight_add upperRight_one (upperRight_conj_inv (Or.inl (hw (e j))))
  have hp := ferrers_nonzero n B hB (fun _ => 1)
    (fun j => conj (1 + (w (e j))⁻¹)) (fun _ => upperRight_one) hy
  have hq : (ferrersEntry B (fun _ => (1 : ℂ))
      (fun j => 1 + (w (e j))⁻¹)).permanent ≠ 0 := by
    intro h
    apply hp
    have hc := congrArg conj h
    rw [permanent_map, map_zero] at hc
    convert hc using 1
    congr 1
    ext i j
    by_cases hij : B i j <;> simp [ferrersEntry, hij]
  have hprod : (∏ j, w (e j)) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun j _ => hw0 _)
  have hmul := mul_ne_zero hprod hq
  rw [← permanent_mul_columns] at hmul
  have hmat : Matrix.of (fun i j : Fin n => w (e j) *
      ferrersEntry B (fun _ => (1 : ℂ)) (fun j => 1 + (w (e j))⁻¹) i j) =
      (Matrix.of (fun i j : Fin n => w j + if i.val < k j then 1 else 0)).submatrix
        Fin.revPerm e := by
    ext i j
    simp only [Matrix.of_apply, Matrix.submatrix_apply, Fin.revPerm_apply]
    dsimp only [ferrersEntry, B]
    split_ifs <;> simp [mul_add, hw0]
  change (Matrix.of (fun i j : Fin n => w (e j) *
    ferrersEntry B (fun _ => (1 : ℂ)) (fun j => 1 + (w (e j))⁻¹) i j)).permanent ≠ 0 at hmul
  rw [hmat, permanent_reindex] at hmul
  exact hmul

private lemma vector_prefix_expansion (n : ℕ) (v : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    v i = v (Fin.last n) + ∑ k : Fin n,
      (v k.castSucc - v k.succ) * (if i.val < k.val + 1 then 1 else 0) := by
  induction n with
  | zero =>
    have hi : i = Fin.last 0 := Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ i.isLt))
    simp [hi]
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    cases i using Fin.cases with
    | zero =>
      have hh := ih (fun j => v j.succ) 0
      simp only [Fin.val_zero, Fin.val_succ, Nat.zero_lt_succ, ite_true,
        mul_one, Fin.succ_last, Fin.castSucc_zero] at hh ⊢
      simp only [Fin.succ_castSucc] at hh
      linarith
    | succ i =>
      have hh := ih (fun j => v j.succ) i
      have hn : ¬ i.val + 1 < 1 := Nat.not_lt.mpr (Nat.le_add_left 1 i.val)
      simpa only [Fin.val_succ, Fin.val_zero, Fin.succ_last, Fin.castSucc_zero,
        hn, ite_false, mul_zero, zero_add, Nat.add_lt_add_iff_right,
        Fin.succ_castSucc] using hh

private noncomputable def columnLinear {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (j : Fin n) :
    (Fin n → ℂ) →ₗ[ℂ] ℂ where
  toFun v := ∑ e : Equiv.Perm (Fin n), v (e j) *
    ∏ k ∈ Finset.univ.erase j, M (e k) k
  map_add' v u := by simp [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' c v := by simp [Finset.mul_sum, mul_assoc]

private lemma columnLinear_eq_permanent {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (j : Fin n)
    (v : Fin n → ℂ) : columnLinear M j v = (M.updateCol j v).permanent := by
  classical
  simp only [columnLinear, LinearMap.coe_mk, AddHom.coe_mk, Matrix.permanent]
  apply Finset.sum_congr rfl
  intro e _
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j), Matrix.updateCol_self]
  congr 1
  apply Finset.prod_congr rfl
  intro k hk
  rw [Matrix.updateCol_ne (Finset.ne_of_mem_erase hk)]

private lemma columnLinear_self {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (j : Fin n) :
    columnLinear M j (fun i => M i j) = M.permanent := by
  rw [columnLinear_eq_permanent, Matrix.updateCol_eq_self]

private noncomputable def imaginaryFunctional {n : ℕ}
    (L : (Fin n → ℂ) →ₗ[ℂ] ℂ) (g : ℂ) : (Fin n → ℝ) →ₗ[ℝ] ℝ where
  toFun v := (L (fun i => (v i : ℂ)) / g).im
  map_add' v u := by
    have he : (fun i => ((v + u) i : ℂ)) =
        (fun i => (v i : ℂ)) + (fun i => (u i : ℂ)) := by ext i; simp
    rw [he, map_add, add_div, Complex.add_im]
  map_smul' c v := by
    have he : (fun i => ((c • v) i : ℂ)) = (c : ℂ) • (fun i => (v i : ℂ)) := by
      ext i
      simp
    rw [he, map_smul]
    simp only [smul_eq_mul, mul_div_assoc, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, RingHom.id_apply]

private lemma functional_nonneg_on_antitone {n : ℕ} (F : (Fin n → ℝ) →ₗ[ℝ] ℝ)
    (h1 : F (fun _ => 1) = 0)
    (hp : ∀ k : ℕ, 0 ≤ F (fun i => if i.val < k then 1 else 0))
    (v : Fin n → ℝ) (hv : Antitone v) : 0 ≤ F v := by
  cases n with
  | zero =>
    have he : v = 0 := by ext i; exact Fin.elim0 i
    rw [he, map_zero]
  | succ n =>
    have he : v = v (Fin.last n) • (fun _ => 1) + ∑ k : Fin n,
        (v k.castSucc - v k.succ) • (fun i : Fin (n + 1) =>
          if i.val < k.val + 1 then 1 else 0) := by
      ext i
      simpa using vector_prefix_expansion n v i
    rw [he, map_add, map_smul, h1, smul_zero, zero_add, map_sum]
    apply Finset.sum_nonneg
    intro k _
    rw [map_smul]
    exact mul_nonneg (sub_nonneg.mpr (hv (Fin.castSucc_le_succ k))) (hp _)

private lemma linear_shift {n : ℕ} (L : (Fin n → ℂ) →ₗ[ℂ] ℂ)
    (v : Fin n → ℝ) (z : ℂ) :
    L (fun i => z + (v i : ℂ)) = z * L (fun _ => 1) + L (fun i => (v i : ℂ)) := by
  have he : (fun i => z + (v i : ℂ)) =
      z • (fun _ => (1 : ℂ)) + (fun i => (v i : ℂ)) := by ext i; simp
  rw [he, map_add, map_smul]
  rfl

private lemma linear_prefix_cone {n : ℕ} (L : (Fin n → ℂ) →ₗ[ℂ] ℂ)
    (hp : ∀ (k : ℕ) (z : ℂ), 0 < z.im →
      L (fun i => z + ((if i.val < k then 1 else 0 : ℝ) : ℂ)) ≠ 0)
    (v : Fin n → ℝ) (hv : Antitone v) (z : ℂ) (hz : 0 < z.im) :
    L (fun i => z + (v i : ℂ)) ≠ 0 := by
  let g : ℂ := L (fun _ => 1)
  have hg : g ≠ 0 := by
    intro h
    have hh := hp 0 Complex.I (by simp)
    simp only [Nat.not_lt_zero, ite_false, Complex.ofReal_zero, add_zero] at hh
    have he : (fun _ : Fin n => Complex.I) = Complex.I • (fun _ : Fin n => (1 : ℂ)) := by
      ext i
      simp
    rw [he, map_smul] at hh
    exact hh (by change Complex.I * g = 0; rw [h, mul_zero])
  let F := imaginaryFunctional L g
  have h1 : F (fun _ => 1) = 0 := by
    change (L (fun _ => ((1 : ℝ) : ℂ)) / g).im = 0
    change (g / g).im = 0
    rw [div_self hg]
    rfl
  have hF : ∀ k : ℕ, 0 ≤ F (fun i => if i.val < k then 1 else 0) := by
    intro k
    let v₀ : Fin n → ℝ := fun i => if i.val < k then 1 else 0
    change 0 ≤ (L (fun i => (v₀ i : ℂ)) / g).im
    by_contra hn
    have hh : 0 < (-(L (fun i => (v₀ i : ℂ)) / g)).im := by
      simpa only [Complex.neg_im, neg_pos] using lt_of_not_ge hn
    have hc := hp k (-(L (fun i => (v₀ i : ℂ)) / g)) hh
    change L (fun i => -(L (fun i => (v₀ i : ℂ)) / g) + (v₀ i : ℂ)) ≠ 0 at hc
    rw [linear_shift] at hc
    apply hc
    change -(L (fun i => (v₀ i : ℂ)) / g) * g + L (fun i => (v₀ i : ℂ)) = 0
    field_simp
    ring
  have hvF := functional_nonneg_on_antitone F h1 hF v hv
  change 0 ≤ (L (fun i => (v i : ℂ)) / g).im at hvF
  have hsum : z + L (fun i => (v i : ℂ)) / g ≠ 0 :=
    upperRight_ne_zero
      (Or.inl (by simpa only [Complex.add_im] using add_pos_of_pos_of_nonneg hz hvF))
  rw [linear_shift]
  have he : z * L (fun _ => 1) + L (fun i => (v i : ℂ)) =
      (z + L (fun i => (v i : ℂ)) / g) * g := by
    change z * g + L (fun i => (v i : ℂ)) = _
    field_simp
  rw [he]
  exact mul_ne_zero hsum hg

private lemma columnLinear_shifted {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (w : Fin n → ℂ) (j : Fin n) (v : Fin n → ℝ) (z : ℂ) :
    columnLinear (Matrix.of (fun i k => w k + (A i k : ℂ))) j
        (fun i => z + (v i : ℂ)) =
      Matrix.permanent (fun i k => Function.update w j z k +
        ((A.updateCol j v) i k : ℂ)) := by
  classical
  rw [columnLinear_eq_permanent]
  congr 1
  ext i k
  by_cases hk : k = j
  · subst k
    simp
  · simp [Matrix.updateCol_ne hk, Function.update_of_ne hk]

private lemma monotone_columns_nonzero (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : ∀ j, Antitone (fun i => A i j)) (w : Fin n → ℂ)
    (hw : ∀ j, 0 < (w j).im) :
    Matrix.permanent (fun i j => w j + (A i j : ℂ)) ≠ 0 := by
  classical
  have all (S : Finset (Fin n)) :
      ∀ (A : Matrix (Fin n) (Fin n) ℝ), (∀ j, Antitone (fun i => A i j)) →
      (∀ j ∉ S, ∃ k : ℕ, ∀ i, A i j = if i.val < k then 1 else 0) →
      ∀ w : Fin n → ℂ, (∀ j, 0 < (w j).im) →
        Matrix.permanent (fun i j => w j + (A i j : ℂ)) ≠ 0 := by
    induction S using Finset.induction_on with
    | empty =>
      intro A hA hb w hw
      choose k hk using fun j => hb j (by simp)
      have he : (fun i j => w j + (A i j : ℂ)) =
          (fun i j : Fin n => w j + if i.val < k j then 1 else 0) := by
        ext i j
        rw [hk]
        split_ifs <;> simp
      rw [he]
      exact binary_columns_nonzero n k w hw
    | @insert j S hj ih =>
      intro A hA hb w hw
      let L := columnLinear (Matrix.of (fun i k => w k + (A i k : ℂ))) j
      have hp (k : ℕ) (z : ℂ) (hz : 0 < z.im) :
          L (fun i => z + ((if i.val < k then 1 else 0 : ℝ) : ℂ)) ≠ 0 := by
        let v : Fin n → ℝ := fun i => if i.val < k then 1 else 0
        have hv : Antitone v := by
          intro i i' hii'
          dsimp [v]
          by_cases hi' : i'.val < k
          · have hi : i.val < k := lt_of_le_of_lt hii' hi'
            simp only [hi, hi', ite_true, le_refl]
          · rw [ite_eq_right hi']
            split_ifs
            · exact zero_le_one
            · exact le_rfl
        have ha : ∀ c, Antitone (fun i => (A.updateCol j v) i c) := by
          intro c
          by_cases hc : c = j
          · subst c
            simpa only [Matrix.updateCol_self] using hv
          · simpa only [Matrix.updateCol_ne hc] using hA c
        have hb' : ∀ c ∉ S, ∃ k : ℕ, ∀ i,
            (A.updateCol j v) i c = if i.val < k then 1 else 0 := by
          intro c hc
          by_cases hcj : c = j
          · subst c
            exact ⟨k, fun i => by rw [Matrix.updateCol_self]⟩
          · obtain ⟨k', hk'⟩ := hb c (by simp [hcj, hc])
            exact ⟨k', fun i => by rw [Matrix.updateCol_ne hcj]; exact hk' i⟩
        have hw' : ∀ c, 0 < (Function.update w j z c).im := by
          intro c
          by_cases hc : c = j
          · subst c
            simpa using hz
          · simpa [Function.update_of_ne hc] using hw c
        have hn := ih (A.updateCol j v) ha hb' (Function.update w j z) hw'
        change columnLinear (Matrix.of (fun i c => w c + (A i c : ℂ))) j
          (fun i => z + (v i : ℂ)) ≠ 0
        rw [columnLinear_shifted]
        exact hn
      have hn := linear_prefix_cone L hp (fun i => A i j) (hA j) (w j) (hw j)
      change columnLinear (Matrix.of (fun i c => w c + (A i c : ℂ))) j
        (fun i => w j + (A i j : ℂ)) ≠ 0 at hn
      have he := columnLinear_self (Matrix.of (fun i c => w c + (A i c : ℂ))) j
      simp only [Matrix.of_apply] at he
      rw [he] at hn
      exact hn
  exact all Finset.univ A hA (by simp) w hw

/-- The multivariate monotone column permanent theorem. If each column of a real square
matrix is weakly decreasing, the permanent with entries `X j + C (A i j)` is real stable
after embedding its coefficients into `ℂ`. -/
theorem isRealStable_permanent_add_column_vars_of_antitone {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : ∀ j, Antitone (fun i => A i j)) :
    let p : MvPolynomial (Fin n) ℝ :=
      Matrix.permanent (fun i j => MvPolynomial.X j + MvPolynomial.C (A i j))
    (MvPolynomial.map (algebraMap ℝ ℂ) p).IsRealStable := by
  dsimp only
  constructor
  · rw [MvPolynomial.map_map]
    have hcomp : (starRingEnd ℂ).comp (algebraMap ℝ ℂ) = algebraMap ℝ ℂ := by
      ext x
      simp
    rw [hcomp]
  · intro w hw
    rw [← MvPolynomial.eval₂_eq_eval_map]
    have hn := monotone_columns_nonzero n A hA w hw
    simpa only [Matrix.permanent, MvPolynomial.eval₂_sum, MvPolynomial.eval₂_prod,
      MvPolynomial.eval₂_add, MvPolynomial.eval₂_X, MvPolynomial.eval₂_C,
      Complex.coe_algebraMap] using hn


/-- The monotone column permanent theorem. If each column of a real square matrix `A` is
weakly increasing, the permanent of the polynomial matrix `A + X J`, with `J` the
all-ones matrix, has only real roots. -/
theorem isRealRooted_permanent_add_X_of_monotone {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : ∀ j, Monotone (fun i => A i j)) :
    (((A.map Polynomial.C + Matrix.of fun _ _ => Polynomial.X).permanent :
      Polynomial ℝ).map (algebraMap ℝ ℂ)).IsRealRooted := by
  let B := A.submatrix Fin.revPerm id
  have hB : ∀ j, Antitone (fun i => B i j) :=
    fun j _ _ hij => hA j (Fin.rev_le_rev.mpr hij)
  let p : MvPolynomial (Fin n) ℂ := MvPolynomial.map (algebraMap ℝ ℂ)
    (Matrix.permanent (fun i j => MvPolynomial.X j + MvPolynomial.C (B i j)))
  have hp : p.IsRealStable := isRealStable_permanent_add_column_vars_of_antitone B hB
  let M : Matrix (Fin n) (Fin n) (Polynomial ℝ) :=
    B.map Polynomial.C + Matrix.of fun _ _ => Polynomial.X
  let q := M.permanent.map (algebraMap ℝ ℂ)
  have heval (z : ℂ) : q.eval z = MvPolynomial.eval (fun _ => z) p := by
    dsimp only [q, p]
    rw [Polynomial.eval_map, ← MvPolynomial.eval₂_eq_eval_map]
    change Polynomial.eval₂RingHom (algebraMap ℝ ℂ) z M.permanent =
      MvPolynomial.eval₂Hom (algebraMap ℝ ℂ) (fun _ => z) _
    rw [permanent_map (Polynomial.eval₂RingHom (algebraMap ℝ ℂ) z) M,
      permanent_map (MvPolynomial.eval₂Hom (algebraMap ℝ ℂ) (fun _ => z))
        (fun i j => MvPolynomial.X j + MvPolynomial.C (B i j))]
    congr 1
    ext i j
    simp [M, add_comm]
  have hnonvanishing (z : ℂ) (hz : 0 < z.im) : q.eval z ≠ 0 := by
    rw [heval]
    exact hp.2 (fun _ => z) (fun _ => hz)
  have hq0 : q ≠ 0 := by
    intro h
    exact hnonvanishing Complex.I (by simp) (by simp [h])
  have hreal : q.map (starRingEnd ℂ) = q := by
    rw [show q = M.permanent.map (algebraMap ℝ ℂ) from rfl, Polynomial.map_map]
    congr 1
    ext x
    simp
  have hq : q.IsRealRooted := Polynomial.isRealRooted_of_map_star_eq_self_of_roots_im_nonpos
    q hq0 hreal (fun z hz => le_of_not_gt fun him =>
      hnonvanishing z him ((Polynomial.mem_roots hq0).mp hz))
  change (M.permanent.map (algebraMap ℝ ℂ)).IsRealRooted at hq
  have hM : M = (A.map Polynomial.C + Matrix.of fun _ _ => Polynomial.X).submatrix
      Fin.revPerm id := rfl
  rwa [hM, Matrix.permanent_permute_cols] at hq

end Matrix
