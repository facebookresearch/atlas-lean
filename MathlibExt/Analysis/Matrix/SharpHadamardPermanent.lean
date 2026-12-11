/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.Permanent
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.Linarith

/-!
# The sharp Hadamard bound for permanents

Normalize the squared column magnitudes to probability vectors. Averaging any two such
columns cannot decrease the permanent of their entrywise square roots. Among maximizers,
minimizing a secondary sum of squares therefore selects a matrix with identical columns.
-/

@[expose] public section

open Finset

namespace Matrix
namespace HadamardPermanent

-- The first index of these auxiliary arrays is the column index.
private abbrev Arr (n : ℕ) := Fin n → Fin n → ℝ
private abbrev simplex {n : ℕ} : Set (Arr n) :=
  {X | (∀ j i, 0 ≤ X j i) ∧ ∀ j, ∑ i, X j i = 1}

private noncomputable def score {n : ℕ} (X : Arr n) :=
  (Matrix.of fun i j ↦ Real.sqrt (X j i)).permanent

private noncomputable def mix {n : ℕ} (X : Arr n) (a b : Fin n) : Arr n :=
  fun j i ↦ (X j i + X (Equiv.swap a b j) i) / 2

private def energy {n : ℕ} (X : Arr n) := ∑ j, ∑ i, X j i ^ 2

private lemma compact {n : ℕ} : IsCompact (simplex (n := n)) := by
  have hcl : IsClosed (simplex (n := n)) := by
    have hh : simplex (n := n) = (⋂ j, ⋂ i, {X : Arr n | 0 ≤ X j i}) ∩
        ⋂ j, {X : Arr n | ∑ i, X j i = 1} := by ext; simp [simplex]
    rw [hh]
    apply IsClosed.inter
    · exact isClosed_iInter fun j ↦ isClosed_iInter fun i ↦ isClosed_le continuous_const
        (by fun_prop)
    · exact isClosed_iInter fun j ↦ isClosed_eq (by fun_prop) continuous_const
  apply IsCompact.of_isClosed_subset (isCompact_Icc (a := (0 : Arr n)) (b := fun _ _ ↦ 1)) hcl
  intro X h
  refine ⟨h.1, ?_⟩
  intro j i
  exact (single_le_sum (f := X j) (fun k _ ↦ h.1 j k) (mem_univ i)).trans_eq (h.2 j)

private lemma mix_mem {n : ℕ} {X : Arr n} (hx : X ∈ simplex) (a b : Fin n) :
    mix X a b ∈ simplex := by
  refine ⟨fun j i ↦ div_nonneg (add_nonneg (hx.1 ..) (hx.1 ..)) (by norm_num), ?_⟩
  intro j
  simp only [mix, ← sum_div, sum_add_distrib, hx.2]
  norm_num

private lemma pair_bound (a b c d u v : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (h₁ : u ^ 2 = (a ^ 2 + b ^ 2) / 2)
    (h₂ : v ^ 2 = (c ^ 2 + d ^ 2) / 2) : a * c + b * d ≤ 2 * u * v := by
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  calc (a * c + b * d) ^ 2 ≤ (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) := by
         nlinarith only [sq_nonneg (a * d - b * c)]
       _ = (2 * u * v) ^ 2 := by rw [mul_pow, mul_pow, h₁, h₂]; ring

-- Pair each product with the term from the swapped columns. Only the two chosen factors
-- change, so a two-coordinate Cauchy–Schwarz bound survives multiplication by the rest.
private lemma mix_score {n : ℕ} {X : Arr n} (hx : X ∈ simplex) {a b : Fin n} (hab : a ≠ b) :
    score X ≤ score (mix X a b) := by
  classical
  let τ := Equiv.swap a b
  have swap : score (fun j ↦ X (τ j)) = score X :=
    permanent_permute_rows τ (of fun i j ↦ Real.sqrt (X j i))
  have ht (σ : Equiv.Perm (Fin n)) :
      (∏ j, Real.sqrt (X j (σ j))) + (∏ j, Real.sqrt (X (τ j) (σ j))) ≤
        2 * ∏ j, Real.sqrt (mix X a b j (σ j)) := by
    let f j := Real.sqrt (X j (σ j))
    let g j := Real.sqrt (X (τ j) (σ j))
    let h j := Real.sqrt (mix X a b j (σ j))
    let T := (univ.erase a).erase b
    have factor (v : Fin n → ℝ) : ∏ j, v j = v a * (v b * ∏ j ∈ T, v j) := by
      rw [← mul_prod_erase _ _ (mem_univ a),
        ← mul_prod_erase _ _ (mem_erase.mpr ⟨Ne.symm hab, mem_univ b⟩)]
    have same (j : Fin n) (hj : j ∈ T) : g j = f j ∧ h j = f j := by
      have hja := (mem_erase.mp (mem_erase.mp hj).2).1
      have hjb := (mem_erase.mp hj).1
      have hz : mix X a b j (σ j) = X j (σ j) := by
        simp only [mix, Equiv.swap_apply_of_ne_of_ne hja hjb]
        ring
      simp only [g, h, f, τ, hz, Equiv.swap_apply_of_ne_of_ne hja hjb, and_self]
    have eqg := prod_congr (s₁ := T) rfl (fun j hj ↦ (same j hj).1)
    have eqh := prod_congr (s₁ := T) rfl (fun j hj ↦ (same j hj).2)
    have sq (j : Fin n) : (h j) ^ 2 = ((f j) ^ 2 + (g j) ^ 2) / 2 := by
      simp only [h, f, g, Real.sq_sqrt (hx.1 ..), Real.sq_sqrt ((mix_mem hx a b).1 ..)]
      rfl
    have hh := pair_bound (f a) (g a) (f b) (g b) (h a) (h b) (Real.sqrt_nonneg _)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (sq a) (sq b)
    have mulh := mul_le_mul_of_nonneg_right hh
      (prod_nonneg (s := T) (fun j _ ↦ Real.sqrt_nonneg (X j (σ j))))
    change (∏ j, f j) + (∏ j, g j) ≤ 2 * ∏ j, h j
    rw [factor f, factor g, factor h, eqg, eqh]
    dsimp only [f] at *
    linarith only [mulh]
  have total := sum_le_sum (s := univ) fun σ _ ↦ ht σ
  simp only [sum_add_distrib, ← Finset.mul_sum] at total
  change score X + score (fun j ↦ X (τ j)) ≤ 2 * score (mix X a b) at total
  rw [swap] at total
  linarith

private lemma mix_rigid {n : ℕ} (X : Arr n) (a b : Fin n) (hle : energy X ≤ energy (mix X a b)) :
    X a = X b := by
  let τ := Equiv.swap a b
  let diff (j i : Fin n) := (X j i - X (τ j) i) ^ 2
  have iden (j i : Fin n) : diff j i = 2 * (X j i ^ 2 + X (τ j) i ^ 2) -
      4 * (mix X a b j i) ^ 2 := by dsimp [diff, mix, τ]; ring
  have eq : (∑ j, ∑ i, diff j i) = 4 * (energy X - energy (mix X a b)) := by
    simp_rw [iden]
    simp only [sum_sub_distrib, ← Finset.mul_sum, sum_add_distrib, energy]
    rw [Equiv.sum_comp τ (fun j ↦ ∑ i, X j i ^ 2)]
    ring
  have hn (j : Fin n) : 0 ≤ ∑ i, diff j i := sum_nonneg fun i _ ↦ sq_nonneg _
  have hzero : ∑ j, ∑ i, diff j i = 0 :=
    le_antisymm (by linarith only [eq, hle]) (sum_nonneg fun j _ ↦ hn j)
  have row := (sum_eq_zero_iff_of_nonneg (fun j _ ↦ hn j)).mp hzero a (mem_univ _)
  funext i
  have h := (sum_eq_zero_iff_of_nonneg (fun i _ ↦ show 0 ≤ diff a i from sq_nonneg _)).mp row i
    (mem_univ i)
  simpa [diff, τ, sub_eq_zero] using h

private lemma optimum {n : ℕ} (hn : 0 < n) : ∃ X : Arr n, X ∈ simplex ∧
    (∀ Y : Arr n, Y ∈ simplex → score Y ≤ score X) ∧ ∀ a b, X a = X b := by
  have nonempty : (simplex (n := n)).Nonempty := by
    refine ⟨(fun _ i ↦ if i = (⟨0, hn⟩ : Fin n) then 1 else 0),
      fun _ i ↦ by dsimp; split <;> norm_num, ?_⟩
    intro j
    simp
  have cont : Continuous (score (n := n)) := by
    change Continuous (fun X : Arr n ↦ ∑ σ : Equiv.Perm (Fin n), ∏ j, Real.sqrt (X j (σ j)))
    fun_prop
  obtain ⟨M, hM, hm⟩ := compact.exists_isMaxOn nonempty cont.continuousOn
  let K := simplex (n := n) ∩ {Y | score Y = score M}
  have kc : IsCompact K := compact.inter_right (isClosed_eq cont continuous_const)
  have ce : Continuous (energy (n := n)) := by unfold energy; fun_prop
  obtain ⟨X, hX, hx⟩ := kc.exists_isMinOn (show K.Nonempty from ⟨M, hM, rfl⟩) ce.continuousOn
  refine ⟨X, hX.1, fun Y hy ↦ (hm hy).trans_eq hX.2.symm, ?_⟩
  intro a b
  by_cases hab : a = b
  · rw [hab]
  · have hy := mix_mem hX.1 a b
    have hm' : mix X a b ∈ K := ⟨hy, le_antisymm (hm hy) (hX.2 ▸ mix_score hX.1 hab)⟩
    exact mix_rigid X a b (hx hm')

private lemma prod_bound {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hs : ∑ i, x i = 1) : (∏ i, Real.sqrt (x i)) ≤ (Real.sqrt (n : ℝ))⁻¹ ^ n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hw : (∑ _ : Fin n, (n : ℝ)⁻¹) = 1 := by simp [hn'.ne']
  have h := Real.geom_mean_le_arith_mean_weighted univ (fun _ : Fin n ↦ (n : ℝ)⁻¹) x
    (fun _ _ ↦ inv_nonneg.mpr hn'.le) hw (fun i _ ↦ hx i)
  rw [← Finset.mul_sum, hs, mul_one] at h
  have hp := pow_le_pow_left₀ (prod_nonneg (s := univ) (fun i _ ↦ Real.rpow_nonneg (hx i) _)) h n
  rw [← prod_pow] at hp
  have hev (i : Fin n) : (x i ^ (n : ℝ)⁻¹) ^ n = x i := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (hx i), inv_mul_cancel₀ hn'.ne', Real.rpow_one]
  simp_rw [hev] at hp
  have hpow (k : ℕ) : Real.sqrt ((n : ℝ)⁻¹ ^ k) = (Real.sqrt (n : ℝ))⁻¹ ^ k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, Real.sqrt_mul (pow_nonneg (inv_nonneg.mpr hn'.le) _), ih, Real.sqrt_inv,
        pow_succ]
  simpa only [Real.sqrt_prod _ (fun i _ ↦ hx i), hpow] using Real.sqrt_le_sqrt hp

private lemma normalized {n : ℕ} (hn : 0 < n) (X : Arr n) (hx : X ∈ simplex) :
    score X ≤ (n.factorial : ℝ) / (Real.sqrt n) ^ n := by
  obtain ⟨Y, hy, hmax, hconst⟩ := optimum hn
  let a : Fin n := ⟨0, hn⟩
  let x := Y a
  have he (σ : Equiv.Perm (Fin n)) :
      (∏ j, Real.sqrt (Y j (σ j))) = ∏ j, Real.sqrt (x j) := by
    simp_rw [fun j ↦ congrFun (hconst j a) (σ j)]
    exact Equiv.prod_comp σ (fun j : Fin n ↦ Real.sqrt (x j))
  have hs : score Y = (n.factorial : ℝ) * (∏ j, Real.sqrt (x j)) := by
    simp only [score, permanent, of_apply, he, sum_const, card_univ, Fintype.card_perm,
      Fintype.card_fin, nsmul_eq_mul]
  refine (hmax X hx).trans ?_
  rw [hs, div_eq_mul_inv, ← inv_pow]
  exact mul_le_mul_of_nonneg_left (prod_bound hn x (hy.1 a) (hy.2 a)) (by positivity)

private lemma from_columns {n : ℕ} (hn : 0 < n) (A : Matrix (Fin n) (Fin n) ℂ) :
    ‖A.permanent‖ ≤ (n.factorial : ℝ) / (Real.sqrt n) ^ n *
      ∏ j, Real.sqrt (∑ i, ‖A i j‖ ^ 2) := by
  classical
  let c (j : Fin n) := ∑ i, ‖A i j‖ ^ 2
  have hc (j : Fin n) : 0 ≤ c j := sum_nonneg (fun i _ ↦ sq_nonneg _)
  by_cases hz : ∃ j, c j = 0
  · obtain ⟨j, hj⟩ := hz
    have hcol (i : Fin n) : A i j = 0 :=
      norm_eq_zero.mp ((sum_sq_eq_zero_iff univ (fun i ↦ ‖A i j‖)).mp hj i (mem_univ i))
    have hp : A.permanent = 0 := sum_eq_zero (fun σ _ ↦ prod_eq_zero (mem_univ j) (hcol (σ j)))
    rw [hp, norm_zero]
    positivity
  · push Not at hz
    let X : Arr n := fun j i ↦ ‖A i j‖ ^ 2 / c j
    have hx : X ∈ simplex := by
      refine ⟨fun j i ↦ div_nonneg (sq_nonneg _) (hc j), ?_⟩
      intro j
      dsimp [X]
      rw [← sum_div]
      exact div_self (hz j)
    have fac (i j : Fin n) : Real.sqrt (X j i) * Real.sqrt (c j) = ‖A i j‖ := by
      dsimp only [X]
      rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (norm_nonneg _),
        div_mul_cancel₀ _ (Real.sqrt_ne_zero'.mpr (lt_of_le_of_ne (hc j) (Ne.symm (hz j))))]
    have hs : ∑ σ : Equiv.Perm (Fin n), ∏ j, ‖A (σ j) j‖ =
        score X * ∏ j, Real.sqrt (c j) := by
      simp only [score, permanent, of_apply, Finset.sum_mul, ← prod_mul_distrib, fac]
    have hnorm : ‖A.permanent‖ ≤ ∑ σ : Equiv.Perm (Fin n), ∏ j, ‖A (σ j) j‖ := by
      simpa only [permanent, norm_prod] using
        norm_sum_le univ (fun σ : Equiv.Perm (Fin n) ↦ ∏ j, A (σ j) j)
    rw [hs] at hnorm
    exact hnorm.trans (mul_le_mul_of_nonneg_right (normalized hn X hx)
      (prod_nonneg fun _ _ ↦ Real.sqrt_nonneg _))

end HadamardPermanent

open HadamardPermanent in
/-- **Sharp Hadamard inequality for the permanent of a complex matrix.**
For $n\ge1$ and a complex $n$-by-$n$ matrix $A$ with columns $v_j$, one has
$|\operatorname{per}(A)|\le (n!/n^{n/2})\prod_j\|v_j\|_2$. The all-ones matrix attains this
bound: its permanent is $n!$ and each of its columns has Euclidean norm $\sqrt n$.

Source: E. Carlen, E. H. Lieb and M. Loss, *An inequality of Hadamard type for permanents*,
Methods and Applications of Analysis 13 (2006), no. 1, 1–18
(https://doi.org/10.4310/MAA.2006.v13.n1.a1), read in arXiv:math/0508096v1, Theorem 1.1,
(1.1), p. 1 (https://arxiv.org/pdf/math/0508096v1#page=1). The all-ones equality is verified
here directly; no classification of all maximizers is asserted. -/
theorem sharp_hadamard_permanent {n : ℕ} (hn : 0 < n) :
    let C := (n.factorial : ℝ) / (n : ℝ) ^ ((n : ℝ) / 2)
    let columns := fun A : Matrix (Fin n) (Fin n) ℂ ↦ ∏ j, Real.sqrt (∑ i, ‖A i j‖ ^ 2)
    let J : Matrix (Fin n) (Fin n) ℂ := of fun _ _ ↦ 1
    (∀ A : Matrix (Fin n) (Fin n) ℂ, ‖A.permanent‖ ≤ C * columns A) ∧
      ‖J.permanent‖ = C * columns J := by
  intro C columns J
  have hden : (n : ℝ) ^ ((n : ℝ) / 2) = (Real.sqrt n) ^ n := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]
    congr 1
    ring
  constructor
  · intro A
    dsimp only [C, columns]
    rw [hden]
    exact from_columns hn A
  · change ‖(of (fun (_ _ : Fin n) ↦ (1 : ℂ))).permanent‖ =
      (n.factorial : ℝ) / (n : ℝ) ^ ((n : ℝ) / 2) *
        ∏ _ : Fin n, Real.sqrt (∑ _ : Fin n, ‖(1 : ℂ)‖ ^ 2)
    rw [hden]
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    simp [permanent, Fintype.card_perm, Real.sqrt_ne_zero'.mpr hn']

end Matrix
