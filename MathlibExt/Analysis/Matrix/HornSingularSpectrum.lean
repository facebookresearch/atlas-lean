/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.SingularValues
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Analysis.InnerProductSpace.Adjoint
import MathlibExt.LinearAlgebra.Matrix.UnitaryBetween
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The nonsingular Weyl–Horn inverse singular value theorem

Given target eigenvalues and singular values, construct an upper triangular matrix in the
two-sided unitary orbit of the positive diagonal matrix of singular values. Two adjacent
singular values bracketing the next target modulus are replaced by their product divided by
that modulus. This preserves the remaining prefix inequalities, even when values coincide.
Finally attach phases to the diagonal and identify the singular values via the Gram matrix.
-/

public section

open Matrix Finset Polynomial
open scoped Matrix

namespace Matrix
namespace HornInverse

private abbrev Mat (I : Type*) := Matrix I I ℂ
private abbrev D {I : Type*} [DecidableEq I] (s : I → ℝ) : Mat I := diagonal fun i ↦ (s i : ℂ)

-- Two-sided isometric equivalence; independent input and output index types make it possible
-- to move the split singular pair to its convenient position on each side independently.
private abbrev Rel {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (A : Mat I) (B : Mat J) := ∃ U : Matrix J I ℂ, ∃ V : Matrix I J ℂ,
      IsUnitaryBetween U ∧ IsUnitaryBetween V ∧ B = U * A * V

private lemma iso_mul {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]
    [DecidableEq I] [DecidableEq J] [DecidableEq K] {A : Matrix I J ℂ} {B : Matrix J K ℂ}
    (a : IsUnitaryBetween A) (b : IsUnitaryBetween B) : IsUnitaryBetween (A * B) := by
  unfold IsUnitaryBetween; rw [conjTranspose_mul]; constructor
  · simp only [Matrix.mul_assoc, ← Matrix.mul_assoc Aᴴ A, a.1, Matrix.one_mul, b.1]
  · simp only [Matrix.mul_assoc, ← Matrix.mul_assoc B Bᴴ, b.2, Matrix.one_mul, a.2]

private lemma rel_trans {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]
    [DecidableEq I] [DecidableEq J] [DecidableEq K] {A : Mat I} {B : Mat J} {C : Mat K}
    (h : Rel A B) (g : Rel B C) : Rel A C := by
  obtain ⟨u, v, hu, hv, rfl⟩ := h; obtain ⟨p, q, hp, hq, rfl⟩ := g
  exact ⟨p * u, v * q, iso_mul hp hu, iso_mul hv hq, by simp only [Matrix.mul_assoc]⟩

private lemma rel_pull {I J K L : Type*} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
    [DecidableEq I] [DecidableEq J] [DecidableEq K] [DecidableEq L] {A : Mat I} {B : Mat J}
    (h : Rel A B) (e : K ≃ I) (f : L ≃ J) : Rel (A.submatrix e e) (B.submatrix f f) := by
  obtain ⟨u, v, hu, hv, rfl⟩ := h
  refine ⟨u.submatrix f e, v.submatrix e f, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;>
    simp only [conjTranspose_submatrix, submatrix_mul_equiv, hu.1, hu.2, hv.1, hv.2,
      submatrix_one_equiv]

private lemma iso_block {I J K L : Type*} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
    [DecidableEq I] [DecidableEq J] [DecidableEq K] [DecidableEq L]
    {U : Matrix I J ℂ} {V : Matrix K L ℂ} (u : IsUnitaryBetween U) (v : IsUnitaryBetween V) :
    IsUnitaryBetween (fromBlocks U 0 0 V) := by
  constructor <;> simp only [fromBlocks_conjTranspose, conjTranspose_zero, fromBlocks_multiply,
    Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, u.1, u.2, v.1, v.2, fromBlocks_one]

private lemma rel_block {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    {A B : Mat I} (h : Rel A B) (C : Mat J) :
    Rel (fromBlocks A 0 0 C) (fromBlocks B 0 0 C) := by
  obtain ⟨u, v, hu, hv, rfl⟩ := h
  have one : IsUnitaryBetween (1 : Mat J) := by constructor <;> simp
  exact ⟨_, _, iso_block hu one, iso_block hv one, by simp [fromBlocks_multiply]⟩

private lemma rot (c s : ℝ) (unit : c ^ 2 + s ^ 2 = 1) :
    IsUnitaryBetween (!![(c : ℂ), -(s : ℂ); (s : ℂ), (c : ℂ)] : Mat (Fin 2)) := by
  have eq : (c : ℂ) ^ 2 + (s : ℂ) ^ 2 = 1 := by exact_mod_cast unit
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, conjTranspose_apply, Fin.sum_univ_two, Matrix.one_apply,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] <;> norm_num <;>
    first | linear_combination eq | linear_combination -eq | ring

private lemma two {a b t : ℝ} (hb : 0 < b) (lo : b ≤ t) (hi : t ≤ a) :
    ∃ x : ℂ, Rel (D (![a, b] : Fin 2 → ℝ)) (!![(t : ℂ), x; 0, ((a * b / t : ℝ) : ℂ)]) := by
  have ht := hb.trans_le lo; have ha := ht.trans_le hi
  by_cases same : a = b
  · have te : t = a := by linarith
    subst t; subst b; refine ⟨0, 1, 1, by constructor <;> simp, by constructor <;> simp, ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;> simp [D, ha.ne']
  have gap : 0 < a ^ 2 - b ^ 2 := by nlinarith [lt_of_le_of_ne (lo.trans hi) (Ne.symm same)]
  let c := Real.sqrt ((t ^ 2 - b ^ 2) / (a ^ 2 - b ^ 2))
  let s := Real.sqrt ((a ^ 2 - t ^ 2) / (a ^ 2 - b ^ 2))
  have c2 : c ^ 2 = _ := Real.sq_sqrt (div_nonneg (show 0 ≤ t ^ 2 - b ^ 2 by nlinarith) gap.le)
  have s2 : s ^ 2 = _ := Real.sq_sqrt (div_nonneg (show 0 ≤ a ^ 2 - t ^ 2 by nlinarith) gap.le)
  have un : c ^ 2 + s ^ 2 = 1 := by rw [c2, s2]; field_simp; ring
  have weighted : a ^ 2 * c ^ 2 + b ^ 2 * s ^ 2 = t ^ 2 := by rw [c2, s2]; field_simp; ring
  let C := a * c / t; let S := b * s / t
  have un' : C ^ 2 + (-S) ^ 2 = 1 := by dsimp [C, S]; field_simp; nlinarith only [weighted]
  have u := rot C (-S) un'; have v := rot c s un
  let V : Mat (Fin 2) := !![(c : ℂ), -(s : ℂ); (s : ℂ), (c : ℂ)]
  let U : Mat (Fin 2) := !![(C : ℂ), -((-S : ℝ) : ℂ); ((-S : ℝ) : ℂ), (C : ℂ)]
  let H := U * D (![a, b] : Fin 2 → ℝ) * V
  refine ⟨H 0 1, U, V, u, v, ?_⟩; ext i j; fin_cases i <;> fin_cases j
  all_goals try rfl
  all_goals
    simp only [U, V, Matrix.mul_apply, Fin.sum_univ_two, D, diagonal_apply,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, C, S]
    norm_num
    norm_cast
    field_simp
    nlinarith only [weighted, un]

-- Pull a singleton and a complementary index set apart at an arbitrary pivot.
private def peel {n : ℕ} (k : Fin (n + 1)) : Unit ⊕ Fin n ≃ Fin (n + 1) :=
  ((Equiv.sumComm _ _).trans (Equiv.optionEquivSumPUnit _).symm).trans (finSuccEquiv' k).symm
private lemma peel_l {n : ℕ} (k : Fin (n + 1)) (x : Unit) : peel k (.inl x) = k := rfl
private lemma peel_r {n : ℕ} (k : Fin (n + 1)) (j : Fin n) : peel k (.inr j) = k.succAbove j := rfl

private abbrev ProdPre {n : ℕ} (x : Fin n → ℝ) (k : ℕ) := ∏ i : Fin n with i.val < k, x i

private lemma prod_pre_zero {n : ℕ} (x : Fin n → ℝ) : ProdPre x 0 = 1 := by simp [ProdPre]
private lemma prod_pre_succ {n : ℕ} (x : Fin (n + 1) → ℝ) (k : ℕ) :
    ProdPre x (k + 1) = x 0 * ProdPre (fun i ↦ x i.succ) k := by
  simp only [ProdPre, prod_filter]; rw [Fin.prod_univ_succ]; simp [Fin.val_succ]

-- Replace adjacent singular values a,b bracketing t by a*b/t. The replacement still
-- lies between a and b, so the remaining singular list is already in decreasing order.
private noncomputable def residual {n : ℕ} (s : Fin (n + 2) → ℝ) (k : Fin (n + 1))
    (t : ℝ) (i : Fin (n + 1)) :=
  if i < k then s i.castSucc else if i = k then s k.castSucc * s k.succ / t else s i.succ

private lemma cut {n : ℕ} (s : Fin (n + 2) → ℝ) (l : Fin (n + 2) → ℝ)
    (hs : Antitone s) (hl : Antitone l) (pl : ∀ i, 0 < l i)
    (pre : ∀ k, k ≤ n + 2 → ProdPre l k ≤ ProdPre s k) (total : ∏ i, l i = ∏ i, s i) :
    ∃ k : Fin (n + 1), s k.succ ≤ l 0 ∧ l 0 ≤ s k.castSucc := by
  have top := pre 1 (by omega); rw [show 1 = 0 + 1 from rfl, prod_pre_succ, prod_pre_succ] at top
  simp only [prod_pre_zero, mul_one] at top
  have bot : s (Fin.last (n + 1)) ≤ l 0 := by
    by_contra! gt
    have hh (i) : l i < s i := (hl (Fin.zero_le i)).trans_lt (gt.trans_le (hs (Fin.le_last i)))
    exact (Finset.prod_lt_prod_of_nonempty₀ (fun i _ ↦ pl i) (fun i _ ↦ hh i)
      univ_nonempty).ne total
  let S := univ.filter fun i : Fin (n + 1) ↦ l 0 ≤ s i.castSucc
  have mem : (0 : Fin (n + 1)) ∈ S := by simpa [S] using top
  let k := S.max' ⟨0, mem⟩
  refine ⟨k, ?_, (mem_filter.mp (S.max'_mem ⟨0, mem⟩)).2⟩
  by_cases last : k.val = n
  · have eq : k.succ = Fin.last (n + 1) := Fin.ext (congrArg Nat.succ last)
    simpa only [eq] using bot
  · let j : Fin (n + 1) := ⟨k.val + 1, by omega⟩
    have eq : j.castSucc = k.succ := rfl
    by_contra! h
    have jmem : j ∈ S := mem_filter.mpr ⟨mem_univ _, eq ▸ h.le⟩
    have := S.le_max' j jmem; change j.val ≤ k.val at this; dsimp [j] at this; omega

private lemma residual_spec {n : ℕ} (s l : Fin (n + 2) → ℝ) (k : Fin (n + 1))
    (hs : Antitone s) (hl : Antitone l) (ps : ∀ i, 0 < s i) (pl : ∀ i, 0 < l i)
    (pre : ∀ m, m ≤ n + 2 → ProdPre l m ≤ ProdPre s m) (total : ∏ i, l i = ∏ i, s i)
    (lo : s k.succ ≤ l 0) (hi : l 0 ≤ s k.castSucc) :
    let v := residual s k (l 0)
    Antitone v ∧ (∀ i, 0 < v i) ∧ (∀ m, m ≤ n + 1 → ProdPre (l ∘ Fin.succ) m ≤ ProdPre v m) ∧
      (∏ i : Fin (n + 1), l i.succ) = ∏ i, v i := by
  intro v
  let t := l 0; let a := s k.castSucc; let b := s k.succ
  have cap : a * b / t ≤ a := (div_le_iff₀ (pl 0)).mpr (mul_le_mul_of_nonneg_left lo (ps _).le)
  have floor : b ≤ a * b / t := (le_div_iff₀ (pl 0)).mpr <|
    (mul_comm b t).trans_le (mul_le_mul_of_nonneg_right hi (ps k.succ).le)
  have low (i) : s i.succ ≤ v i := by
    by_cases h : i < k
    · simpa [v, residual, h] using hs (Fin.castSucc_le_succ i)
    · by_cases e : i = k
      · subst i; simpa [v, residual, a, b, t] using floor
      · simp [v, residual, h, e]
  have high (i) : v i ≤ s i.castSucc := by
    by_cases h : i < k
    · simp [v, residual, h]
    · by_cases e : i = k
      · subst i; simpa [v, residual, a, b, t] using cap
      · simpa [v, residual, h, e] using hs (Fin.castSucc_le_succ i)
  have pv (i) : 0 < v i := (ps i.succ).trans_le (low i)
  have prod (m : ℕ) (hm : k.val < m) : t * ProdPre v m = ProdPre s (m + 1) := by
    let g (i : Fin (n + 1)) := s (k.castSucc.succAbove i)
    let f (i : Fin (n + 1)) := if i = k then a / t else 1
    have pair (i : Fin (n + 1)) : v i = g i * f i := by
      rcases lt_trichotomy i k with h | rfl | h
      · simp [v, residual, g, f, h, h.ne, Fin.succAbove_castSucc_of_lt]
      · simp [v, residual, g, f, a, t]; ring
      · simp [v, residual, g, f, h.not_gt, h.ne', Fin.succAbove_castSucc_of_le _ _ h.le]
    let S := univ.filter (fun i : Fin (n + 1) ↦ i.val < m)
    have inK : k ∈ S := by simpa [S] using hm
    have pf : ∏ i ∈ S, f i = a / t := by simp [f, inK]
    have decomp := Fin.prod_univ_succAbove
      (fun i : Fin (n + 2) ↦ if i.val < m + 1 then s i else 1) k.castSucc
    have cond (i : Fin (n + 1)) : (k.castSucc.succAbove i).val < m + 1 ↔ i.val < m := by
      by_cases h : i < k
      · rw [Fin.succAbove_castSucc_of_lt _ _ h]; change i.val < m + 1 ↔ i.val < m; omega
      · rw [Fin.succAbove_castSucc_of_le _ _ (le_of_not_gt h)]; change i.val + 1 < m + 1 ↔ _; omega
    simp only [Fin.val_castSucc, show k.val < m + 1 by omega, ↓reduceIte, cond] at decomp
    change t * (∏ i ∈ S, v i) = _; simp_rw [pair]; rw [prod_mul_distrib, pf]
    have dr : ProdPre s (m + 1) = a * (∏ i ∈ S, g i) := by
      simpa only [ProdPre, S, prod_filter, g, a] using decomp
    rw [dr]; field_simp [t, (pl 0).ne']
  have cmp (m : ℕ) (hm : m ≤ n + 1) : ProdPre (l ∘ Fin.succ) m ≤ ProdPre v m := by
    by_cases bnd : m ≤ k.val
    · apply prod_le_prod₀ (fun i _ ↦ (pl _).le); intro i h
      have ik : i < k := show i.val < k.val from lt_of_lt_of_le (mem_filter.mp h).2 bnd
      have bound := hs (Fin.castSucc_le_castSucc_iff.mpr ik.le)
      simpa [v, residual, ik] using (hl (Fin.zero_le i.succ)).trans (hi.trans bound)
    · apply le_of_mul_le_mul_left _ (pl 0)
      change l 0 * ProdPre (fun i ↦ l i.succ) m ≤ t * ProdPre v m
      rw [← prod_pre_succ l, prod _ (by omega)]; exact pre _ (by omega)
  refine ⟨fun i j hij ↦ ?_, pv, cmp, ?_⟩
  · rcases eq_or_lt_of_le hij with rfl | ij
    · rfl
    · exact (high j).trans ((hs (show i.succ ≤ j.castSucc from ij)).trans (low i))
  · have h := prod (n + 1) k.isLt
    simp [ProdPre, t, show ∀ i : Fin (n + 1), i.val < n + 1 from Fin.isLt,
      show ∀ i : Fin (n + 2), i.val < n + 1 + 1 from Fin.isLt] at h
    rw [Fin.prod_univ_succ] at total; exact mul_left_cancel₀ (pl 0).ne' (total.trans h.symm)

private abbrev border {I : Type*} (t : ℂ) (row : Matrix Unit I ℂ) (A : Mat I) : Mat (Unit ⊕ I) :=
  fromBlocks (of fun _ _ ↦ t) row 0 A

private lemma border_tail {I : Type*} [Fintype I] [DecidableEq I] {A B : Mat I} (h : Rel A B)
    (t : ℂ) (row : Matrix Unit I ℂ) : ∃ row', Rel (border t row A) (border t row' B) := by
  obtain ⟨p, q, hp, hq, rfl⟩ := h
  have one : IsUnitaryBetween (1 : Mat Unit) := by constructor <;> simp
  exact ⟨row * q, _, _, iso_block one hp, iso_block one hq, by simp [border, fromBlocks_multiply]⟩

private def tiny : Unit ⊕ Unit ≃ Fin 2 :=
  (Equiv.sumCongr finOneEquiv.symm finOneEquiv.symm).trans finSumFinEquiv

private lemma mix {n : ℕ} (s : Fin (n + 2) → ℝ) (k : Fin (n + 1)) (t : ℝ)
    (pb : 0 < s k.succ) (lo : s k.succ ≤ t) (hi : t ≤ s k.castSucc) :
    ∃ row : Matrix Unit (Fin (n + 1)) ℂ, Rel (D s) (border (t : ℂ) row (D (residual s k t))) := by
  classical
  let a := s k.castSucc; let b := s k.succ; let v := residual s k t
  obtain ⟨z, h⟩ := two pb lo hi
  let core := (Unit ⊕ Unit) ⊕ Fin n
  let g : core ≃ Unit ⊕ Fin (n + 1) := (Equiv.sumAssoc _ _ _).trans
    (Equiv.sumCongr (Equiv.refl Unit) (peel k))
  let f := g.trans (peel k.castSucc)
  let d (j : Fin n) := s (k.castSucc.succAbove (k.succAbove j))
  let row : Matrix Unit (Fin (n + 1)) ℂ := of fun _ i ↦ if i = k then z else 0
  let J : Mat (Fin 2) := !![(t : ℂ), z; 0, ((a * b / t : ℝ) : ℂ)]
  have hh : Rel ((D (![a, b] : Fin 2 → ℝ)).submatrix tiny tiny) (J.submatrix tiny tiny) :=
    rel_pull h tiny tiny
  have left : (D s).submatrix f f = fromBlocks ((D (![a, b] : Fin 2 → ℝ)).submatrix tiny tiny)
      0 0 (D d) := by
    rw [submatrix_diagonal_equiv, submatrix_diagonal_equiv, fromBlocks_diagonal]; congr 1
    funext x; rcases x with (⟨⟨⟩⟩ | ⟨⟨⟩⟩) | j
    · rfl
    · change (s (k.castSucc.succAbove k) : ℂ) = (s k.succ : ℂ); rw [Fin.succAbove_castSucc_self]
    · rfl
  have vd (j : Fin n) : v (k.succAbove j) = d j := by
    have ne := k.succAbove_ne j
    by_cases lt : k.succAbove j < k
    · simp [v, residual, d, lt, Fin.succAbove_castSucc_of_lt _ _ lt]
    · simp [v, residual, d, ne, lt, Fin.succAbove_castSucc_of_le _ _ (le_of_not_gt lt)]
  have right : (border (t : ℂ) row (D v)).submatrix g g =
      fromBlocks (J.submatrix tiny tiny) 0 0 (D d) := by
    ext x y; rcases x with (⟨⟨⟩⟩ | ⟨⟨⟩⟩) | i <;> rcases y with (⟨⟨⟩⟩ | ⟨⟨⟩⟩) | j
    · rfl
    · change (if k = k then z else 0) = z; simp
    · change (if k.succAbove j = k then z else 0) = 0; simp
    · rfl
    · change D v k k = _; simp [D, v, residual, J, tiny, a, b]; rfl
    · change D v k (k.succAbove j) = 0; exact diagonal_apply_ne _ (k.succAbove_ne j).symm
    · rfl
    · change D v (k.succAbove i) k = 0; exact diagonal_apply_ne _ (k.succAbove_ne i)
    · change D v (k.succAbove i) (k.succAbove j) = D d i j
      by_cases e : i = j
      · subst j; simp [D, vd]
      · simp [D, diagonal_apply_ne _ e, diagonal_apply_ne _ (k.succAbove_right_injective.ne e)]
  have hcore := rel_block hh (D d)
  rw [← left, ← right] at hcore
  have big := rel_pull hcore f.symm g.symm
  exact ⟨row, by simpa only [submatrix_submatrix, f.self_comp_symm, g.self_comp_symm,
    submatrix_id_id] using big⟩

private lemma build (n : ℕ) (s l : Fin n → ℝ) (hs : Antitone s) (hl : Antitone l)
    (ps : ∀ i, 0 < s i) (pl : ∀ i, 0 < l i)
    (pre : ∀ m, m ≤ n → ProdPre l m ≤ ProdPre s m) (total : ∏ i, l i = ∏ i, s i) :
    ∃ A : Mat (Fin n), Rel (D s) A ∧ (∀ i, A i i = (l i : ℂ)) ∧ A.IsUpperTriangular := by
  classical
  induction n with
  | zero => exact ⟨D s, ⟨1, 1, by constructor <;> simp, by constructor <;> simp, by simp⟩,
      fun i ↦ i.elim0, fun {i} ↦ i.elim0⟩
  | succ n ih =>
    cases n with
    | zero =>
      have e : l 0 = s 0 := by simpa using total
      exact ⟨D s, ⟨1, 1, by constructor <;> simp, by constructor <;> simp, by simp⟩,
        fun i ↦ by fin_cases i; simpa [D] using congrArg Complex.ofReal e.symm,
        fun {i j} h ↦ by have := i.isLt; have := j.isLt; change j.val < i.val at h; omega⟩
    | succ n =>
      obtain ⟨k, lo, hi⟩ := cut s l hs hl pl pre total
      obtain ⟨ord, pv, pref, prod⟩ := residual_spec s l k hs hl ps pl pre total lo hi
      obtain ⟨T, ht, dt, tri⟩ := ih _ _ ord (fun _ _ hij ↦ hl (Fin.succ_le_succ_iff.mpr hij)) pv
        (fun i ↦ pl i.succ) pref prod
      obtain ⟨row, hr⟩ := mix s k (l 0) (ps k.succ) lo hi
      obtain ⟨r, hr'⟩ := border_tail ht (l 0) row
      let e := peel (0 : Fin (n + 2))
      let A := (border (l 0) r T).submatrix e.symm e.symm
      have rel := rel_pull (rel_trans hr hr') (Equiv.refl _) e.symm
      refine ⟨A, by simpa using rel, ?_, ?_⟩
      · intro i; refine Fin.cases ?_ (fun j ↦ ?_) i
        · rfl
        · change T j j = _; exact dt j
      · intro i j; refine Fin.cases ?_ (fun a ↦ ?_) i
        · intro h; exact (Fin.not_lt_zero _ h).elim
        · refine Fin.cases ?_ (fun b ↦ ?_) j
          · intro _; rfl
          · exact fun h ↦ tri (Fin.succ_lt_succ_iff.mp h)

private lemma singular {n : ℕ} (s : Fin n → ℝ) (hs : Antitone s) (ps : ∀ i, 0 < s i)
    (A : Mat (Fin n)) (h : Rel (D s) A) (i : Fin n) : A.toEuclideanLin.singularValues i = s i := by
  classical
  obtain ⟨u, v, hu, hv, eq⟩ := h
  have dg : (D s)ᴴ * D s = D (fun j ↦ s j ^ 2) := by
    ext j k; by_cases e : j = k <;> simp [e, D, diagonal_conjTranspose, pow_two]
  have gram : Aᴴ * A = vᴴ * D (fun j ↦ s j ^ 2) * v := by
    rw [eq, conjTranspose_mul, conjTranspose_mul,← dg]
    simp only [Matrix.mul_assoc, ← Matrix.mul_assoc uᴴ u, hu.1, Matrix.one_mul]
  have char : (Aᴴ * A).charpoly = (D (fun j ↦ s j ^ 2)).charpoly := by
    rw [gram, charpoly_mul_comm _ v, ← Matrix.mul_assoc v vᴴ, hv.2, Matrix.one_mul]
  let T := A.toEuclideanLin
  have link : (Aᴴ * A).toEuclideanLin = T.adjoint ∘ₗ T := by
    rw [← toEuclideanLin_conjTranspose_eq_adjoint]; apply LinearMap.ext; intro x
    apply WithLp.ofLp_injective 2
    simp [toLpLin_apply, mulVec_mulVec, T]
  have ch : (T.adjoint ∘ₗ T).charpoly = (D (fun j ↦ s j ^ 2)).charpoly := by
    rw [← link, ← LinearMap.charpoly_toMatrix _ (EuclideanSpace.basisFun _ ℂ).toBasis,
      toEuclideanLin_eq_toLin_orthonormal, LinearMap.toMatrix_toLin, char]
  let ev := T.isSymmetric_adjoint_comp_self
  have roots : ((T.adjoint ∘ₗ T).charpoly.roots.map Complex.re).sort (· ≥ ·) =
      List.ofFn (fun j ↦ s j ^ 2) := by
    have ord : Antitone (fun j ↦ s j ^ 2) := fun _ j hij ↦ pow_le_pow_left₀ (ps j).le (hs hij) 2
    have hr : (T.adjoint ∘ₗ T).charpoly.roots =
        Multiset.map (fun j ↦ ((s j ^ 2 : ℝ) : ℂ)) (univ : Finset (Fin n)).val := by
      rw [ch, charpoly_diagonal, roots_prod]
      · simp only [roots_X_sub_C, Multiset.bind_singleton]
      · exact prod_ne_zero_iff.mpr fun j _ ↦ X_sub_C_ne_zero _
    rw [hr, Fin.univ_val_map, Multiset.map_coe, List.map_ofFn, Multiset.coe_sort]
    simp only [Function.comp_def, Complex.ofReal_re]
    apply List.mergeSort_of_pairwise; simpa only [decide_eq_true_eq, ← List.sortedGE_iff_pairwise]
      using ord.sortedGE_ofFn
  have e := congrArg (fun f : Fin n → ℝ ↦ f i) (List.ofFn_injective
    ((ev.sort_roots_charpoly_eq_eigenvalues finrank_euclideanSpace_fin).symm.trans roots))
  exact (sq_eq_sq₀ (T.singularValues_nonneg _) (ps i).le).mp
    ((T.sq_singularValues_fin finrank_euclideanSpace_fin i).trans e)

end HornInverse

open HornInverse in
/-- **Horn's converse to Weyl's multiplicative inequalities, nonsingular case.** Let the
positive singular values $s_i$ and the moduli of the nonzero complex numbers $\lambda_i$ be
listed in nonincreasing order. If every initial product of the moduli is at most the matching
product of the $s_i$, with equality for the full product, then there is an upper triangular
complex matrix with diagonal $\lambda_i$ in that order and singular values $s_i$.

Source: T.-Y. Tam, *A. Horn's result on matrices with prescribed singular values and
eigenvalues*, Electronic J. Linear Algebra 21 (2010), 25–27,
[DOI](https://doi.org/10.13001/1081-3810.1411), Theorem 1.1 and (1.1)–(1.2), p. 25;
[publisher PDF](https://journals.uwyo.edu/index.php/ela/article/download/823/823), proof,
pp. 26–27, for the triangular witness. Tam attributes the converse to A. Horn (1954).
Only the nonsingular case is asserted here; the empty case is derived here. -/
theorem exists_upperTriangular_diag_singularValues {n : ℕ} (s : Fin n → ℝ) (l : Fin n → ℂ)
    (hs : Antitone s) (hl : Antitone (fun i ↦ ‖l i‖)) (ps : ∀ i, 0 < s i) (pl : ∀ i, l i ≠ 0)
    (prefixBounds : ∀ k ≤ n, (∏ i : Fin n with i.val < k, ‖l i‖) ≤ ∏ i : Fin n with i.val < k, s i)
    (total : (∏ i, ‖l i‖) = ∏ i, s i) :
    ∃ A : Matrix (Fin n) (Fin n) ℂ, A.IsUpperTriangular ∧ (∀ i, A i i = l i) ∧
      ∀ i : Fin n, A.toEuclideanLin.singularValues i = s i := by
  obtain ⟨B, orbit, diag, upper⟩ := build n s _ hs hl ps (fun i ↦ norm_pos_iff.mpr (pl i))
    prefixBounds total
  let g (i) := l i / (‖l i‖ : ℂ)
  let G := diagonal g
  have unit (i) : star (g i) * g i = 1 := by
    change (starRingEnd ℂ) (g i) * g i = 1
    rw [mul_comm, Complex.mul_conj']; simp [g, pl]
  have gu : IsUnitaryBetween G := by
    have unit' (i) : g i * star (g i) = 1 := (mul_comm ..).trans (unit i)
    constructor <;> rw [diagonal_conjTranspose, diagonal_mul_diagonal] <;> ext i j
    all_goals by_cases ij : i = j
    all_goals first | subst j; rw [diagonal_apply_eq, Matrix.one_apply_eq]; exact unit _
                    | subst j; rw [diagonal_apply_eq, Matrix.one_apply_eq]; exact unit' _
                    | rw [diagonal_apply_ne _ ij, Matrix.one_apply_ne ij]
  have orb : Rel B (G * B) := ⟨G, 1, gu, by constructor <;> simp, by simp⟩
  refine ⟨G * B, ?_, ?_, singular s hs ps _ (rel_trans orbit orb)⟩
  · intro i j hij; rw [diagonal_mul, upper hij, mul_zero]
  · intro i; rw [diagonal_mul, diag]; simp [g, (pl i)]

end Matrix
