/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Digraph.TournamentScoreSequence
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Odd squares as determinants of tournament Seidel matrices

A transitive tournament of even order has Seidel determinant one. Adjoin two new vertices;
their arcs encode an odd integer as a signed sum, and the resulting Seidel determinant is its
square. The old vertices still induce a transitive tournament.
-/

open Matrix Finset

namespace TournamentSeidel

private abbrev Sq (V : Type*) := Matrix V V ℤ

private def sign1 (u : ℤ) := u = 1 ∨ u = -1

private def seidel {V : Type*} (A : Sq V) := (∀ i, A i i = 0) ∧
  (∀ i j, A i j = -A j i) ∧ ∀ i j, i ≠ j → sign1 (A i j)

private def pair : Sq (Fin 2) := !![0, 1; -1, 0]

private def cross {V : Type*} (x y : V → ℤ) : Matrix (Fin 2) V ℤ := ![x, y]

private def border {V : Type*} (R : Sq V) (x y : V → ℤ) : Sq (Fin 2 ⊕ V) :=
  fromBlocks pair (cross x y) (-(cross x y)ᵀ) R

private theorem legal {V : Type*} {R : Sq V} (hr : seidel R) {x y : V → ℤ}
    (hx : ∀ i, sign1 (x i)) (hy : ∀ i, sign1 (y i)) : seidel (border R x y) := by
  have neg {z : ℤ} (h : sign1 z) : sign1 (-z) := by rcases h with rfl | rfl <;> norm_num [sign1]
  refine ⟨?_, ?_, ?_⟩
  · rintro (i | i)
    · fin_cases i <;> rfl
    · exact hr.1 i
  · rintro (i | i) (j | j)
    · fin_cases i <;> fin_cases j <;> norm_num [border, fromBlocks, pair]
    · simp [border, fromBlocks]
    · rfl
    · exact hr.2.1 i j
  · rintro (i | i) (j | j) h
    · fin_cases i <;> fin_cases j <;> simp_all [border, fromBlocks, pair, sign1]
    · fin_cases i <;> first | exact hx j | exact hy j
    · fin_cases j <;> first | exact neg (hx i) | exact neg (hy i)
    · exact hr.2.2 _ _ (fun he ↦ h (congrArg Sum.inr he))


-- Adjoining one universal source and one universal sink leaves the transitive determinant alone.
private theorem det_extend {V : Type*} [Fintype V] [DecidableEq V] (R : Sq V) :
    (border R 1 (-1)).det = R.det := by
  let _ : Invertible pair := ⟨-pair, by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [pair, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply],
    by
      ext i j; fin_cases i <;> fin_cases j <;>
        norm_num [pair, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]⟩
  have h : (-(cross (1 : V → ℤ) (-1))ᵀ) * ⅟pair * cross (1 : V → ℤ) (-1) = 0 := by
    rw [show ⅟pair = -pair from rfl]; ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two]; simp only [Matrix.mul_apply, Fin.sum_univ_two]
    norm_num [cross, pair, Matrix.transpose]
  have hp : pair.det = 1 := by norm_num [pair, det_fin_two]
  rw [border, det_fromBlocks₁₁, h, sub_zero, hp, one_mul]


-- Only the first row and column of the two-by-two Schur complement are needed.
private theorem det_border {V : Type*} [Fintype V] [DecidableEq V] (R : Sq V)
    (hR : Rᵀ = -R) (hdet : R.det = 1) (x w y : V → ℤ) (hw : w ᵥ* R = x) (hx : w ⬝ᵥ x = 0) :
    (border R x y).det = (1 + w ⬝ᵥ y) ^ 2 := by
  let _ := R.invertibleOfIsUnitDet (hdet ▸ isUnit_one)
  have hrow : x ᵥ* ⅟R = w := by rw [← hw, vecMul_vecMul, mul_invOf_self, vecMul_one]
  have hcol : ⅟R *ᵥ x = -w := by
    have ha : R *ᵥ w = -x := by rw [← vecMul_transpose, hR, vecMul_neg, hw]
    have he := congrArg (⅟R *ᵥ ·) ha
    simpa [mulVec_mulVec, mulVec_neg] using (congrArg Neg.neg he).symm
  let B := cross x y
  have ent (i j : Fin 2) : (B * ⅟R * (-Bᵀ)) i j = -(B i ⬝ᵥ (⅟R *ᵥ B j)) := by
    rw [Matrix.mul_neg]
    change -((B i ᵥ* ⅟R) ⬝ᵥ B j) = _
    rw [dotProduct_mulVec]
  have h00 : B 0 ⬝ᵥ ⅟R *ᵥ B 0 = 0 := by
    change x ⬝ᵥ ⅟R *ᵥ x = 0; rw [dotProduct_mulVec, hrow, hx]
  have h01 : B 0 ⬝ᵥ ⅟R *ᵥ B 1 = w ⬝ᵥ y := by
    change x ⬝ᵥ ⅟R *ᵥ y = _; rw [dotProduct_mulVec, hrow]
  have h10 : B 1 ⬝ᵥ ⅟R *ᵥ B 0 = -(w ⬝ᵥ y) := by
    change y ⬝ᵥ ⅟R *ᵥ x = _; rw [hcol, dotProduct_neg, dotProduct_comm]
  change (fromBlocks pair B (-Bᵀ) R).det = _
  rw [det_fromBlocks₂₂, hdet, one_mul, det_fin_two]
  simp only [Matrix.sub_apply, ent, h00, h01, h10]; norm_num [pair]; ring


-- Maintain the row w with wᵀR = xᵀ and the full signed interval of values of w·y.
private structure Core (d : ℕ) where
  V : Type
  [fin : Fintype V]
  [dec : DecidableEq V]
  card : Fintype.card V = 2 * d
  R : Sq V
  legal : seidel R
  trans : ∀ i j k, R i j = 1 → R j k = 1 → R i k = 1
  unit_det : R.det = 1
  x : V → ℤ
  w : V → ℤ
  signs : ∀ i, sign1 (x i)
  normal : w ᵥ* R = x
  orth : w ⬝ᵥ x = 0
  total : ∑ i, w i = -(2 * d : ℤ)
  hit : ∀ t : ℤ, -(d : ℤ) ^ 2 ≤ t → t ≤ (d : ℤ) ^ 2 →
    ∃ y : V → ℤ, (∀ i, sign1 (y i)) ∧ w ⬝ᵥ y = 2 * t
attribute [instance] Core.fin Core.dec


private lemma signed_step (d : ℕ) (t : ℤ) (lo : -((d : ℤ) + 1) ^ 2 ≤ t)
    (hi : t ≤ ((d : ℤ) + 1) ^ 2) :
    ∃ u a b : ℤ, -(d : ℤ) ^ 2 ≤ u ∧ u ≤ (d : ℤ) ^ 2 ∧ sign1 a ∧ sign1 b ∧
      -(2 * d + 1 : ℤ) * a + -(2 * d + 1 : ℤ) * b - 2 * u = 2 * t := by
  have dd : (d : ℤ) ≤ (d : ℤ) ^ 2 := by exact_mod_cast Nat.le_self_pow (by norm_num : 2 ≠ 0) d
  by_cases high : (d : ℤ) ^ 2 < t
  · exact ⟨2 * d + 1 - t, -1, -1, by nlinarith, by nlinarith, Or.inr rfl, Or.inr rfl, by ring⟩
  by_cases low : t < -(d : ℤ) ^ 2
  · exact ⟨-(2 * d + 1) - t, 1, 1, by nlinarith, by nlinarith, Or.inl rfl, Or.inl rfl, by ring⟩
  exact ⟨-t, 1, -1, by omega, by omega, Or.inl rfl, Or.inr rfl, by ring⟩


private lemma core_exists (d : ℕ) : Nonempty (Core d) := by
  induction d with
  | zero =>
    refine ⟨{ V := Fin 0, card := by simp, R := 0, legal := ⟨by simp, by simp, by simp⟩,
              trans := by simp, unit_det := Matrix.det_isEmpty, x := 0, w := 0, signs := by simp,
              normal := by simp, orth := by simp, total := by simp, hit := ?_ }⟩
    intro t lo hi; have ht : t = 0 := by norm_num at lo hi; omega
    exact ⟨0, by simp, by simp [ht]⟩
  | succ d ih =>
    obtain ⟨A⟩ := ih
    -- The two new extremes have the same weight; the old weights change sign.
    let z : Fin 2 → ℤ := ![1, -1]
    let w' : Fin 2 ⊕ A.V → ℤ := Sum.elim (fun _ ↦ -(2 * d + 1 : ℤ)) (-A.w)
    let x' : Fin 2 ⊕ A.V → ℤ := Sum.elim z (-A.x)
    let R' := border A.R 1 (-1)
    refine ⟨{ V := Fin 2 ⊕ A.V, card := by simp [A.card]; omega, R := R',
              legal := legal A.legal (by simp [sign1]) (by simp [sign1]), trans := ?_,
              unit_det := (det_extend A.R).trans A.unit_det, x := x', w := w', signs := ?_,
              normal := ?_, orth := ?_, total := ?_, hit := ?_ }⟩
    · rintro (i | i) (j | j) (k | k) h₁ h₂
      all_goals try exact A.trans i j k h₁ h₂
      all_goals try fin_cases i
      all_goals try fin_cases j
      all_goals try fin_cases k
      all_goals simp_all [R', border, fromBlocks, cross, pair, Matrix.transpose]
    · rintro (i | i)
      · fin_cases i <;> simp [x', z, sign1]
      · rcases A.signs i with h | h <;> simp [x', sign1, h]
    · ext (i | i)
      · fin_cases i <;> simp [w', x', R', border, vecMul, dotProduct, fromBlocks, cross, pair, z,
          Fintype.sum_sum_type, Fin.sum_univ_two, Matrix.transpose, A.total]
      · change (∑ j, w' j * R' j (.inr i)) = -A.x i
        rw [← congrFun A.normal i]
        simp [w', R', border, fromBlocks, cross, Fintype.sum_sum_type, Fin.sum_univ_two, vecMul,
          dotProduct, Finset.sum_neg_distrib]
    · simp [w', x', z, dotProduct, Fin.sum_univ_two,
        show ∑ i, A.w i * A.x i = 0 from A.orth]
    · simp [w', Fintype.sum_sum_type, A.total]; ring
    · intro t lo hi
      obtain ⟨u, a, b, lu, hu, ha, hb, hval⟩ :=
        signed_step d t (by exact_mod_cast lo) (by exact_mod_cast hi)
      obtain ⟨y, hy, hey⟩ := A.hit u lu hu
      refine ⟨Sum.elim ![a, b] y, ?_, ?_⟩
      · rintro (i | i)
        · fin_cases i <;> first | exact ha | exact hb
        · exact hy i
      · simpa [w', sumElim_dotProduct_sumElim, dotProduct, Fin.sum_univ_two,
          show ∑ i, A.w i * y i = 2 * u from hey, sub_eq_add_neg] using hval

open MathlibExt.GraphTheory.TournamentScoreSequenceWanted

private def scoreMatrix {ι : Type*} [DecidableEq ι] (T : ι → ι → Bool) : Sq ι :=
  fun i j ↦ if i = j then 0 else if T i j then 1 else -1

private theorem recover {v : ℕ} {S : Sq (Fin v)} (h : seidel S) :
    let T := fun i j ↦ (S i j == 1)
    IsTournament T ∧ scoreMatrix T = S := by
  intro T
  constructor
  · refine ⟨fun i ↦ by simp [T, h.1], ?_⟩
    intro i j ne
    have hs := h.2.1 j i
    rcases h.2.2 i j ne with e | e <;> simp [T, hs, e]
  · ext i j
    by_cases eq : i = j
    · subst j; simp [scoreMatrix, h.1]
    · rcases h.2.2 i j eq with e | e <;> simp [T, scoreMatrix, eq, e]

/-- **Small odd squares occur as determinants of tournament Seidel matrices.**

For each positive even $n$ and positive odd $k<n^2/2+1$, there exists a tournament on $n+2$
vertices with integer Seidel determinant $k^2$. The Seidel matrix has zero diagonal, $+1$ for
an arc $i\to j$, and $-1$ for its reverse. The constructed tournament contains an induced
transitive subtournament on $n$ vertices. In the statement, odd $k$ and the strict bound
already exclude $k=0$ and $n=0$.

Source: S. Klanderman, M. Montee, A. Piotrowski, A. Rice and B. Shader, *Determinants of
Seidel tournament matrices*, Linear Algebra and its Applications 707 (2025), 126–151,
[DOI](https://doi.org/10.1016/j.laa.2024.11.011), read in
[arXiv:2406.09697v1](https://arxiv.org/pdf/2406.09697v1#page=7), Lemma 3.1 and Theorem 3.2,
pp. 7–8. The transitive subtournament is the original block in their construction. -/
public theorem exists_tournament_det_square (n k : ℕ) (hn : Even n) (hk : Odd k)
    (bound : k < n ^ 2 / 2 + 1) :
    ∃ T : Fin (n + 2) → Fin (n + 2) → Bool, IsTournament T ∧
      (let S : Matrix (Fin (n + 2)) (Fin (n + 2)) ℤ := fun i j ↦
        if i = j then 0 else if T i j then 1 else -1
       S.det = (k : ℤ) ^ 2) ∧ ∃ f : Fin n ↪ Fin (n + 2),
        ∀ i j l, T (f i) (f j) = true → T (f j) (f l) = true → T (f i) (f l) = true := by
  obtain ⟨d, hd⟩ := hn
  obtain ⟨t, ht⟩ := hk
  have he : n = 2 * d := by omega
  have hb : t ≤ d ^ 2 := by rw [he, show (2 * d) ^ 2 = 4 * d ^ 2 by ring] at bound; omega
  obtain ⟨A⟩ := core_exists d
  obtain ⟨y, hy, hit⟩ :=
    A.hit t ((neg_nonpos.mpr (sq_nonneg _)).trans (Int.natCast_nonneg _)) (by exact_mod_cast hb)
  let S := border A.R A.x y
  have hs : seidel S := legal A.legal A.signs hy
  have skew : A.Rᵀ = -A.R := Matrix.ext fun i j ↦ A.legal.2.1 j i
  have hdet : S.det = (k : ℤ) ^ 2 := by
    rw [show S.det = _ from det_border A.R skew A.unit_det A.x A.w y A.normal A.orth, hit, ht]
    push_cast; ring
  let e : (Fin 2 ⊕ A.V) ≃ Fin (n + 2) := Fintype.equivOfCardEq (by simp [A.card, he]; omega)
  let M := S.submatrix e.symm e.symm
  let T := fun i j ↦ (M i j == 1)
  have hm : seidel M :=
    ⟨fun i ↦ hs.1 _, fun i j ↦ hs.2.1 _ _, fun _ _ ne ↦ hs.2.2 _ _ (e.symm.injective.ne ne)⟩
  obtain ⟨legalT, eqT⟩ := recover hm
  refine ⟨T, legalT, ?_, ?_⟩
  · change (scoreMatrix (fun i j ↦ (M i j == 1))).det = _
    rw [eqT, show M.det = S.det from Matrix.det_submatrix_equiv_self .., hdet]
  · let f : Fin n ≃ A.V := Fintype.equivOfCardEq (by simp [A.card, he])
    refine ⟨(f.toEmbedding.trans Function.Embedding.inr).trans e.toEmbedding, ?_⟩
    intro i j l
    simpa [T, M, S, border, fromBlocks] using A.trans (f i) (f j) (f l)

end TournamentSeidel
