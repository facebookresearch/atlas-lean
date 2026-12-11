/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.UnitaryGroup

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.Linarith

/-!
# When is the optimal proper rotation unique?

An equality argument in singular coordinates and an explicit second diagonal optimizer give
the precise rank and least-singular-value exceptions.
-/

@[expose] public section

open Finset

namespace Matrix
namespace RotationUnique

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma det_cases {Q : Matrix ι ι ℝ} (hQ : Q ∈ orthogonalGroup ι ℝ) :
    Q.det = 1 ∨ Q.det = -1 := by
  have h := congrArg det ((mem_orthogonalGroup_iff _ _).mp hQ)
  simp only [det_mul, det_transpose, det_one] at h
  exact sq_eq_one_iff.mp (by simpa [pow_two] using h)

private lemma diag_le {Q : Matrix ι ι ℝ} (hQ : Q ∈ orthogonalGroup ι ℝ) (i : ι) :
    Q i i ≤ 1 := by
  have h := congrArg (fun A : Matrix ι ι ℝ ↦ A i i) ((mem_orthogonalGroup_iff _ _).mp hQ)
  simp only [Matrix.mul_apply, transpose_apply, one_apply_eq] at h
  have hi := single_le_sum (f := fun j ↦ Q i j * Q i j) (fun j _ ↦ mul_self_nonneg _) (mem_univ i)
  nlinarith only [hi, h]

-- A reversing orthogonal map has a -1 direction, so the squared Frobenius norm of 1-Q is
-- at least four. Its row norms give exactly twice the trace deficit.
private lemma trace_deficit {Q : Matrix ι ι ℝ} (hQ : Q ∈ orthogonalGroup ι ℝ) (hd : Q.det = -1) :
    2 ≤ ∑ i, (1 - Q i i) := by
  have ho := (mem_orthogonalGroup_iff _ _).mp hQ
  have hm : Q * (1 + Qᵀ) = Q + 1 := by rw [Matrix.mul_add, Matrix.mul_one, ho]
  have hzero : (1 + Q).det = 0 := by
    have h := congrArg det hm
    rw [det_mul, hd, show 1 + Qᵀ = (1 + Q)ᵀ by simp, det_transpose, add_comm Q 1] at h
    linarith
  obtain ⟨v, hv, hker⟩ := exists_mulVec_eq_zero_iff.mpr hzero
  have hpos : 0 < ∑ i, v i ^ 2 := by
    refine lt_of_le_of_ne (sum_nonneg (fun i _ ↦ sq_nonneg _)) ?_
    intro hz
    apply hv
    ext i
    exact (sum_sq_eq_zero_iff univ v).mp hz.symm i (mem_univ i)
  let B := 1 - Q
  have happly (i : ι) : ∑ j, B i j * v j = 2 * v i := by
    have hi := congrFun hker i
    rw [add_mulVec, one_mulVec] at hi
    change v i + (Q *ᵥ v) i = 0 at hi
    change (B *ᵥ v) i = _
    dsimp only [B]
    rw [sub_mulVec, one_mulVec]
    change v i - (Q *ᵥ v) i = _
    linarith
  have hc := sum_le_sum (s := univ) fun i _ ↦ sum_mul_sq_le_sq_mul_sq univ (B i) v
  simp_rw [happly, mul_pow] at hc
  rw [← Finset.mul_sum, ← Finset.sum_mul] at hc
  have hl : (4 : ℝ) ≤ ∑ i, ∑ j, B i j ^ 2 :=
    le_of_mul_le_mul_right (by simpa only [show (2 : ℝ) ^ 2 = 4 by norm_num] using hc) hpos
  have hB : B * Bᵀ = (1 - Q) - Qᵀ + 1 := by
    simp only [B, transpose_sub, transpose_one, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
      Matrix.one_mul, ho]
    abel
  have he (i : ι) : ∑ j, B i j ^ 2 = 2 * (1 - Q i i) := by
    have hi := congrArg (fun A : Matrix ι ι ℝ ↦ A i i) hB
    simp only [Matrix.mul_apply, transpose_apply, Matrix.sub_apply, Matrix.add_apply, one_apply_eq]
      at hi
    simp only [pow_two]
    linarith
  simp_rw [he] at hl
  rw [← Finset.mul_sum] at hl
  linarith

private abbrev Sq (n : ℕ) := Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ

private def flipAt {n : ℕ} (i : Fin (n + 1)) (a : ℝ) : Sq n :=
  diagonal fun j ↦ if j = i then a else 1

private lemma flip_mem {n : ℕ} (i : Fin (n + 1)) {a : ℝ} (h : a ^ 2 = 1) :
    flipAt i a ∈ orthogonalGroup _ ℝ := by
  rw [mem_orthogonalGroup_iff, flipAt, diagonal_transpose, diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  funext j
  by_cases hj : j = i <;> simp [hj, ← pow_two, h]

private lemma flip_det {n : ℕ} (i : Fin (n + 1)) (a : ℝ) : (flipAt i a).det = a := by
  simp [flipAt, det_diagonal]

private def score {n : ℕ} (s : Fin (n + 1) → ℝ) (Q : Sq n) := ∑ i, s i * Q i i

private lemma flip_score {n : ℕ} (s : Fin (n + 1) → ℝ) (i : Fin (n + 1)) (a : ℝ) :
    score s (flipAt i a) = (∑ j, s j) - (1 - a) * s i := by
  have h (j : Fin (n + 1)) :
      s j * (flipAt i a) j j = s j - (if j = i then (1 - a) * s i else 0) := by
    by_cases he : j = i <;> simp [flipAt, he]
    ring
  simp only [score, h, sum_sub_distrib, sum_ite_eq', mem_univ, ite_true]

private def bestValue {n : ℕ} (s : Fin (n + 1) → ℝ) (δ : ℝ) :=
  (∑ i, s i) - (1 - δ) * s (Fin.last n)

private noncomputable def cutoff {n : ℕ} (s : Fin (n + 1) → ℝ) (δ : ℝ) :=
  if δ = -1 then s (Fin.last n) else 0

-- Subtracting the cutoff leaves nonnegative weights. Equality forces every diagonal
-- entry with strictly larger weight to be one: this is the needed rigidity statement.
private lemma gap {n : ℕ} {Q : Sq n} (hq : Q ∈ orthogonalGroup _ ℝ)
    (s : Fin (n + 1) → ℝ) (hp : ∀ i, 0 ≤ s i) (hm : Antitone s) :
    score s Q ≤ bestValue s Q.det ∧ (score s Q = bestValue s Q.det →
      ∀ i, cutoff s Q.det < s i → Q i i = 1) := by
  let t := cutoff s Q.det
  have ht (i) : t ≤ s i := by
    dsimp [t, cutoff]
    split <;> first | exact hm (Fin.le_last i) | exact hp i
  have loss : (1 - Q.det) * s (Fin.last n) ≤ (∑ i, (1 - Q i i)) * t := by
    rcases det_cases hq with h | h
    · norm_num [t, cutoff, h]
    · have hh := mul_le_mul_of_nonneg_right (trace_deficit hq h) (hp (Fin.last n))
      norm_num [t, cutoff, h] at hh ⊢
      linarith only [hh]
  have hpos (i) : 0 ≤ (1 - Q i i) * (s i - t) :=
    mul_nonneg (sub_nonneg.mpr (diag_le hq i)) (sub_nonneg.mpr (ht i))
  have splitSum : ∑ i, (1 - Q i i) * (s i - t) =
      (∑ i, s i) - score s Q - (∑ i, (1 - Q i i)) * t := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, sub_mul, one_mul, score,
      mul_comm (s _) (Q _ _)]
    simp
  have hgap : (∑ i, (1 - Q i i) * (s i - t)) ≤ bestValue s Q.det - score s Q := by
    rw [splitSum]
    dsimp [bestValue]
    linarith only [loss]
  have hz := sum_nonneg (s := univ) (fun i _ ↦ hpos i)
  refine ⟨by linarith only [hgap, hz], ?_⟩
  intro he i hi
  have hsum : (∑ i, (1 - Q i i) * (s i - t)) = 0 := by linarith only [he, hgap, hz]
  have hpt := (sum_eq_zero_iff_of_nonneg (fun i _ ↦ hpos i)).mp hsum i (mem_univ i)
  exact (sub_eq_zero.mp ((mul_eq_zero.mp hpt).resolve_right (sub_ne_zero.mpr hi.ne'))).symm

private lemma row_zero {Q : Matrix ι ι ℝ} (hQ : Q ∈ orthogonalGroup ι ℝ) {i : ι}
    (hii : Q i i = 1) (j : ι) (hj : j ≠ i) : Q i j = 0 := by
  classical
  have h := congrArg (fun A : Matrix ι ι ℝ ↦ A i i) ((mem_orthogonalGroup_iff _ _).mp hQ)
  simp only [Matrix.mul_apply, transpose_apply, one_apply_eq] at h
  rw [← sum_erase_add _ _ (mem_univ i), hii] at h
  have hz : ∑ t ∈ univ.erase i, Q i t * Q i t = 0 := by linarith
  exact (sum_mul_self_eq_zero_iff _ _).mp hz j (mem_erase.mpr ⟨hj, mem_univ _⟩)

private lemma trans_mem {Q : Matrix ι ι ℝ} (hQ : Q ∈ orthogonalGroup ι ℝ) :
    Qᵀ ∈ orthogonalGroup ι ℝ :=
  (mem_orthogonalGroup_iff _ _).mpr (by simpa using (mem_orthogonalGroup_iff' _ _).mp hQ)

-- Orthogonality fixes the rows and columns of every diagonal one; the determinant then
-- determines the sole remaining entry.
private lemma fixed {n : ℕ} {Q : Sq n} (hq : Q ∈ orthogonalGroup _ ℝ)
    (h : ∀ i, i ≠ Fin.last n → Q i i = 1) : Q = flipAt (Fin.last n) Q.det := by
  let l := Fin.last n
  have he : Q = flipAt l (Q l l) := by
    ext i j
    by_cases hij : i = j
    · subst j
      by_cases hi : i = l
      · simp [flipAt, hi]
      · simpa [flipAt, hi] using h i hi
    · rw [flipAt, diagonal_apply_ne _ hij]
      by_cases hi : i = l
      · have hj : j ≠ l := fun hj ↦ hij (hi.trans hj.symm)
        exact row_zero (trans_mem hq) (h j hj) i hij
      · exact row_zero hq (h i hi) j (Ne.symm hij)
  have hd := congrArg det he
  rw [flip_det] at hd
  exact hd.symm ▸ he

private lemma low_rank {n : ℕ} (s : Fin (n + 1) → ℝ) (hp : ∀ i, 0 ≤ s i) (hm : Antitone s) :
    (diagonal s).rank < n ↔ ∃ i, i ≠ Fin.last n ∧ s i = 0 := by
  classical
  let l := Fin.last n
  let T := univ.filter (fun i : Fin (n + 1) ↦ s i ≠ 0)
  have hT : (diagonal s).rank = T.card := by simp [T, rank_diagonal, Fintype.card_subtype]
  have her : (univ.erase l).card = n := by simp [card_erase_of_mem, l]
  rw [hT]
  constructor
  · contrapose!
    intro h
    have inc : univ.erase l ⊆ T := by
      intro i hi
      exact mem_filter.mpr ⟨mem_univ _, h i (mem_erase.mp hi).1⟩
    have := card_le_card inc
    omega
  · rintro ⟨i, hil, hi⟩
    have hl : s l = 0 := le_antisymm ((hm (Fin.le_last i)).trans hi.le) (hp _)
    have inc : T ⊂ univ.erase l := by
      apply ssubset_iff_subset_ne.mpr
      refine ⟨?_, ?_⟩
      · intro j hj
        have hj' := (mem_filter.mp hj).2
        exact mem_erase.mpr ⟨fun he ↦ hj' (he ▸ hl), mem_univ _⟩
      · intro eq
        have hmem : i ∈ T := eq.symm ▸ mem_erase.mpr ⟨hil, mem_univ i⟩
        exact (mem_filter.mp hmem).2 hi
    have := card_lt_card inc
    omega

private def degeneracy {n : ℕ} (s : Fin (n + 1) → ℝ) (δ : ℝ) :=
  ∃ i, i ≠ Fin.last n ∧ s i = s (Fin.last n) ∧ (s (Fin.last n) = 0 ∨ δ = -1)

private def coords {n : ℕ} (s : Fin (n + 1) → ℝ) (δ : ℝ) : Set (Sq n) :=
  {Q | Q ∈ orthogonalGroup _ ℝ ∧ Q.det = δ ∧ score s Q = bestValue s δ}

private lemma base_mem {n : ℕ} (s : Fin (n + 1) → ℝ) {δ : ℝ} (hδ : δ ^ 2 = 1) :
    flipAt (Fin.last n) δ ∈ coords s δ := ⟨flip_mem _ hδ, flip_det .., flip_score ..⟩

private lemma left_flip {n : ℕ} (s : Fin (n + 1) → ℝ) (i : Fin (n + 1)) (a : ℝ) (Q : Sq n) :
    score s (flipAt i a * Q) = score s Q - (1 - a) * s i * Q i i := by
  have h (j : Fin (n + 1)) : s j * (flipAt i a * Q) j j =
      s j * Q j j - (if j = i then (1 - a) * s i * Q i i else 0) := by
    by_cases he : j = i <;> simp [flipAt, diagonal_mul, he]
    ring
  simp only [score, h, sum_sub_distrib, sum_ite_eq', mem_univ, ite_true]

private lemma coords_nontrivial {n : ℕ} (s : Fin (n + 1) → ℝ) (hp : ∀ i, 0 ≤ s i) (hm : Antitone s)
    {δ : ℝ} (hδ : δ ^ 2 = 1) : (coords s δ).Nontrivial ↔ degeneracy s δ := by
  let l := Fin.last n
  rw [Set.nontrivial_iff_exists_ne (base_mem s hδ)]
  constructor
  · rintro ⟨Q, ⟨hq, hdet, hs⟩, hne⟩
    by_contra hgood
    have strict (i : Fin (n + 1)) (hi : i ≠ l) : cutoff s δ < s i := by
      by_cases hd : δ = -1
      · simp only [cutoff, hd, ite_true]
        apply lt_of_le_of_ne (hm (Fin.le_last i))
        intro he
        exact hgood ⟨i, hi, he.symm, Or.inr hd⟩
      · simp only [cutoff, ite_eq_right hd]
        apply lt_of_le_of_ne (hp i)
        intro he
        have hl : s l = 0 := le_antisymm ((hm (Fin.le_last i)).trans he.ge) (hp l)
        exact hgood ⟨i, hi, he.symm.trans hl.symm, Or.inl hl⟩
    have hfix := (gap hq s hp hm).2
    rw [hdet] at hfix
    exact hne ((fixed hq (fun i hi ↦ hfix hs i (strict i hi))).trans (congrArg (flipAt l) hdet))
  · rintro ⟨i, hi, htie, halt⟩
    change i ≠ l at hi
    let Q := flipAt i (-1) * flipAt l (-δ)
    have hAlt : Q ∈ orthogonalGroup _ ℝ :=
      mul_mem (flip_mem i (by norm_num)) (flip_mem l (by simpa using hδ))
    have hdet : Q.det = δ := by simp [Q, det_mul, flip_det]
    have hii : (flipAt l (-δ)) i i = 1 := by simp [flipAt, hi]
    have sc : score s Q = bestValue s δ := by
      rw [show Q = _ from rfl, left_flip, flip_score, hii, htie]
      dsimp only [bestValue, l] at *
      rcases halt with hz | hz <;> rw [hz] <;> ring
    refine ⟨Q, ⟨hAlt, hdet, sc⟩, ?_⟩
    intro he
    have hh := congrArg (fun B : Sq n ↦ B i i) he
    change (flipAt i (-1) * flipAt l (-δ)) i i = (flipAt l δ) i i at hh
    norm_num [flipAt, diagonal_mul, hi] at hh

private lemma degeneracy_iff {n : ℕ} (s : Fin (n + 1) → ℝ) (hp : ∀ i, 0 ≤ s i) (hm : Antitone s)
    {δ : ℝ} (hδ : δ ^ 2 = 1) : degeneracy s δ ↔ (diagonal s).rank < n ∨
      δ * (∏ j, s j) < 0 ∧ ∃ i, i ≠ Fin.last n ∧ s i = s (Fin.last n) := by
  rw [low_rank s hp hm]
  constructor
  · rintro ⟨i, hi, he, hcases⟩
    by_cases hz : s (Fin.last n) = 0
    · exact Or.inl ⟨i, hi, he.trans hz⟩
    · have pos : 0 < ∏ j, s j := prod_pos fun j _ ↦
        (lt_of_le_of_ne (hp _) (Ne.symm hz)).trans_le (hm (Fin.le_last j))
      have hneg : (-1 : ℝ) * (∏ j, s j) < 0 := by linarith
      exact Or.inr ⟨(hcases.resolve_left hz) ▸ hneg, i, hi, he⟩
  · rintro (⟨i, hi, he⟩ | ⟨hn, i, hi, he⟩)
    · have hl := le_antisymm ((hm (Fin.le_last i)).trans he.le) (hp _)
      exact ⟨i, hi, he.trans hl.symm, Or.inl hl⟩
    · refine ⟨i, hi, he, Or.inr ?_⟩
      rcases sq_eq_one_iff.mp hδ with h | h
      · rw [h, one_mul] at hn
        exact False.elim ((not_lt_of_ge (prod_nonneg fun j _ ↦ hp j)) hn)
      · exact h

end RotationUnique

open RotationUnique in
/-- **Uniqueness criterion for the optimal proper rotation.**
Let $A$ be a real square matrix of size $d\ge1$, with a singular value decomposition
$A=U\operatorname{diag}(s)V^{\mathsf T}$ in nonincreasing order. At least one $R\in SO(d)$
maximizes $\operatorname{tr}(A^{\mathsf T}R)$. There are two distinct maximizing rotations if
and only if $\operatorname{rank}(A)<d-1$, or $\det A<0$ and the least singular value occurs
more than once. In all other cases the maximizing rotation is unique.

Source: A. Myronenko and X. Song, *On the closed-form solution of the rotation matrix arising
in computer vision problems*, unpublished preprint, arXiv:0904.1613v1 (2009), §2, Lemma 1, p. 2
(https://arxiv.org/pdf/0904.1613v1#page=2). -/
theorem optimal_rotations_nontrivial_iff {n : ℕ} (A U V : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (s : Fin (n + 1) → ℝ) (hU : U ∈ orthogonalGroup _ ℝ) (hV : V ∈ orthogonalGroup _ ℝ)
    (hp : ∀ i, 0 ≤ s i) (hm : Antitone s) (hA : A = U * diagonal s * Vᵀ) :
    let opt := {R : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ | R ∈ specialOrthogonalGroup _ ℝ ∧
      ∀ T ∈ specialOrthogonalGroup _ ℝ, (Aᵀ * T).trace ≤ (Aᵀ * R).trace}
    opt.Nonempty ∧ (opt.Nontrivial ↔ A.rank < n ∨ A.det < 0 ∧
      ∃ i, i ≠ Fin.last n ∧ s i = s (Fin.last n)) := by
  intro opt
  let δ := U.det * V.det
  have hδ : δ ^ 2 = 1 := by
    have hd := det_cases (mul_mem hU hV)
    rw [det_mul] at hd
    exact sq_eq_one_iff.mpr hd
  have hUU := (mem_orthogonalGroup_iff _ _).mp hU
  have hUU' := (mem_orthogonalGroup_iff' _ _).mp hU
  have hVV := (mem_orthogonalGroup_iff _ _).mp hV
  have hVV' := (mem_orthogonalGroup_iff' _ _).mp hV
  let f (R : Sq n) := Uᵀ * R * V
  let g (Q : Sq n) := U * Q * Vᵀ
  have fg (Q : Sq n) : f (g Q) = Q := by
    simp only [f, g, Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ U, hUU', hVV', Matrix.one_mul,
      Matrix.mul_one]
  have gf (R : Sq n) : g (f R) = R := by
    simp only [f, g, Matrix.mul_assoc, ← Matrix.mul_assoc U Uᵀ, hUU, hVV, Matrix.one_mul,
      Matrix.mul_one]
  have gso (Q : Sq n) (hq : Q ∈ orthogonalGroup _ ℝ) (hd : Q.det = δ) :
      g Q ∈ specialOrthogonalGroup _ ℝ := by
    refine mem_specialOrthogonalGroup_iff.mpr ⟨mul_mem (mul_mem hU hq) (trans_mem hV), ?_⟩
    dsimp only [g]
    simp only [det_mul, det_transpose, hd]
    convert hδ using 1
    dsimp only [δ]
    ring
  have fdet (R : Sq n) (hr : R ∈ specialOrthogonalGroup _ ℝ) : (f R).det = δ := by
    simp [f, δ, det_mul, (mem_specialOrthogonalGroup_iff.mp hr).2]
  have fo (R : Sq n) (hr : R ∈ specialOrthogonalGroup _ ℝ) : f R ∈ orthogonalGroup _ ℝ :=
    mul_mem (mul_mem (trans_mem hU) (mem_specialOrthogonalGroup_iff.mp hr).1) hV
  have pairing (R : Sq n) : (Aᵀ * R).trace = score s (f R) := by
    have hg : Aᵀ * R = V * (diagonal s * Uᵀ * R) := by
      rw [hA]
      simp only [transpose_mul, transpose_transpose, diagonal_transpose, Matrix.mul_assoc]
    rw [hg, trace_mul_comm]
    dsimp [score, f]
    rw [show diagonal s * Uᵀ * R * V = diagonal s * (Uᵀ * R * V) by simp only [Matrix.mul_assoc]]
    simp [trace, Matrix.diag, diagonal_mul]
  have bound (R : Sq n) (hr : R ∈ specialOrthogonalGroup _ ℝ) :
      (Aᵀ * R).trace ≤ bestValue s δ := by
    rw [pairing, ← fdet R hr]
    exact (gap (fo R hr) s hp hm).1
  let C := flipAt (Fin.last n) δ
  have hc : C ∈ coords s δ := base_mem s hδ
  have gc (Q : Sq n) (hq : Q ∈ coords s δ) : g Q ∈ opt := by
    refine ⟨gso _ hq.1 hq.2.1, ?_⟩
    intro R hr
    rw [pairing (g Q), fg, hq.2.2]
    exact bound R hr
  have fc (R : Sq n) (hr : R ∈ opt) : f R ∈ coords s δ := by
    refine ⟨fo _ hr.1, fdet _ hr.1, ?_⟩
    rw [← pairing]
    apply le_antisymm (bound R hr.1)
    have h := hr.2 (g C) (gc C hc).1
    rw [pairing (g C), fg, hc.2.2] at h
    exact h
  have equiv : opt.Nontrivial ↔ (coords s δ).Nontrivial := by
    rw [Set.nontrivial_iff_exists_ne (gc C hc), Set.nontrivial_iff_exists_ne hc]
    constructor
    · rintro ⟨R, hr, hn⟩
      refine ⟨f R, fc _ hr, ?_⟩
      intro eq
      exact hn ((gf R).symm.trans (congrArg g eq))
    · rintro ⟨Q, hq, hn⟩
      refine ⟨g Q, gc _ hq, ?_⟩
      intro eq
      exact hn ((fg Q).symm.trans ((congrArg f eq).trans (fg C)))
  have hu : U.det ≠ 0 := by rcases det_cases hU with h | h <;> rw [h] <;> norm_num
  have hv : V.det ≠ 0 := by rcases det_cases hV with h | h <;> rw [h] <;> norm_num
  have hrank : A.rank = (diagonal s).rank := by
    rw [hA, rank_mul_eq_left_of_det_ne_zero _ _ (by rwa [det_transpose]),
      rank_mul_eq_right_of_det_ne_zero _ _ hu]
  have hdet : A.det = δ * (∏ j, s j) := by
    simp only [hA, det_mul, det_transpose, det_diagonal, δ]
    ring
  refine ⟨⟨g C, gc C hc⟩, ?_⟩
  rw [equiv, coords_nontrivial s hp hm hδ, degeneracy_iff s hp hm hδ, hrank, hdet]

end Matrix
