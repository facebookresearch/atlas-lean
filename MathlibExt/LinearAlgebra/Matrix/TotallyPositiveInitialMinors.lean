/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Matrix.PositiveMinors
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Order.Fin.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import MathlibExt.LinearAlgebra.Matrix.CarrollIdentity

/-!
# The Gasca–Peña criterion for total positivity

A real square matrix is totally positive (`Matrix.HasPositiveMinors`) as soon as its initial
minors are positive: those with consecutive rows and consecutive columns, one of the two blocks
starting at the first index.

The proof has two steps.

* Every minor with consecutive rows and consecutive columns is positive. This goes by induction
  on the position of its upper-left corner, then on its order, using the Desnanot–Jacobi identity
  `MetaMathlibExt.CarrollIdentity.carroll_identity` on the consecutive block one size larger whose
  corner is one step up and to the left.
* A matrix all of whose minors with consecutive rows and consecutive columns are positive is
  totally positive (Fekete's lemma). By induction on the order, gaps in the rows and then in the
  columns are filled one index at a time with a three-term determinant identity, itself an
  instance of the Desnanot–Jacobi identity on a matrix bordered by a unit column.
-/

open Matrix

namespace MetaMathlibExt

namespace InitialMinors

variable {n : ℕ}

/-- The value of `Fin.succAbove`. -/
private lemma val_succAbove {m : ℕ} (β : Fin (m + 1)) (j : Fin m) :
    ((β.succAbove j : Fin (m + 1)) : ℕ) = if (j : ℕ) < β then (j : ℕ) else (j : ℕ) + 1 := by
  split_ifs with h
  · rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.2 h)]
    rfl
  · rw [Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.2 (by rw [Fin.val_castSucc]; omega))]
    rfl

/-- Laplace expansion along a first column that is a unit vector. -/
private lemma det_eq_of_col_zero {m : ℕ} (D : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (β : Fin (m + 1)) (h : ∀ i, D i 0 = if i = β then 1 else 0) :
    D.det = (-1) ^ (β : ℕ) * (D.submatrix β.succAbove Fin.succ).det := by
  rw [Matrix.det_succ_column_zero, Finset.sum_eq_single β]
  · simp [h]
  · intro i _ hi
    simp [h, hi]
  · intro hβ
    exact absurd (Finset.mem_univ β) hβ

/-- The matrix left by deleting the first and the last rows and columns, reindexed by `Fin m`. -/
private lemma det_inner {m : ℕ} (C : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ) :
    (C.submatrix (Subtype.val : {x : Fin (m + 2) // x ≠ 0 ∧ x ≠ Fin.last (m + 1)} → Fin (m + 2))
      Subtype.val).det =
    (C.submatrix (fun x : Fin m => x.castSucc.succ) (fun x : Fin m => x.castSucc.succ)).det := by
  let e : Fin m ≃ {x : Fin (m + 2) // x ≠ 0 ∧ x ≠ Fin.last (m + 1)} :=
    { toFun := fun x => ⟨x.castSucc.succ, Fin.succ_ne_zero _, by
        rw [Ne, Fin.ext_iff, Fin.val_succ, Fin.val_castSucc, Fin.val_last]
        have := x.isLt
        omega⟩
      invFun := fun y => ⟨(y : Fin (m + 2)).val - 1, by
        obtain ⟨y, h0, hl⟩ := y
        rw [Ne, Fin.ext_iff, Fin.val_zero] at h0
        rw [Ne, Fin.ext_iff, Fin.val_last] at hl
        have := y.isLt
        dsimp only
        omega⟩
      left_inv := fun x => by
        apply Fin.ext
        simp only [Fin.val_succ, Fin.val_castSucc]
        omega
      right_inv := fun y => by
        obtain ⟨y, h0, hl⟩ := y
        rw [Ne, Fin.ext_iff, Fin.val_zero] at h0
        apply Subtype.ext
        apply Fin.ext
        simp only [Fin.val_succ, Fin.val_castSucc]
        omega }
  rw [← Matrix.det_submatrix_equiv_self e]
  rfl

/-- A three-term identity between minors. For strictly increasing rows
$r_0 < \dots < r_{K+1}$, the minor on the rows other than $r_{b+1}$ and the columns $J$, times the
minor on the rows $r_1, \dots, r_K$ and the first $K$ columns of $J$, is a sum of two products of
minors whose row sets omit $r_0$ or $r_{K+1}$. -/
private lemma three_term (B : Matrix (Fin n) (Fin n) ℝ) {K : ℕ} (R : Fin (K + 2) → Fin n)
    (J : Fin (K + 1) → Fin n) (b : Fin K) :
    (B.submatrix (R ∘ (b.castSucc.succ).succAbove) J).det *
        (B.submatrix (R ∘ Fin.succ ∘ Fin.castSucc) (J ∘ Fin.castSucc)).det =
      (B.submatrix (R ∘ Fin.succ) J).det *
          (B.submatrix (R ∘ Fin.castSucc ∘ b.succ.succAbove) (J ∘ Fin.castSucc)).det +
        (B.submatrix (R ∘ Fin.castSucc) J).det *
          (B.submatrix (R ∘ Fin.succ ∘ b.castSucc.succAbove) (J ∘ Fin.castSucc)).det := by
  let C : Matrix (Fin (K + 2)) (Fin (K + 2)) ℝ :=
    Matrix.of fun i j => Fin.cases (if i = b.castSucc.succ then (1 : ℝ) else 0)
      (fun j' => B (R i) (J j')) j
  have hC := CarrollIdentity.carroll_identity K ℝ C 0 (Fin.last (K + 1))
    (by rw [Ne, Fin.ext_iff, Fin.val_zero, Fin.val_last]; omega)
  rw [Fin.succAbove_zero, Fin.succAbove_last, det_inner] at hC
  have h0 : C.det = (-1) ^ ((b : ℕ) + 1) *
      (B.submatrix (R ∘ (b.castSucc.succ).succAbove) J).det := by
    rw [det_eq_of_col_zero C (b.castSucc.succ) (fun i => by simp [C])]
    rfl
  have h1 : C.submatrix Fin.succ Fin.succ = B.submatrix (R ∘ Fin.succ) J := by
    ext x y
    simp [C]
  have h2 : (C.submatrix Fin.castSucc Fin.castSucc).det = (-1) ^ ((b : ℕ) + 1) *
      (B.submatrix (R ∘ Fin.castSucc ∘ b.succ.succAbove) (J ∘ Fin.castSucc)).det := by
    rw [det_eq_of_col_zero _ b.succ (fun i => by
      simp only [C, Matrix.submatrix_apply, Matrix.of_apply, Fin.castSucc_zero, Fin.cases_zero,
        Fin.succ_castSucc, Fin.castSucc_inj])]
    congr 2
  have h3 : (C.submatrix Fin.succ Fin.castSucc).det = (-1) ^ (b : ℕ) *
      (B.submatrix (R ∘ Fin.succ ∘ b.castSucc.succAbove) (J ∘ Fin.castSucc)).det := by
    rw [det_eq_of_col_zero _ b.castSucc (fun i => by
      simp only [C, Matrix.submatrix_apply, Matrix.of_apply, Fin.castSucc_zero, Fin.cases_zero,
        Fin.succ_inj])]
    congr 2
  have h4 : C.submatrix Fin.castSucc Fin.succ = B.submatrix (R ∘ Fin.castSucc) J := by
    ext x y
    simp [C]
  have h5 : C.submatrix (fun x : Fin K => x.castSucc.succ) (fun x : Fin K => x.castSucc.succ) =
      B.submatrix (R ∘ Fin.succ ∘ Fin.castSucc) (J ∘ Fin.castSucc) := by
    ext x y
    simp [C]
  rw [h0, h1, h2, h3, h4, h5, pow_succ] at hC
  rcases neg_one_pow_eq_or ℝ (b : ℕ) with hs | hs <;> rw [hs] at hC
  · linear_combination (-1 : ℝ) * hC
  · linear_combination hC

/-- Filling the gaps in the rows: if every minor of order $K$ is positive, and the minors of order
$K + 1$ on the columns $J$ are positive whenever their rows are consecutive, then every minor of
order $K + 1$ on the columns $J$ is positive. -/
private lemma det_pos_of_rows (B : Matrix (Fin n) (Fin n) ℝ) (K : ℕ)
    (hlow : ∀ I J : Fin K → Fin n, StrictMono I → StrictMono J → 0 < (B.submatrix I J).det)
    (J : Fin (K + 1) → Fin n) (hJ : StrictMono J)
    (hbase : ∀ I : Fin (K + 1) → Fin n, StrictMono I →
      (∃ i₀ : ℕ, ∀ t : Fin (K + 1), (I t : ℕ) = i₀ + t) → 0 < (B.submatrix I J).det)
    (I : Fin (K + 1) → Fin n) (hI : StrictMono I) : 0 < (B.submatrix I J).det := by
  suffices H : ∀ s, ∀ I : Fin (K + 1) → Fin n, StrictMono I →
      (I (Fin.last K) : ℕ) - I 0 = s → 0 < (B.submatrix I J).det from H _ I hI rfl
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
  intro I hI hs
  by_cases hc : ∃ i₀ : ℕ, ∀ t : Fin (K + 1), (I t : ℕ) = i₀ + t
  · exact hbase I hI hc
  obtain ⟨t, ht⟩ : ∃ t : Fin K, (I t.castSucc : ℕ) + 1 < I t.succ := by
    by_contra! hno
    refine hc ⟨I 0, fun x => ?_⟩
    induction x using Fin.induction with
    | zero => rfl
    | succ x ihx =>
      have h1 := hno x
      have h2 := Fin.lt_def.1 (hI (Fin.castSucc_lt_succ (i := x)))
      rw [Fin.val_castSucc] at ihx
      rw [Fin.val_succ]
      omega
  have hβ : ((t.castSucc.succ : Fin (K + 2)) : ℕ) = t + 1 := rfl
  let p : Fin n := ⟨(I t.castSucc : ℕ) + 1, by have := (I t.succ).isLt; omega⟩
  let R : Fin (K + 2) → Fin n := Fin.insertNth (α := fun _ => Fin n) t.castSucc.succ p I
  have hRβ : R t.castSucc.succ = p := Fin.insertNth_apply_same _ _ _
  have hRs : ∀ x, R (t.castSucc.succ.succAbove x) = I x := Fin.insertNth_apply_succAbove _ _ _
  have hR : StrictMono R := by
    intro a c hac
    rcases Fin.eq_self_or_eq_succAbove t.castSucc.succ a with rfl | ⟨a, rfl⟩ <;>
      rcases Fin.eq_self_or_eq_succAbove t.castSucc.succ c with rfl | ⟨c, rfl⟩
    · exact absurd hac (lt_irrefl _)
    · rw [hRβ, hRs]
      have hle : t.succ ≤ c := by
        have := Fin.lt_def.1 hac
        rw [val_succAbove, hβ] at this
        rw [Fin.le_def, Fin.val_succ]
        split_ifs at this <;> omega
      have := Fin.le_def.1 (hI.monotone hle)
      rw [Fin.lt_def]
      change (I t.castSucc : ℕ) + 1 < I c
      omega
    · rw [hRβ, hRs]
      have hle : a ≤ t.castSucc := by
        have := Fin.lt_def.1 hac
        rw [val_succAbove, hβ] at this
        rw [Fin.le_def, Fin.val_castSucc]
        split_ifs at this <;> omega
      have := Fin.le_def.1 (hI.monotone hle)
      rw [Fin.lt_def]
      change (I a : ℕ) < I t.castSucc + 1
      omega
    · rw [hRs, hRs]
      exact hI ((Fin.strictMono_succAbove _).lt_iff_lt.1 hac)
  have hRI : R ∘ (t.castSucc.succ).succAbove = I := funext hRs
  have hlast : R (Fin.last K).succ = I (Fin.last K) := by
    rw [← hRs, Fin.succAbove_of_le_castSucc]
    rw [Fin.le_def, hβ, Fin.val_castSucc, Fin.val_last]
    have := t.isLt
    omega
  have hfirst : R (Fin.castSucc 0) = I 0 := by
    rw [← hRs, Fin.succAbove_of_castSucc_lt]
    rw [Fin.lt_def, hβ, Fin.val_castSucc, Fin.val_zero]
    omega
  have a1 := Fin.lt_def.1 (hR (Fin.castSucc_lt_succ (i := (0 : Fin (K + 1)))))
  have a2 := Fin.le_def.1 (hR.monotone (show (0 : Fin (K + 1)).succ ≤ (Fin.last K).succ from
    Fin.le_def.2 (by rw [Fin.val_succ, Fin.val_succ, Fin.val_zero, Fin.val_last]; omega)))
  have a3 := Fin.lt_def.1 (hR (Fin.castSucc_lt_succ (i := Fin.last K)))
  have a4 := Fin.le_def.1 (hR.monotone (show (0 : Fin (K + 1)).castSucc ≤ (Fin.last K).castSucc
    from Fin.le_def.2 (by rw [Fin.val_castSucc, Fin.val_castSucc, Fin.val_zero]; omega)))
  rw [hlast] at a2 a3
  rw [hfirst] at a1 a4
  have hbc : 0 < (B.submatrix (R ∘ Fin.succ) J).det :=
    ih _ (by simp only [Function.comp_apply]; omega) (R ∘ Fin.succ)
      (hR.comp Fin.strictMono_succ) rfl
  have hab : 0 < (B.submatrix (R ∘ Fin.castSucc) J).det :=
    ih _ (by simp only [Function.comp_apply]; omega) (R ∘ Fin.castSucc)
      (hR.comp Fin.strictMono_castSucc) rfl
  have hb := hlow _ _ (hR.comp (Fin.strictMono_succ.comp Fin.strictMono_castSucc))
    (hJ.comp Fin.strictMono_castSucc)
  have ha := hlow _ _ (hR.comp (Fin.strictMono_castSucc.comp (Fin.strictMono_succAbove t.succ)))
    (hJ.comp Fin.strictMono_castSucc)
  have hc' := hlow _ _
    (hR.comp (Fin.strictMono_succ.comp (Fin.strictMono_succAbove t.castSucc)))
    (hJ.comp Fin.strictMono_castSucc)
  have key := three_term B R J t
  rw [hRI] at key
  have hpos : 0 < (B.submatrix I J).det *
      (B.submatrix (R ∘ Fin.succ ∘ Fin.castSucc) (J ∘ Fin.castSucc)).det := by
    rw [key]
    exact add_pos (mul_pos hbc ha) (mul_pos hab hc')
  exact (mul_pos_iff_of_pos_right hb).1 hpos

/-- Fekete's lemma: a square matrix whose minors with consecutive rows and consecutive columns
are all positive has positive minors. -/
private lemma hasPositiveMinors_of_consecutive (B : Matrix (Fin n) (Fin n) ℝ)
    (h : ∀ (k : ℕ) (I J : Fin k → Fin n), StrictMono I → StrictMono J →
      (∃ i₀ : ℕ, ∀ t : Fin k, (I t : ℕ) = i₀ + t) →
      (∃ j₀ : ℕ, ∀ t : Fin k, (J t : ℕ) = j₀ + t) → 0 < (B.submatrix I J).det) :
    Matrix.HasPositiveMinors B := by
  intro k
  induction k with
  | zero =>
    intro I J _ _
    rw [Matrix.det_fin_zero]
    exact one_pos
  | succ K ih =>
    have step1 : ∀ J : Fin (K + 1) → Fin n, StrictMono J →
        (∃ j₀ : ℕ, ∀ t : Fin (K + 1), (J t : ℕ) = j₀ + t) →
        ∀ I : Fin (K + 1) → Fin n, StrictMono I → 0 < (B.submatrix I J).det :=
      fun J hJ hcJ I hI =>
        det_pos_of_rows B K ih J hJ (fun I hI hcI => h _ I J hI hJ hcI hcJ) I hI
    intro I J hI hJ
    have hT := det_pos_of_rows Bᵀ K
      (fun I' J' hI' hJ' => by
        rw [← Matrix.transpose_submatrix, Matrix.det_transpose]
        exact ih J' I' hJ' hI')
      I hI
      (fun J' hJ' hcJ' => by
        rw [← Matrix.transpose_submatrix, Matrix.det_transpose]
        exact step1 J' hJ' hcJ' I hI)
      J hJ
    rwa [← Matrix.transpose_submatrix, Matrix.det_transpose] at hT

/-- The consecutive block of order `k` whose upper-left corner is in row `i₀` and column `j₀`. -/
private def block (B : Matrix (Fin n) (Fin n) ℝ) (k i₀ j₀ : ℕ) (hi : i₀ + k ≤ n)
    (hj : j₀ + k ≤ n) : Matrix (Fin k) (Fin k) ℝ :=
  B.submatrix
    (fun r : Fin k =>
      (⟨i₀ + r, (Nat.add_lt_add_of_le_of_lt (Nat.le_refl i₀) r.isLt).trans_le hi⟩ : Fin n))
    (fun c : Fin k =>
      (⟨j₀ + c, (Nat.add_lt_add_of_le_of_lt (Nat.le_refl j₀) c.isLt).trans_le hj⟩ : Fin n))

private lemma block_submatrix (B : Matrix (Fin n) (Fin n) ℝ) {k m : ℕ} (i j i' j' : ℕ)
    (hi : i + k ≤ n) (hj : j + k ≤ n) (hi' : i' + m ≤ n) (hj' : j' + m ≤ n)
    (f g : Fin m → Fin k) (hf : ∀ x, i + (f x : ℕ) = i' + x) (hg : ∀ x, j + (g x : ℕ) = j' + x) :
    (block B k i j hi hj).submatrix f g = block B m i' j' hi' hj' := by
  ext x y
  exact congrArg₂ (fun a b => B a b) (Fin.ext (hf x)) (Fin.ext (hg y))

/-- Initial minors positive implies every consecutive minor positive. -/
private lemma block_pos (B : Matrix (Fin n) (Fin n) ℝ)
    (h : ∀ (k i₀ j₀ : ℕ) (hi : i₀ + k ≤ n) (hj : j₀ + k ≤ n), (i₀ = 0 ∨ j₀ = 0) →
      0 < (block B k i₀ j₀ hi hj).det) :
    ∀ (s k i₀ j₀ : ℕ) (hi : i₀ + k ≤ n) (hj : j₀ + k ≤ n), i₀ + j₀ = s →
      0 < (block B k i₀ j₀ hi hj).det := by
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ihs =>
  intro k
  induction k with
  | zero =>
    intro _ _ _ _ _
    rw [Matrix.det_fin_zero]
    exact one_pos
  | succ k ihk =>
    intro i₀ j₀ hi hj hs
    rcases Nat.eq_zero_or_pos i₀ with rfl | hi0
    · exact h _ _ _ _ _ (Or.inl rfl)
    rcases Nat.eq_zero_or_pos j₀ with rfl | hj0
    · exact h _ _ _ _ _ (Or.inr rfl)
    obtain ⟨i, rfl⟩ : ∃ i, i₀ = i + 1 := ⟨i₀ - 1, by omega⟩
    obtain ⟨j, rfl⟩ : ∃ j, j₀ = j + 1 := ⟨j₀ - 1, by omega⟩
    have hi2 : i + (k + 2) ≤ n := by omega
    have hj2 : j + (k + 2) ≤ n := by omega
    have hi1 : i + (k + 1) ≤ n := by omega
    have hj1 : j + (k + 1) ≤ n := by omega
    have hi3 : i + 1 + k ≤ n := by omega
    have hj3 : j + 1 + k ≤ n := by omega
    have hC := CarrollIdentity.carroll_identity k ℝ (block B (k + 2) i j hi2 hj2) 0
      (Fin.last (k + 1)) (by rw [Ne, Fin.ext_iff, Fin.val_zero, Fin.val_last]; omega)
    rw [Fin.succAbove_zero, Fin.succAbove_last, det_inner,
      block_submatrix B i j (i + 1) (j + 1) hi2 hj2 hi hj Fin.succ Fin.succ
        (fun x => by rw [Fin.val_succ]; omega) (fun x => by rw [Fin.val_succ]; omega),
      block_submatrix B i j i j hi2 hj2 hi1 hj1 Fin.castSucc Fin.castSucc
        (fun x => by rw [Fin.val_castSucc]) (fun x => by rw [Fin.val_castSucc]),
      block_submatrix B i j (i + 1) j hi2 hj2 (by omega) hj1 Fin.succ Fin.castSucc
        (fun x => by rw [Fin.val_succ]; omega) (fun x => by rw [Fin.val_castSucc]),
      block_submatrix B i j i (j + 1) hi2 hj2 hi1 (by omega) Fin.castSucc Fin.succ
        (fun x => by rw [Fin.val_castSucc]) (fun x => by rw [Fin.val_succ]; omega),
      block_submatrix B i j (i + 1) (j + 1) hi2 hj2 hi3 hj3 (fun x => x.castSucc.succ)
        (fun x => x.castSucc.succ) (fun x => by rw [Fin.val_succ, Fin.val_castSucc]; omega)
        (fun x => by rw [Fin.val_succ, Fin.val_castSucc]; omega)] at hC
    have hCpos := ihs (i + j) (by omega) (k + 2) i j hi2 hj2 rfl
    have hinner := ihk (i + 1) (j + 1) hi3 hj3 hs
    have htl := ihs (i + j) (by omega) (k + 1) i j hi1 hj1 rfl
    have hbl := ihs (i + 1 + j) (by omega) (k + 1) (i + 1) j (by omega) hj1 rfl
    have htr := ihs (i + (j + 1)) (by omega) (k + 1) i (j + 1) hi1 (by omega) rfl
    have hprod : 0 < (block B (k + 1) (i + 1) (j + 1) hi hj).det *
        (block B (k + 1) i j hi1 hj1).det := by
      nlinarith [mul_pos hCpos hinner, mul_pos hbl htr]
    exact (mul_pos_iff_of_pos_right htl).1 hprod

end InitialMinors

/-- **Gasca–Peña criterion for total positivity.** Let $A$ be a real $n \times n$ matrix whose
rows and columns are indexed by $0, \dots, n - 1$. Then $A$ is totally positive (has positive
minors) if and only if all its initial minors are positive: for all natural numbers $k$, $i_0$
and $j_0$ with $i_0 + k \le n$, $j_0 + k \le n$ and $i_0 = 0$ or $j_0 = 0$, the $k \times k$
submatrix of $A$ with rows $i_0, \dots, i_0 + k - 1$ and columns $j_0, \dots, j_0 + k - 1$ has
positive determinant.

Source: Abdelhak Taane, Ihab-Eddine Djellas and Mohammed Mekkaoui, *Total Positivity of Toeplitz
Matrices Involving Generalized Hyper-Fibonacci Numbers*, Journal of Integer Sequences 29 (2026),
Article 26.2.5, Theorem 3, p. 4
(<https://cs.uwaterloo.ca/journals/JIS/VOL29/Djellas/djellas7.pdf#page=4>),
attributed there to M. Gasca and J. M. Peña, reference [18] (`jis-2026-26.2.5-thm-3`).
The square real-matrix criterion is proved here. -/
public theorem hasPositiveMinors_iff_initial_minors_pos {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) :
    Matrix.HasPositiveMinors A ↔
      ∀ (k i₀ j₀ : ℕ) (hi : i₀ + k ≤ n) (hj : j₀ + k ≤ n), (i₀ = 0 ∨ j₀ = 0) →
        0 < (A.submatrix
          (fun r : Fin k =>
            (⟨i₀ + r, (Nat.add_lt_add_of_le_of_lt (Nat.le_refl i₀) r.isLt).trans_le hi⟩ : Fin n))
          (fun c : Fin k =>
            (⟨j₀ + c, (Nat.add_lt_add_of_le_of_lt (Nat.le_refl j₀) c.isLt).trans_le hj⟩ :
              Fin n))).det := by
  constructor
  · intro hA k i₀ j₀ hi hj _
    exact hA k _ _ (fun a b hab => Fin.mk_lt_mk.2 (Nat.add_lt_add_left hab i₀))
      (fun a b hab => Fin.mk_lt_mk.2 (Nat.add_lt_add_left hab j₀))
  · intro h
    have hblock := InitialMinors.block_pos A h
    apply InitialMinors.hasPositiveMinors_of_consecutive
    rintro k I J - - ⟨i₀, hI0⟩ ⟨j₀, hJ0⟩
    cases k with
    | zero =>
      rw [Matrix.det_fin_zero]
      exact one_pos
    | succ k =>
      have hi : i₀ + (k + 1) ≤ n := by
        have h1 := hI0 (Fin.last k)
        have h2 := (I (Fin.last k)).isLt
        rw [Fin.val_last] at h1
        omega
      have hj : j₀ + (k + 1) ≤ n := by
        have h1 := hJ0 (Fin.last k)
        have h2 := (J (Fin.last k)).isLt
        rw [Fin.val_last] at h1
        omega
      have e : A.submatrix I J = InitialMinors.block A (k + 1) i₀ j₀ hi hj := by
        ext x y
        exact congrArg₂ (fun a b => A a b) (Fin.ext (hI0 x)) (Fin.ext (hJ0 y))
      rw [e]
      exact hblock _ _ _ _ hi hj rfl

end MetaMathlibExt
