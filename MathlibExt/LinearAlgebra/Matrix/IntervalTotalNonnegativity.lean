/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Order.Fin.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Testing total nonnegativity on a matrix interval

In an interval of real rectangular matrices, each ordered minor has a minimizing vertex
whose endpoint choices factor into row and column signs, provided all smaller minors are
nonnegative throughout the interval.
-/

namespace Matrix.IntervalTN
open Finset

private abbrev Mat (m n : ℕ) := Matrix (Fin m) (Fin n) ℝ

private def TN {m n : ℕ} (k : ℕ) (C : Mat m n) :=
  ∀ r ≤ k, ∀ (I : Fin r ↪o Fin m) (J : Fin r ↪o Fin n), 0 ≤ (C.submatrix I J).det

private def box {m n : ℕ} (A B C : Mat m n) :=
  ∀ i j, min (A i j) (B i j) ≤ C i j ∧ C i j ≤ max (A i j) (B i j)

private def vert {m n : ℕ} (A B : Mat m n) (s : Fin m → Bool) (t : Fin n → Bool) : Mat m n :=
  fun i j ↦ if s i = t j then min (A i j) (B i j) else max (A i j) (B i j)

private lemma vbox {m n} (A B : Mat m n) (s t) : box A B (vert A B s t) := by
  intro i j; unfold vert; split <;> simp

private lemma step {r : ℕ} (X Y : Mat (r + 1) (r + 1)) (p q : Fin (r + 1))
    (h : ∀ i j, (i, j) ≠ (p, q) → X i j = Y i j) :
    Y.det - X.det = ((-1 : ℝ) ^ (p.val + q.val) * (Y p q - X p q)) *
      (X.submatrix p.succAbove q.succAbove).det := by
  have e (j : Fin (r + 1)) :
      Y.submatrix p.succAbove j.succAbove = X.submatrix p.succAbove j.succAbove := by
    ext a b; exact (h _ _ (fun he ↦ p.succAbove_ne a (congrArg Prod.fst he))).symm
  rw [det_succ_row Y p, det_succ_row X p, ← sum_sub_distrib]
  simp_rw [e]; rw [sum_eq_single q]
  · ring
  · intro j _ hj; rw [h p j (fun he ↦ hj (congrArg Prod.snd he)), sub_self]
  · simp

private lemma checker {m n} (A B : Mat m n) (k : ℕ)
    (hV : ∀ s t, TN k (vert A B s t)) : ∀ r ≤ k, ∀ C, box A B C →
    ∀ (I : Fin r ↪o Fin m) (J : Fin r ↪o Fin n), 0 ≤ (C.submatrix I J).det := by
  classical
  intro r; induction r with
  | zero => intro _ C _ I J; rw [det_isEmpty]; norm_num
  | succ r ih =>
    intro hr C hb I J
    -- Alternate on positions in this minor, not on positions in the ambient matrix.
    let alt (i : Fin (r + 1)) := i.val % 2 == 0
    let s := Function.extend I alt (fun _ ↦ false)
    let t := Function.extend J alt (fun _ ↦ false)
    let V := vert A B s t
    have val (i j : Fin (r + 1)) : V (I i) (J j) =
        if Even (i.val + j.val) then min (A (I i) (J j)) (B (I i) (J j))
        else max (A (I i) (J j)) (B (I i) (J j)) := by
      simp only [V, vert, s, t, I.injective.extend_apply, J.injective.extend_apply,
        alt, Nat.even_iff]
      by_cases hi : i.val % 2 = 0 <;> by_cases hj : j.val % 2 = 0 <;> simp [hi, hj] <;> omega
    -- Replace selected entries of the checkerboard vertex by entries of C.
    let G (S : Finset (Fin (r + 1) × Fin (r + 1))) : Mat m n := fun a b ↦
      if ∃ i j, I i = a ∧ J j = b ∧ (i, j) ∈ S then C a b else V a b
    have bg (S) : box A B (G S) := by
      intro a b; dsimp only [G]; split <;> first | exact hb _ _ | exact vbox A B s t _ _
    have atG (S) (i j) : G S (I i) (J j) =
        if (i, j) ∈ S then C (I i) (J j) else V (I i) (J j) := by
      simp [G, I.injective.eq_iff, J.injective.eq_iff]
    let U (S : Finset (Fin (r + 1) × Fin (r + 1))) := (G S).submatrix I J
    have mono (S) : 0 ≤ (U S).det := by
      induction S using Finset.induction_on with
      | empty =>
        have he : U ∅ = V.submatrix I J := by ext i j; exact (atG ∅ i j).trans (by simp)
        rw [he]; exact hV s t _ hr I J
      | @insert pq S hn hs =>
        obtain ⟨p, q⟩ := pq
        have unchanged (i j) (hh : (i, j) ≠ (p, q)) : U S i j = U (insert (p, q) S) i j := by
          simp only [U, Matrix.submatrix_apply, atG, mem_insert, hh, false_or]
        have shift := step (U S) (U (insert (p, q) S)) p q unchanged
        have hminor : 0 ≤ ((U S).submatrix p.succAbove q.succAbove).det :=
          ih (by omega) (G S) (bg S) (p.succAboveOrderEmb.trans I) (q.succAboveOrderEmb.trans J)
        have factor : 0 ≤ (-1 : ℝ) ^ (p.val + q.val) * (U (insert (p, q) S) p q - U S p q) := by
          simp only [U, submatrix_apply, atG, mem_insert_self, ite_true, hn, ite_false, val]
          by_cases hp : Even (p.val + q.val)
          · rw [ite_eq_left hp, hp.neg_one_pow, one_mul]; exact sub_nonneg.mpr (hb _ _).1
          · rw [ite_eq_right hp, (Nat.not_even_iff_odd.mp hp).neg_one_pow, neg_one_mul]
            linarith [(hb (I p) (J q)).2]
        exact hs.trans (sub_nonneg.mp (shift ▸ mul_nonneg factor hminor))
    have he : U univ = C.submatrix I J := by ext i j; exact (atG univ i j).trans (by simp)
    exact he ▸ mono univ

/-- **Row-and-column-sign vertex test for total nonnegativity up to order $k$.**

Write $TN_k(C)$ for nonnegativity of all minors of orders $1$ through $k$, taking rows and
columns in increasing order. The interval consists of all matrices with each entry between
the corresponding entries of $A$ and $B$, in either order. Every matrix in the interval is
$TN_k$ if and only if the following matrices are $TN_k$ for all row signs $s$ and column
signs $t$: at $(i,j)$ take the lower endpoint if $s_i=t_j$ and the upper endpoint otherwise.
For signs valued in $\{-1,1\}$ this is the vertex

$$\frac{A+B-D_s|A-B|D_t}{2},$$

where $D_s,D_t$ are diagonal sign matrices and the absolute value is entrywise.

Source: P. N. Choudhury, M. R. Kannan and A. Khare, *Sign non-reversal property for totally
non-negative and totally positive matrices, and testing total positivity of their interval hull*,
Bulletin of the London Mathematical Society 53 (2021), no. 4, 981–990,
[DOI](https://doi.org/10.1112/blms.12475), read in
[arXiv:2007.09999v4](https://arxiv.org/pdf/2007.09999v4#page=4), Definition 1.2(6), p. 2,
and Theorem D, p. 4, with its proof on p. 8. The source assumes $1\le k\le\min(m,n)$;
the remaining sizes, including the empty minor, are proved here. -/
public theorem interval_iff_sign_vertices {m n : ℕ} (k : ℕ) (A B : Matrix (Fin m) (Fin n) ℝ) :
    let T := fun (C : Matrix (Fin m) (Fin n) ℝ) ↦
      ∀ r ≤ k, ∀ (I : Fin r ↪o Fin m) (J : Fin r ↪o Fin n), 0 ≤ (C.submatrix I J).det
    (∀ C, (∀ i j, min (A i j) (B i j) ≤ C i j ∧ C i j ≤ max (A i j) (B i j)) → T C) ↔
      ∀ (s : Fin m → Bool) (t : Fin n → Bool),
        T (fun i j ↦ if s i = t j then min (A i j) (B i j) else max (A i j) (B i j)) := by
  change (∀ C, box A B C → TN k C) ↔ ∀ s t, TN k (vert A B s t)
  exact ⟨fun h s t ↦ h _ (vbox A B s t), fun h C hC r hr ↦ checker A B k h r hr C hC⟩

end Matrix.IntervalTN
