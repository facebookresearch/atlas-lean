/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Digraph.TournamentScoreSequence
public import Mathlib.Data.Nat.Factorial.DoubleFactorial
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fin.Tuple.Reflection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Mean determinant of a uniformly chosen labelled tournament

Separate the incident edges at one vertex from the tournament on its complement. Expanding the
determinant in the incident row and column and averaging over their signs leaves only the
principal minors. Deleting a second vertex gives a uniform tournament of order two less.
Thus the mean in order $n+2$ is $(n+1)$ times the mean in order $n$.
-/

open Matrix Finset
open MathlibExt.GraphTheory.TournamentScoreSequenceWanted (IsTournament)

namespace TournamentMean

private abbrev Tour (n : ℕ) := {T : Fin n → Fin n → Bool // IsTournament T}

private def seidel {n : ℕ} (T : Fin n → Fin n → Bool) : Matrix (Fin n) (Fin n) ℚ :=
  Matrix.of fun i j ↦ if i = j then 0 else if T i j then 1 else -1

private def signBit (b : Bool) : ℚ := if b then 1 else -1

private def border {n : ℕ} (v : Fin n → Bool) (A : Matrix (Fin n) (Fin n) ℚ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ :=
  Matrix.of <| Fin.cases (Fin.cases 0 (fun j ↦ signBit (v j)))
    (fun i ↦ Fin.cases (-signBit (v i)) (A i))

private noncomputable def avg {α : Type*} [Fintype α] (f : α → ℚ) : ℚ := (∑ a, f a) / Fintype.card α

section

variable {n : ℕ}

private theorem reverse_eq_not (T : Tour n) {a b : Fin n} (h : a ≠ b) :
    T.val b a = !T.val a b := by
  have hne := T.property.2 a b h
  cases ha : T.val a b <;> cases hb : T.val b a <;> simp_all

private def restrictAt (j : Fin (n + 1)) (T : Tour (n + 1)) : Tour n :=
  ⟨fun a b ↦ T.val (j.succAbove a) (j.succAbove b),
   fun _ ↦ T.property.1 _, fun _ _ h ↦ T.property.2 _ _ (Fin.succAbove_right_injective.ne h)⟩

private def insertEdges (j : Fin (n + 1)) (v : Fin n → Bool) (S : Tour n) :
    Fin (n + 1) → Fin (n + 1) → Bool :=
  j.insertNth (α := fun _ ↦ Fin (n + 1) → Bool)
    (j.insertNth (α := fun _ ↦ Bool) false v)
    (fun a ↦ j.insertNth (α := fun _ ↦ Bool) (!v a) (S.val a))

private def insertAt (j : Fin (n + 1)) (v : Fin n → Bool) (S : Tour n) : Tour (n + 1) := by
  refine ⟨insertEdges j v S, ?_, ?_⟩
  · intro a
    induction a using j.succAboveCases <;> simp [insertEdges, S.property.1]
  · intro a b
    induction a using j.succAboveCases <;> induction b using j.succAboveCases
    · simp
    · simp [insertEdges]
    · simp [insertEdges]
    · intro h
      simpa only [insertEdges, Fin.insertNth_apply_succAbove] using
        S.property.2 _ _ (fun e ↦ h (congrArg j.succAbove e))

/- Split off the outgoing edges of `j`, retaining its complement in increasing order. -/
private def splitAt (j : Fin (n + 1)) : Tour (n + 1) ≃ (Fin n → Bool) × Tour n where
  toFun T := (fun a ↦ T.val j (j.succAbove a), restrictAt j T)
  invFun p := insertAt j p.1 p.2
  left_inv T := by
    apply Subtype.ext
    funext a b
    induction a using j.succAboveCases <;> induction b using j.succAboveCases
    · simp [insertAt, insertEdges, T.property.1]
    · simp [insertAt, insertEdges]
    · simpa [insertAt, insertEdges] using (reverse_eq_not T (Fin.ne_succAbove j _)).symm
    · simp [insertAt, insertEdges, restrictAt]
  right_inv := by
    rintro ⟨v, S⟩
    apply Prod.ext
    · funext a
      simp [insertAt, insertEdges]
    · apply Subtype.ext
      funext a b
      simp [restrictAt, insertAt, insertEdges]

@[simp] private theorem splitAt_fst_apply (j : Fin (n + 1)) (T : Tour (n + 1)) (a : Fin n) :
    (splitAt j T).1 a = T.val j (j.succAbove a) := rfl

@[simp] private theorem splitAt_snd_apply (j : Fin (n + 1)) (T : Tour (n + 1)) (a b : Fin n) :
    (splitAt j T).2.val a b = T.val (j.succAbove a) (j.succAbove b) := rfl

/- Deleting `j` takes the corresponding principal submatrix of the Seidel matrix. -/
private theorem seidel_splitAt (j : Fin (n + 1)) (T : Tour (n + 1)) :
    seidel (splitAt j T).2.val = (seidel T.val).submatrix j.succAbove j.succAbove := by
  ext a b
  by_cases h : a = b
  · simp [seidel, Matrix.submatrix, h]
  · cases hv : T.val (j.succAbove a) (j.succAbove b) <;> simp [seidel, Matrix.submatrix, h, hv]

/- At vertex zero the incident signs form the top row and their negatives the left column. -/
private theorem seidel_eq_border_splitAt_zero (T : Tour (n + 1)) :
    seidel T.val = border ((splitAt 0 T).1) (seidel (splitAt 0 T).2.val) := by
  ext a b
  induction a using Fin.cases <;> induction b using Fin.cases
  · simp [seidel, border]
  · rename_i b
    cases hv : T.val 0 b.succ <;> simp [seidel, border, signBit, (Fin.succ_ne_zero b).symm, hv]
  · rename_i a
    have h := reverse_eq_not T (Fin.succ_ne_zero a).symm
    cases hv : T.val 0 a.succ <;> simp [seidel, border, signBit, h, hv]
  · rename_i a b
    simpa [border] using (congrFun (congrFun (seidel_splitAt 0 T) a) b).symm

end

/- Distinct coordinate signs cancel in pairs; each diagonal summand is one. -/
private theorem sum_sign_orthogonal {n : ℕ} (i j : Fin n) :
    (∑ v : Fin n → Bool, signBit (v i) * signBit (v j)) =
      if i = j then (Fintype.card (Fin n → Bool) : ℚ) else 0 := by
  by_cases hij : i = j
  · subst j
    have sq (b : Bool) : signBit b * signBit b = 1 := by cases b <;> norm_num [signBit]
    simp [sq]
  · simp only [hij, ↓reduceIte]
    let flip (v : Fin n → Bool) (k : Fin n) := if k = i then !(v k) else v k
    have hinv : Function.Involutive flip := by
      intro v
      funext k
      by_cases hk : k = i <;> simp [flip, hk]
    let e : (Fin n → Bool) ≃ (Fin n → Bool) := ⟨flip, flip, hinv, hinv⟩
    let term (v : Fin n → Bool) := signBit (v i) * signBit (v j)
    have neg_bit (b : Bool) : signBit (!b) = -signBit b := by cases b <;> norm_num [signBit]
    have hneg (v : Fin n → Bool) : term (e v) = -term v := by
      change signBit (flip v i) * signBit (flip v j) = -(signBit (v i) * signBit (v j))
      simp [flip, Ne.symm hij, neg_bit]
    have h := e.sum_comp term
    simp only [hneg, Finset.sum_neg_distrib] at h
    change (∑ v, term v) = 0
    linarith

/- Coordinate signs are orthonormal for the uniform average on the Boolean cube. -/
private theorem sign_orthogonal {n : ℕ} (i j : Fin n) :
    avg (fun v : Fin n → Bool ↦ signBit (v i) * signBit (v j)) =
      if i = j then 1 else 0 := by
  rw [avg, sum_sign_orthogonal]
  split <;> simp

/- Expand first along the border row, then down the border column of each minor. -/
private lemma det_border_expand {n : ℕ} (v : Fin (n + 1) → Bool)
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ) :
    (border v A).det = ∑ j, ∑ i, signBit (v i) * signBit (v j) *
      (((-1 : ℚ) ^ (j : ℕ) * (-1 : ℚ) ^ (i : ℕ)) *
        (A.submatrix i.succAbove j.succAbove).det) := by
  rw [det_succ_row_zero, Fin.sum_univ_succ]
  have h00 : border v A 0 0 = 0 := rfl
  simp only [h00, mul_zero, zero_mul, zero_add]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [det_succ_column_zero, mul_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  have hminor : (((border v A).submatrix Fin.succ j.succ.succAbove).submatrix i.succAbove
      Fin.succ) = A.submatrix i.succAbove j.succAbove := by
    ext a b
    simp [submatrix_apply, Fin.succ_succAbove_succ, border]
  rw [hminor]
  simp only [submatrix_apply, Fin.succ_succAbove_zero, Fin.val_succ, pow_succ]
  change _ * signBit (v j) * (_ * -signBit (v i) * _) = _
  ring

private lemma avg_fin_sum {α ι : Type*} [Fintype α] [Fintype ι] (f : ι → α → ℚ) :
    avg (fun a ↦ ∑ i, f i a) = ∑ i, avg (f i) := by
  simp only [avg, sum_div]
  exact sum_comm

private lemma avg_mul_right {α : Type*} [Fintype α] (f : α → ℚ) (c : ℚ) :
    avg (fun a ↦ f a * c) = avg f * c := by
  rw [avg, avg, ← sum_mul]
  ring

/- Averaging a signed border leaves exactly the principal codimension-one minors. -/
private theorem border_mean {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ) :
    avg (fun v : Fin (n + 1) → Bool ↦ (border v A).det) =
      ∑ j : Fin (n + 1), (A.submatrix j.succAbove j.succAbove).det := by
  simp_rw [det_border_expand, avg_fin_sum, avg_mul_right, sign_orthogonal]
  simp [ite_mul, ← mul_pow]

private noncomputable abbrev detMean (n : ℕ) := avg (fun t : Tour n ↦ (seidel t.val).det)

private lemma avg_reindex_prod {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (e : α ≃ β × γ) (f : β → γ → ℚ) :
    avg (fun a ↦ f (e a).1 (e a).2) = avg (fun g ↦ avg (fun b ↦ f b g)) := by
  classical
  unfold avg
  rw [show (∑ a, f (e a).1 (e a).2) = ∑ p : β × γ, f p.1 p.2 from
      e.sum_comp (fun p ↦ f p.1 p.2), Fintype.card_congr e, Fintype.card_prod,
    Fintype.sum_prod_type, Finset.sum_comm, ← Finset.sum_div, Nat.cast_mul, div_div]

private lemma delete_mean {n : ℕ} (j : Fin (n + 1)) :
    avg (fun T : Tour (n + 1) ↦ ((seidel T.val).submatrix j.succAbove j.succAbove).det) =
      detMean n := by
  simp_rw [← seidel_splitAt j]
  rw [avg_reindex_prod (splitAt j) (fun _ t ↦ (seidel t.val).det)]
  unfold detMean
  congr 1
  funext t
  simp [avg]

private lemma mean_step (n : ℕ) : detMean (n + 2) = (n + 1 : ℕ) * detMean n := by
  change avg (fun T : Tour (n + 2) ↦ (seidel T.val).det) = _
  conv_lhs => arg 1; ext T; rw [seidel_eq_border_splitAt_zero T]
  rw [avg_reindex_prod (splitAt 0) (fun v t ↦ (border v (seidel t.val)).det)]
  simp_rw [border_mean]
  rw [avg_fin_sum]
  simp [delete_mean]

private lemma mean_base : detMean 0 = 1 := by
  have : Nonempty (Tour 0) := ⟨⟨fun _ _ ↦ false, ⟨by simp, by simp⟩⟩⟩
  simp [detMean, avg, Fintype.card_ne_zero]

private lemma mean_finish {n : ℕ} (hn : Even n) : detMean n = ((n - 1).doubleFactorial : ℚ) := by
  obtain ⟨m, rfl⟩ := hn
  induction m with
  | zero => simpa using mean_base
  | succ m ih =>
    rw [show m + 1 + (m + 1) = m + m + 2 by omega, mean_step, ih]
    rw [show m + m + 2 - 1 = m + m + 1 by omega, Nat.doubleFactorial_add_one, Nat.cast_mul]

private lemma tour_card (n : ℕ) :
    Fintype.card (Tour n) = 2 ^ n.choose 2 := by
  induction n with
  | zero =>
    have : Nonempty (Tour 0) := ⟨⟨fun _ _ ↦ false, ⟨by simp, by simp⟩⟩⟩
    have : Subsingleton (Tour 0) := ⟨fun x y ↦ Subtype.ext (funext (fun i ↦ Fin.elim0 i))⟩
    let : Unique (Tour 0) := uniqueOfSubsingleton (Classical.choice ‹Nonempty (Tour 0)›)
    simp [Fintype.card_unique]
  | succ n ih =>
    rw [Fintype.card_congr (splitAt (0 : Fin (n + 1))), Fintype.card_prod, ih,
      Nat.choose_succ_succ n 1, Nat.choose_one_right, pow_add]
    simp

/-- **Mean determinant of a labelled tournament of even order.**

There are $2^{\binom n2}$ tournaments on $n$ labelled vertices. Choose one, $T$, uniformly, where
$n$ is even. Its skew-adjacency (Seidel) matrix $S(T)$ has zero diagonal, and for $i\ne j$
the entry is $1$ if $i$ beats $j$ and $-1$ otherwise. Then the finite average of $\det S(T)$ is
$(n-1)!!$, the product of the positive odd integers below $n$. In order zero the empty matrix
has determinant one and the empty product is one.

Source: S. Klanderman, M. Montee, A. Piotrowski, A. Rice and B. Shader,
*Determinants of Seidel tournament matrices*, Linear Algebra and its Applications 707 (2025),
126–151 ([DOI](https://doi.org/10.1016/j.laa.2024.11.011)), read in
[arXiv:2406.09697v1, Theorem 4.1, p. 10](https://arxiv.org/pdf/2406.09697v1#page=10).
The source proves the positive even-order formula by counting perfect matchings. The proof
here uses expansion along a row and column and includes the empty case. -/
public theorem mean_seidel_det {n : ℕ} (hn : Even n) :
    let S (T : Fin n → Fin n → Bool) : Matrix (Fin n) (Fin n) ℚ :=
      Matrix.of fun i j ↦ if i = j then 0 else if T i j then 1 else -1
    Fintype.card {T : Fin n → Fin n → Bool // IsTournament T} = 2 ^ n.choose 2 ∧
    (∑ T : {T : Fin n → Fin n → Bool // IsTournament T}, (S T.val).det) /
      (2 : ℚ) ^ n.choose 2 = ((n - 1).doubleFactorial : ℚ) := by
  intro S
  refine ⟨tour_card n, ?_⟩
  have h := mean_finish hn
  simpa only [detMean, avg, tour_card, Nat.cast_pow, Nat.cast_ofNat, seidel] using h

end TournamentMean
