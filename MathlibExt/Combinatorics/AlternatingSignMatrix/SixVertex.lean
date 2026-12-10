/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Tactic.ComputeDegree
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import MathlibExt.Combinatorics.AlternatingSignMatrix.Basic

@[expose] public section

namespace MathlibExt.Combinatorics.AlternatingSignMatrix

open MathlibExt.Combinatorics.AlternatingSignMatrixWanted.Combinatorics.AlternatingSignMatrix
open Matrix Polynomial
open scoped BigOperators

/-!
# Structure of the six-vertex partition function

Evaluation at the homogeneous point, compatibility with ring homomorphisms, the degree in the
last column parameter, and the corner recursion.
-/

/-! ### Sums over initial segments of `Fin (m + 1)` -/

private lemma sixVertex_sum_lt_last {M : Type*} [AddCommMonoid M] {m : ℕ}
    (f : Fin (m + 1) → M) :
    ∑ k ∈ Finset.univ.filter (fun k : Fin (m + 1) => k < Fin.last m), f k =
      ∑ k : Fin m, f k.castSucc := by
  rw [Finset.sum_filter, Fin.sum_univ_castSucc]
  simp [Fin.castSucc_lt_last]

private lemma sixVertex_sum_lt_castSucc {M : Type*} [AddCommMonoid M] {m : ℕ}
    (f : Fin (m + 1) → M) (j : Fin m) :
    ∑ k ∈ Finset.univ.filter (fun k : Fin (m + 1) => k < j.castSucc), f k =
      ∑ k ∈ Finset.univ.filter (fun k : Fin m => k < j), f k.castSucc := by
  rw [Finset.sum_filter, Finset.sum_filter, Fin.sum_univ_castSucc]
  have h : ¬ Fin.last m < j.castSucc := not_lt.mpr (Fin.castSucc_lt_last j).le
  simp [h]

private lemma sixVertex_sum_le_castSucc {M : Type*} [AddCommMonoid M] {m : ℕ}
    (f : Fin (m + 1) → M) (j : Fin m) :
    ∑ k ∈ Finset.univ.filter (fun k : Fin (m + 1) => k ≤ j.castSucc), f k =
      ∑ k ∈ Finset.univ.filter (fun k : Fin m => k ≤ j), f k.castSucc := by
  rw [Finset.sum_filter, Finset.sum_filter, Fin.sum_univ_castSucc]
  have h : ¬ Fin.last m ≤ j.castSucc := not_le.mpr (Fin.castSucc_lt_last j)
  simp [h]

private lemma sixVertex_sum_le_last {M : Type*} [AddCommMonoid M] {m : ℕ}
    (f : Fin (m + 1) → M) :
    ∑ k ∈ Finset.univ.filter (fun k : Fin (m + 1) => k ≤ Fin.last m), f k = ∑ k, f k := by
  rw [Finset.filter_true_of_mem fun k _ => Fin.le_last k]

/-! ### Edge states -/

private lemma sixVertex_leftState_last {m : ℕ} (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ)
    (i : Fin (m + 1)) : leftState A i (Fin.last m) + A i (Fin.last m) = ∑ j, A i j := by
  rw [leftState, sixVertex_sum_lt_last, Fin.sum_univ_castSucc]

private lemma sixVertex_upState_last {m : ℕ} (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ)
    (j : Fin (m + 1)) : upState A (Fin.last m) j + A (Fin.last m) j = ∑ i, A i j := by
  rw [upState, sixVertex_sum_lt_last, Fin.sum_univ_castSucc]

private lemma sixVertex_leftState_submatrix {m : ℕ}
    (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ) (i j : Fin m) :
    leftState (A.submatrix Fin.castSucc Fin.castSucc) i j =
      leftState A i.castSucc j.castSucc := by
  unfold leftState
  rw [sixVertex_sum_lt_castSucc]
  rfl

private lemma sixVertex_upState_submatrix {m : ℕ}
    (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ) (i j : Fin m) :
    upState (A.submatrix Fin.castSucc Fin.castSucc) i j =
      upState A i.castSucc j.castSucc := by
  unfold upState
  rw [sixVertex_sum_lt_castSucc]
  rfl

private lemma sixVertex_leftState_zero_or_one {n : ℕ} (A : ASMatrix n) (i j : Fin n) :
    leftState A.1 i j = 0 ∨ leftState A.1 i j = 1 := by
  obtain ⟨j, hj⟩ := j
  cases j with
  | zero =>
    left
    refine Finset.sum_eq_zero fun k hk => ?_
    simp [Fin.lt_def] at hk
  | succ j =>
    have h := A.2.2.1 i ⟨j, by omega⟩
    have hf : (Finset.univ.filter fun k : Fin n => k < ⟨j + 1, hj⟩) =
        Finset.univ.filter fun k : Fin n => k ≤ ⟨j, by omega⟩ := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def,
        Fin.le_iff_val_le_val]
      omega
    unfold leftState
    rw [hf]
    exact h

private lemma sixVertex_upState_zero_or_one {n : ℕ} (A : ASMatrix n) (i j : Fin n) :
    upState A.1 i j = 0 ∨ upState A.1 i j = 1 := by
  obtain ⟨i, hi⟩ := i
  cases i with
  | zero =>
    left
    refine Finset.sum_eq_zero fun k hk => ?_
    simp [Fin.lt_def] at hk
  | succ i =>
    have h := A.2.2.2.1 j ⟨i, by omega⟩
    have hf : (Finset.univ.filter fun k : Fin n => k < ⟨i + 1, hi⟩) =
        Finset.univ.filter fun k : Fin n => k ≤ ⟨i, by omega⟩ := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def,
        Fin.le_iff_val_le_val]
      omega
    unfold upState
    rw [hf]
    exact h

/-! ### The last row and column of an alternating sign matrix -/

private lemma sixVertex_last_row_nonneg {m : ℕ} (A : ASMatrix (m + 1)) (j : Fin (m + 1)) :
    0 ≤ A.1 (Fin.last m) j := by
  have h := sixVertex_upState_last A.1 j
  rw [A.2.2.2.2.2 j] at h
  rcases sixVertex_upState_zero_or_one A (Fin.last m) j with h' | h' <;> omega

private lemma sixVertex_last_col_nonneg {m : ℕ} (A : ASMatrix (m + 1)) (i : Fin (m + 1)) :
    0 ≤ A.1 i (Fin.last m) := by
  have h := sixVertex_leftState_last A.1 i
  rw [A.2.2.2.2.1 i] at h
  rcases sixVertex_leftState_zero_or_one A i (Fin.last m) with h' | h' <;> omega

private lemma sixVertex_corner {m : ℕ} (A : ASMatrix (m + 1)) :
    A.1 (Fin.last m) (Fin.last m) = 0 ∨ A.1 (Fin.last m) (Fin.last m) = 1 := by
  have h := sixVertex_last_row_nonneg A (Fin.last m)
  rcases A.2.1 (Fin.last m) (Fin.last m) with h' | h' | h'
  · omega
  · exact Or.inl h'
  · exact Or.inr h'

private lemma sixVertex_last_row_eq_zero {m : ℕ} (A : ASMatrix (m + 1))
    (ha : A.1 (Fin.last m) (Fin.last m) = 1) (j : Fin m) :
    A.1 (Fin.last m) j.castSucc = 0 := by
  have hs := A.2.2.2.2.1 (Fin.last m)
  rw [Fin.sum_univ_castSucc, ha] at hs
  have hs' : ∑ k : Fin m, A.1 (Fin.last m) k.castSucc = 0 := by linarith
  exact (Finset.sum_eq_zero_iff_of_nonneg fun k _ => sixVertex_last_row_nonneg A _).1 hs' j
    (Finset.mem_univ _)

private lemma sixVertex_last_col_eq_zero {m : ℕ} (A : ASMatrix (m + 1))
    (ha : A.1 (Fin.last m) (Fin.last m) = 1) (i : Fin m) :
    A.1 i.castSucc (Fin.last m) = 0 := by
  have hs := A.2.2.2.2.2 (Fin.last m)
  rw [Fin.sum_univ_castSucc, ha] at hs
  have hs' : ∑ k : Fin m, A.1 k.castSucc (Fin.last m) = 0 := by linarith
  exact (Finset.sum_eq_zero_iff_of_nonneg fun k _ => sixVertex_last_col_nonneg A _).1 hs' i
    (Finset.mem_univ _)

private lemma sixVertex_exists_one_last_col {m : ℕ} (A : ASMatrix (m + 1)) :
    ∃ i, A.1 i (Fin.last m) = 1 := by
  by_contra h
  simp only [not_exists] at h
  have hle : ∑ i, A.1 i (Fin.last m) ≤ 0 := Finset.sum_nonpos fun i _ => by
    rcases A.2.1 i (Fin.last m) with h' | h' | h'
    · omega
    · omega
    · exact absurd h' (h i)
  have := A.2.2.2.2.2 (Fin.last m)
  omega

/-! ### Deleting and adding a corner -/

private lemma sixVertex_restrict_isASM {m : ℕ} (A : ASMatrix (m + 1))
    (ha : A.1 (Fin.last m) (Fin.last m) = 1) :
    IsAlternatingSignMatrix (A.1.submatrix Fin.castSucc Fin.castSucc) := by
  obtain ⟨hent, hrow, hcol, hrs, hcs⟩ := A.2
  refine ⟨fun i j => hent _ _, fun i k => ?_, fun j k => ?_, fun i => ?_, fun j => ?_⟩
  · have h := hrow i.castSucc k.castSucc
    unfold IsZeroOrOne rowPartialSum at h ⊢
    rw [sixVertex_sum_le_castSucc] at h
    simpa only [Matrix.submatrix_apply] using h
  · have h := hcol j.castSucc k.castSucc
    unfold IsZeroOrOne colPartialSum at h ⊢
    rw [sixVertex_sum_le_castSucc] at h
    simpa only [Matrix.submatrix_apply] using h
  · have h := hrs i.castSucc
    rw [Fin.sum_univ_castSucc, sixVertex_last_col_eq_zero A ha i, add_zero] at h
    simpa only [Matrix.submatrix_apply] using h
  · have h := hcs j.castSucc
    rw [Fin.sum_univ_castSucc, sixVertex_last_row_eq_zero A ha j, add_zero] at h
    simpa only [Matrix.submatrix_apply] using h

/-- Delete the last row and column of an alternating sign matrix with corner entry `1`. -/
private def sixVertexRestrictASM {m : ℕ} (A : ASMatrix (m + 1))
    (ha : A.1 (Fin.last m) (Fin.last m) = 1) : ASMatrix m :=
  ⟨A.1.submatrix Fin.castSucc Fin.castSucc, sixVertex_restrict_isASM A ha⟩

private lemma sixVertexRestrictASM_val {m : ℕ} (A : ASMatrix (m + 1))
    (ha : A.1 (Fin.last m) (Fin.last m) = 1) :
    (sixVertexRestrictASM A ha).1 = A.1.submatrix Fin.castSucc Fin.castSucc := rfl

/-- Extend a square matrix by a zero last row and column and a corner entry `1`. -/
private def sixVertexExtend {m : ℕ} (B : Matrix (Fin m) (Fin m) ℤ) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ :=
  Matrix.of fun i j =>
    Fin.lastCases (motive := fun _ => ℤ) (Fin.lastCases (motive := fun _ => ℤ) 1 (fun _ => 0) j)
      (fun i' => Fin.lastCases (motive := fun _ => ℤ) 0 (fun j' => B i' j') j) i

@[simp] private lemma sixVertexExtend_castSucc_castSucc {m : ℕ} (B : Matrix (Fin m) (Fin m) ℤ)
    (i j : Fin m) : sixVertexExtend B i.castSucc j.castSucc = B i j := by
  simp [sixVertexExtend]

@[simp] private lemma sixVertexExtend_castSucc_last {m : ℕ} (B : Matrix (Fin m) (Fin m) ℤ)
    (i : Fin m) : sixVertexExtend B i.castSucc (Fin.last m) = 0 := by
  simp [sixVertexExtend]

@[simp] private lemma sixVertexExtend_last_castSucc {m : ℕ} (B : Matrix (Fin m) (Fin m) ℤ)
    (j : Fin m) : sixVertexExtend B (Fin.last m) j.castSucc = 0 := by
  simp [sixVertexExtend]

@[simp] private lemma sixVertexExtend_last_last {m : ℕ} (B : Matrix (Fin m) (Fin m) ℤ) :
    sixVertexExtend B (Fin.last m) (Fin.last m) = 1 := by
  simp [sixVertexExtend]

private lemma sixVertex_extend_isASM {m : ℕ} (B : ASMatrix m) :
    IsAlternatingSignMatrix (sixVertexExtend B.1) := by
  obtain ⟨hent, hrow, hcol, hrs, hcs⟩ := B.2
  have hrs' : ∀ i, ∑ j, sixVertexExtend B.1 i j = 1 := by
    intro i
    refine Fin.lastCases ?_ (fun i => ?_) i <;> simp [Fin.sum_univ_castSucc, hrs]
  have hcs' : ∀ j, ∑ i, sixVertexExtend B.1 i j = 1 := by
    intro j
    refine Fin.lastCases ?_ (fun j => ?_) j <;> simp [Fin.sum_univ_castSucc, hcs]
  refine ⟨fun i j => ?_, fun i k => ?_, fun j k => ?_, hrs', hcs'⟩
  · refine Fin.lastCases ?_ (fun i => ?_) i <;> refine Fin.lastCases ?_ (fun j => ?_) j <;>
      simp [hent]
  · unfold IsZeroOrOne rowPartialSum
    refine Fin.lastCases ?_ (fun k => ?_) k
    · rw [sixVertex_sum_le_last, hrs']
      right; rfl
    · rw [sixVertex_sum_le_castSucc]
      refine Fin.lastCases ?_ (fun i => ?_) i
      · simp
      · simpa [rowPartialSum, IsZeroOrOne] using hrow i k
  · unfold IsZeroOrOne colPartialSum
    refine Fin.lastCases ?_ (fun k => ?_) k
    · rw [sixVertex_sum_le_last, hcs']
      right; rfl
    · rw [sixVertex_sum_le_castSucc]
      refine Fin.lastCases ?_ (fun j => ?_) j
      · simp
      · simpa [colPartialSum, IsZeroOrOne] using hcol j k

/-! ### Weights -/

private lemma sixVertex_map_vertexWeight {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (q qinv x y : R) {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (i j : Fin n) :
    f (vertexWeight q qinv x y A i j) = vertexWeight (f q) (f qinv) (f x) (f y) A i j := by
  unfold vertexWeight
  split_ifs <;> simp

private lemma sixVertex_weight_one_one {R : Type*} [CommRing R] (q qinv : R)
    (hω : q + qinv = -1) {n : ℕ} (A : ASMatrix n) (i j : Fin n) :
    vertexWeight q qinv 1 1 A.1 i j = (q - qinv) * (-1) ^ (A.1 i j).natAbs := by
  unfold vertexWeight
  rcases A.2.1 i j with h | h | h <;> rw [h]
  · rw [ite_eq_right (by norm_num), ite_eq_left rfl]
    simp only [Int.natAbs_neg, Int.natAbs_one, pow_one]
    linear_combination (q - qinv) * hω
  · simp
  · rw [ite_eq_left rfl]
    simp only [Int.natAbs_one, pow_one]
    linear_combination (q - qinv) * hω

private lemma sixVertex_neg_one_pow_natAbs {R : Type*} [CommRing R] {n : ℕ} (A : ASMatrix n) :
    (-1 : R) ^ (∑ i, ∑ j, (A.1 i j).natAbs) = (-1) ^ n := by
  have hsum : ∑ i, ∑ j, A.1 i j = n := by simp [A.2.2.2.2.1]
  have hdvd : (2 : ℤ) ∣ ∑ i, ∑ j, (((A.1 i j).natAbs : ℤ) - A.1 i j) :=
    Finset.dvd_sum fun i _ => Finset.dvd_sum fun j _ => by
      rcases A.2.1 i j with h | h | h <;> norm_num [h]
  simp only [Finset.sum_sub_distrib, hsum] at hdvd
  have hcast : ((∑ i, ∑ j, (A.1 i j).natAbs : ℕ) : ℤ) =
      ∑ i, ∑ j, ((A.1 i j).natAbs : ℤ) := by simp
  rw [← hcast] at hdvd
  generalize (∑ i, ∑ j, (A.1 i j).natAbs) = N at hdvd ⊢
  rcases le_total n N with hle | hle
  · obtain ⟨k, hk⟩ : ∃ k, N = n + 2 * k := ⟨(N - n) / 2, by omega⟩
    rw [hk, pow_add, pow_mul, neg_one_sq, one_pow, mul_one]
  · obtain ⟨k, hk⟩ : ∃ k, n = N + 2 * k := ⟨(n - N) / 2, by omega⟩
    rw [hk, pow_add, pow_mul, neg_one_sq, one_pow, mul_one]

private lemma sixVertex_natDegree_weight_X {K : Type*} [CommRing K] (q qinv a : K) {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℤ) (i j : Fin n) :
    (vertexWeight (C q) (C qinv) (C a) X A i j).natDegree ≤ if A i j = 1 then 0 else 1 := by
  unfold vertexWeight
  split_ifs <;> compute_degree

/-! ### Main results -/

/-- **Ring homomorphisms commute with the partition function.** For a ring homomorphism
$f : R \to S$ between commutative rings, elements $q, \bar q \in R$ and row and column
parameters $x, y \in R^n$,
$f(Z_n(q, \bar q; x; y)) = Z_n(f(q), f(\bar q); f \circ x; f \circ y)$, where $Z_n$ is
`partitionFn`. -/
theorem map_partitionFn {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (q qinv : R) {n : ℕ} (x y : Fin n → R) :
    f (partitionFn q qinv x y) =
      partitionFn (f q) (f qinv) (fun i => f (x i)) (fun j => f (y j)) := by
  simp only [partitionFn, map_sum, map_prod, sixVertex_map_vertexWeight]

/-- **The partition function at the homogeneous point.** For elements $q, \bar q$ of a
commutative ring $R$ with $q + \bar q = -1$ and every natural number $n$, the partition function
with all row and column parameters equal to $1$ is
$$Z_n(q, \bar q; 1, \dots, 1; 1, \dots, 1) = (-1)^n (q - \bar q)^{n^2} \cdot N_n,$$
where $N_n$ is the number of $n \times n$ alternating sign matrices, cast to $R$. -/
theorem partitionFn_one_one {R : Type*} [CommRing R] (q qinv : R) (hω : q + qinv = -1) (n : ℕ) :
    partitionFn q qinv (fun _ : Fin n => (1 : R)) (fun _ => 1) =
      (-1) ^ n * (q - qinv) ^ (n ^ 2) * (Fintype.card (ASMatrix n) : R) := by
  simp only [partitionFn]
  have key : ∀ A : ASMatrix n, ∏ i, ∏ j, vertexWeight q qinv (1 : R) 1 A.1 i j =
      (-1) ^ n * (q - qinv) ^ (n ^ 2) := by
    intro A
    simp only [sixVertex_weight_one_one q qinv hω A, Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin, Finset.prod_pow_eq_pow_sum,
      sixVertex_neg_one_pow_natAbs A]
    ring
  rw [Finset.sum_congr rfl fun A _ => key A, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

/-- **Degree in the last column parameter.** For a commutative ring $K$, elements
$q, \bar q \in K$, row parameters $x \in K^{m+1}$ and column parameters $y \in K^m$, the
partition function over $K[X]$ with the constants $q, \bar q$, the constant row parameters $x_i$
and the column parameters $y_0, \dots, y_{m-1}, X$ (constants, then the variable $X$ last) is a
polynomial of natural degree at most $m$. -/
theorem natDegree_partitionFn_snoc_X {K : Type*} [CommRing K] (q qinv : K) {m : ℕ}
    (x : Fin (m + 1) → K) (y : Fin m → K) :
    (partitionFn (C q) (C qinv) (fun i => C (x i))
      (Fin.snoc (fun j => C (y j)) X : Fin (m + 1) → K[X])).natDegree ≤ m := by
  simp only [partitionFn]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun A _ => ?_
  obtain ⟨i0, hi0⟩ := sixVertex_exists_one_last_col A
  refine (Polynomial.natDegree_prod_le _ _).trans ((Finset.sum_le_sum
    (g := fun i => if A.1 i (Fin.last m) = 1 then (0 : ℕ) else 1) fun i _ => ?_).trans ?_)
  · rw [Fin.prod_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
    have h0 : ∏ j : Fin m, vertexWeight (C q) (C qinv) (C (x i)) (C (y j)) A.1 i j.castSucc =
        C (∏ j : Fin m, vertexWeight q qinv (x i) (y j) A.1 i j.castSucc) := by
      simp [map_prod, sixVertex_map_vertexWeight]
    rw [h0]
    refine natDegree_mul_le.trans ?_
    rw [natDegree_C, zero_add]
    exact sixVertex_natDegree_weight_X q qinv (x i) A.1 i (Fin.last m)
  · have hle : ∀ i ∈ Finset.univ.erase i0,
        (if A.1 i (Fin.last m) = 1 then (0 : ℕ) else 1) ≤ 1 := fun i _ => by
      split_ifs <;> omega
    calc ∑ i, (if A.1 i (Fin.last m) = 1 then (0 : ℕ) else 1)
        = (if A.1 i0 (Fin.last m) = 1 then (0 : ℕ) else 1) +
            ∑ i ∈ Finset.univ.erase i0, (if A.1 i (Fin.last m) = 1 then (0 : ℕ) else 1) :=
          (Finset.add_sum_erase _ _ (Finset.mem_univ i0)).symm
      _ ≤ 0 + (Finset.univ.erase i0).card • 1 := by
          rw [ite_eq_left hi0]
          exact add_le_add le_rfl (Finset.sum_le_card_nsmul _ _ _ hle)
      _ = m := by simp [Finset.card_erase_of_mem]

/-- **Corner recursion.** For elements $q, \bar q$ of a commutative ring $R$ with $q \bar q = 1$,
row parameters $x = (x_0, \dots, x_m) \in R^{m+1}$ and column parameters
$y = (y_0, \dots, y_{m-1}) \in R^m$, the partition function with last column parameter
$q^2 x_m$ is
$$Z_{m+1}(x; y_0, \dots, y_{m-1}, q^2 x_m) = (q^2 - \bar q^2)\, x_m
\prod_{j < m} (q y_j - \bar q x_m) \prod_{i < m} (q \cdot q^2 x_m - \bar q x_i)\,
Z_m(x_0, \dots, x_{m-1}; y).$$ -/
theorem partitionFn_snoc_corner {R : Type*} [CommRing R] (q qinv : R) (hq : q * qinv = 1)
    {m : ℕ} (x : Fin (m + 1) → R) (y : Fin m → R) :
    partitionFn q qinv x (Fin.snoc y (q ^ 2 * x (Fin.last m)) : Fin (m + 1) → R) =
      (q ^ 2 - qinv ^ 2) * x (Fin.last m) *
        (∏ j : Fin m, (q * y j - qinv * x (Fin.last m))) *
        (∏ i : Fin m, (q * (q ^ 2 * x (Fin.last m)) - qinv * x (Fin.castSucc i))) *
        partitionFn q qinv (fun i : Fin m => x (Fin.castSucc i)) y := by
  simp only [partitionFn]
  rw [Finset.mul_sum, ← Finset.sum_filter_of_ne
    (p := fun A : ASMatrix (m + 1) => A.1 (Fin.last m) (Fin.last m) = 1)]
  · refine Finset.sum_bij (fun A hA => sixVertexRestrictASM A (Finset.mem_filter.1 hA).2)
      (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
    · intro A hA A' hA' h
      have ha := (Finset.mem_filter.1 hA).2
      have ha' := (Finset.mem_filter.1 hA').2
      have hsub := congrArg Subtype.val h
      rw [sixVertexRestrictASM_val, sixVertexRestrictASM_val] at hsub
      apply Subtype.ext
      ext i j
      refine Fin.lastCases ?_ (fun i => ?_) i <;> refine Fin.lastCases ?_ (fun j => ?_) j
      · rw [ha, ha']
      · rw [sixVertex_last_row_eq_zero A ha, sixVertex_last_row_eq_zero A' ha']
      · rw [sixVertex_last_col_eq_zero A ha, sixVertex_last_col_eq_zero A' ha']
      · exact congrFun (congrFun hsub i) j
    · intro B _
      refine ⟨⟨sixVertexExtend B.1, sixVertex_extend_isASM B⟩,
        Finset.mem_filter.2 ⟨Finset.mem_univ _, by simp⟩, ?_⟩
      apply Subtype.ext
      ext i j
      simp [sixVertexRestrictASM_val]
    · intro A hA
      have ha := (Finset.mem_filter.1 hA).2
      simp only [Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last,
        sixVertexRestrictASM_val]
      have hc1 : ∀ i j : Fin m, vertexWeight q qinv (x i.castSucc) (y j) A.1 i.castSucc
          j.castSucc = vertexWeight q qinv (x i.castSucc) (y j)
            (A.1.submatrix Fin.castSucc Fin.castSucc) i j := by
        intro i j
        simp only [vertexWeight, Matrix.submatrix_apply, sixVertex_leftState_submatrix,
          sixVertex_upState_submatrix]
      have hc2 : ∀ i : Fin m, vertexWeight q qinv (x i.castSucc) (q ^ 2 * x (Fin.last m)) A.1
          i.castSucc (Fin.last m) = q * (q ^ 2 * x (Fin.last m)) - qinv * x i.castSucc := by
        intro i
        have h0 := sixVertex_last_col_eq_zero A ha i
        have hl := sixVertex_leftState_last A.1 i.castSucc
        rw [A.2.2.2.2.1, h0, add_zero] at hl
        have hu : upState A.1 i.castSucc (Fin.last m) = 0 := by
          rw [upState, sixVertex_sum_lt_castSucc]
          exact Finset.sum_eq_zero fun k _ => sixVertex_last_col_eq_zero A ha k
        unfold vertexWeight
        rw [h0, ite_eq_right (by norm_num), ite_eq_right (by norm_num), hl, hu,
          ite_eq_right (by norm_num)]
      have hc3 : ∀ j : Fin m, vertexWeight q qinv (x (Fin.last m)) (y j) A.1 (Fin.last m)
          j.castSucc = q * y j - qinv * x (Fin.last m) := by
        intro j
        have h0 := sixVertex_last_row_eq_zero A ha j
        have hu := sixVertex_upState_last A.1 j.castSucc
        rw [A.2.2.2.2.2, h0, add_zero] at hu
        have hl : leftState A.1 (Fin.last m) j.castSucc = 0 := by
          rw [leftState, sixVertex_sum_lt_castSucc]
          exact Finset.sum_eq_zero fun k _ => sixVertex_last_row_eq_zero A ha k
        unfold vertexWeight
        rw [h0, ite_eq_right (by norm_num), ite_eq_right (by norm_num), hl, hu,
          ite_eq_right (by norm_num)]
      have hc4 : vertexWeight q qinv (x (Fin.last m)) (q ^ 2 * x (Fin.last m)) A.1 (Fin.last m)
          (Fin.last m) = (q ^ 2 - qinv ^ 2) * x (Fin.last m) := by
        unfold vertexWeight
        rw [ite_eq_left ha]
      simp only [hc1, hc2, hc3, hc4, Finset.prod_mul_distrib]
      ring
  · intro A _ hne
    by_contra hc
    apply hne
    have h0 : A.1 (Fin.last m) (Fin.last m) = 0 := (sixVertex_corner A).resolve_right hc
    refine Finset.prod_eq_zero (Finset.mem_univ (Fin.last m))
      (Finset.prod_eq_zero (Finset.mem_univ (Fin.last m)) ?_)
    simp only [Fin.snoc_last]
    have hl := sixVertex_leftState_last A.1 (Fin.last m)
    rw [A.2.2.2.2.1, h0, add_zero] at hl
    have hu := sixVertex_upState_last A.1 (Fin.last m)
    rw [A.2.2.2.2.2, h0, add_zero] at hu
    unfold vertexWeight
    rw [h0, ite_eq_right (by norm_num), ite_eq_right (by norm_num), hl, hu, ite_eq_left rfl]
    linear_combination (-(q * x (Fin.last m))) * hq

end MathlibExt.Combinatorics.AlternatingSignMatrix
