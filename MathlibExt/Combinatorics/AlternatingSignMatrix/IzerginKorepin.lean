/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.Polynomial.Basic
public import MathlibExt.Combinatorics.AlternatingSignMatrix.SixVertex
public import MathlibExt.Combinatorics.AlternatingSignMatrix.YangBaxter

@[expose] public section

namespace MathlibExt.Combinatorics.AlternatingSignMatrix

open MathlibExt.Combinatorics.AlternatingSignMatrixWanted.Combinatorics.AlternatingSignMatrix
open Matrix Polynomial
open scoped BigOperators

/-!
# The Izergin–Korepin determinant

The six-vertex partition function with domain-wall boundary conditions, multiplied by the two
Vandermonde products, equals a determinant (Izergin 1987, Korepin 1982), proved here by
interpolation in the last column parameter.

Both sides are polynomials of degree at most `2m` in the last column parameter `y_{m+1}`. They
agree at the `m` points `y_{m+1} = y_j` (both vanish), at `y_{m+1} = q ^ 2 x_{m+1}` (corner
recursion and induction) and, by symmetry in the row parameters, at `y_{m+1} = q ^ 2 x_k`. For
generic parameters these are `2m + 1` distinct points; the general case follows by working
over the field of rational functions in the parameters.

## References

* A. G. Izergin, *Partition function of the six-vertex model in a finite volume*, Sov. Phys. Dokl.
  32 (1987), 878–879.
* V. E. Korepin, *Calculation of norms of Bethe wave functions*, Comm. Math. Phys. 86 (1982),
  391–418.
-/

namespace IzerginKorepin

universe u

/-- The matrix whose determinant appears in the Izergin–Korepin formula. -/
private def ikMatrix {R : Type*} [CommRing R] (q qinv : R) {n : ℕ} (x y : Fin n → R) :
    Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j : Fin n =>
    ∏ k ∈ Finset.univ.erase j, ((q * x i - qinv * y k) * (q * y k - qinv * x i))

/-- The left side of the Izergin–Korepin formula. -/
private noncomputable def lhs {R : Type*} [CommRing R] (q qinv : R) {n : ℕ} (x y : Fin n → R) : R :=
  partitionFn q qinv x y * ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, ((x i - x j) * (y j - y i))

/-- The right side of the Izergin–Korepin formula. -/
private def rhs {R : Type*} [CommRing R] (q qinv : R) {n : ℕ} (x y : Fin n → R) : R :=
  (q ^ 2 - qinv ^ 2) ^ n * (∏ i, x i) * (ikMatrix q qinv x y).det

private theorem map_lhs {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (q qinv : R) {n : ℕ}
    (x y : Fin n → R) :
    f (lhs q qinv x y) = lhs (f q) (f qinv) (fun i => f (x i)) (fun j => f (y j)) := by
  simp [lhs, map_partitionFn, map_prod]

private theorem map_rhs {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (q qinv : R) {n : ℕ}
    (x y : Fin n → R) :
    f (rhs q qinv x y) = rhs (f q) (f qinv) (fun i => f (x i)) (fun j => f (y j)) := by
  have hM : f.mapMatrix (ikMatrix q qinv x y) =
      ikMatrix (f q) (f qinv) (fun i => f (x i)) (fun j => f (y j)) := by
    ext i j
    simp [ikMatrix, map_prod]
  simp only [rhs, map_mul, map_pow, map_sub, map_prod, RingHom.map_det, hM]

private theorem prod_Ioi_eq_det {R : Type*} [CommRing R] {n : ℕ} (x : Fin n → R) :
    ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (x i - x j) = (vandermonde fun i => -x i).det := by
  rw [det_vandermonde]
  refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
  ring

private theorem prod_Ioi_perm {R : Type*} [CommRing R] {n : ℕ} (x : Fin n → R)
    (σ : Equiv.Perm (Fin n)) :
    ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (x (σ i) - x (σ j)) =
      ((Equiv.Perm.sign σ : ℤ) : R) * ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (x i - x j) := by
  have h1 := prod_Ioi_eq_det (fun i => x (σ i))
  rw [h1, prod_Ioi_eq_det x, ← det_permute]
  congr 1

private theorem lhs_perm {K : Type*} [CommRing K] [IsDomain K] (q qinv : K)
    (hq : q * qinv = 1) {n : ℕ} (x y : Fin n → K) (σ : Equiv.Perm (Fin n)) :
    lhs q qinv (fun i => x (σ i)) y = ((Equiv.Perm.sign σ : ℤ) : K) * lhs q qinv x y := by
  have hZ := partitionFn_comp_perm q qinv hq x y σ
  simp only [Function.comp_def] at hZ
  simp only [lhs, Finset.prod_mul_distrib, prod_Ioi_perm x σ, hZ]
  ring

private theorem rhs_perm {R : Type*} [CommRing R] (q qinv : R) {n : ℕ} (x y : Fin n → R)
    (σ : Equiv.Perm (Fin n)) :
    rhs q qinv (fun i => x (σ i)) y = ((Equiv.Perm.sign σ : ℤ) : R) * rhs q qinv x y := by
  have hM : ikMatrix q qinv (fun i => x (σ i)) y = (ikMatrix q qinv x y).submatrix σ id := by
    ext i j
    simp [ikMatrix]
  simp only [rhs, hM, det_permute, Equiv.prod_comp σ x]
  ring

private theorem prod_erase_eq_prod_ite {M : Type*} [CommMonoid M] {n : ℕ} (g : Fin n → M)
    (a : Fin n) :
    ∏ k ∈ Finset.univ.erase a, g k = ∏ k, if k = a then 1 else g k := by
  rw [← Finset.prod_erase (f := fun k => if k = a then 1 else g k) (a := a) Finset.univ
    (by simp)]
  exact Finset.prod_congr rfl fun k hk => by simp [Finset.ne_of_mem_erase hk]

private theorem prod_erase_castSucc {M : Type*} [CommMonoid M] {m : ℕ} (g : Fin (m + 1) → M)
    (j : Fin m) :
    ∏ k ∈ Finset.univ.erase j.castSucc, g k =
      (∏ k ∈ Finset.univ.erase j, g k.castSucc) * g (Fin.last m) := by
  rw [prod_erase_eq_prod_ite, prod_erase_eq_prod_ite, Fin.prod_univ_castSucc]
  simp [Fin.castSucc_inj, (Fin.castSucc_ne_last j).symm]

private theorem prod_erase_last {M : Type*} [CommMonoid M] {m : ℕ} (g : Fin (m + 1) → M) :
    ∏ k ∈ Finset.univ.erase (Fin.last m), g k = ∏ k : Fin m, g k.castSucc := by
  rw [prod_erase_eq_prod_ite, Fin.prod_univ_castSucc]
  simp [Fin.castSucc_ne_last]

private theorem prod_Ioi_snoc {M : Type*} [CommMonoid M] {m : ℕ}
    (h : Fin (m + 1) → Fin (m + 1) → M) :
    ∏ i : Fin (m + 1), ∏ j ∈ Finset.Ioi i, h i j =
      (∏ i : Fin m, ∏ j ∈ Finset.Ioi i, h i.castSucc j.castSucc) *
        ∏ i : Fin m, h i.castSucc (Fin.last m) := by
  have hl : ∀ j : Fin (m + 1), ¬ Fin.last m < j := fun j => not_lt.mpr (Fin.le_last j)
  simp only [← Finset.filter_lt_eq_Ioi, Finset.prod_filter, Fin.prod_univ_castSucc,
    Fin.castSucc_lt_castSucc_iff, Fin.castSucc_lt_last, hl, ite_true, ite_false,
    Finset.prod_const_one, mul_one, Finset.prod_mul_distrib]

/-- Both sides vanish when two column parameters agree. -/
private theorem lhs_eq_zero_of_eq {R : Type*} [CommRing R] (q qinv : R) {m : ℕ}
    (x y : Fin (m + 1) → R) (j : Fin m) (h : y j.castSucc = y (Fin.last m)) :
    lhs q qinv x y = 0 := by
  rw [lhs]
  refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ j.castSucc)
    (Finset.prod_eq_zero (i := Fin.last m) (by simp [Fin.castSucc_lt_last]) ?_))
  simp [h]

private theorem rhs_eq_zero_of_eq {R : Type*} [CommRing R] (q qinv : R) {m : ℕ}
    (x y : Fin (m + 1) → R) (j : Fin m) (h : y j.castSucc = y (Fin.last m)) :
    rhs q qinv x y = 0 := by
  rw [rhs]
  refine mul_eq_zero_of_right _ (det_zero_of_column_eq (Fin.castSucc_ne_last j) fun k => ?_)
  simp only [ikMatrix, Matrix.of_apply]
  rw [prod_erase_castSucc, prod_erase_last, ← Finset.prod_erase_mul _ _ (Finset.mem_univ j)]
  simp only [h]

private theorem det_ikMatrix_corner {R : Type*} [CommRing R] (q qinv : R) {m : ℕ}
    (x : Fin (m + 1) → R) (y : Fin m → R) (Y : R) (h0 : q * x (Fin.last m) - qinv * Y = 0) :
    (ikMatrix q qinv x (Fin.snoc y Y : Fin (m + 1) → R)).det =
      (∏ k : Fin m, ((q * x (Fin.last m) - qinv * y k) * (q * y k - qinv * x (Fin.last m)))) *
        ((∏ i : Fin m, ((q * x i.castSucc - qinv * Y) * (q * Y - qinv * x i.castSucc))) *
          (ikMatrix q qinv (fun i => x i.castSucc) y).det) := by
  rw [det_succ_row _ (Fin.last m), Fintype.sum_eq_single (Fin.last m)]
  · rw [Fin.succAbove_last, Fin.val_last, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
    congr 1
    · simp only [ikMatrix, Matrix.of_apply]
      rw [prod_erase_last]
      simp only [Fin.snoc_castSucc]
    · rw [← det_mul_column]
      congr 1
      ext i j
      simp only [ikMatrix, Matrix.submatrix_apply, Matrix.of_apply]
      rw [prod_erase_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
      ring
  · intro j hj
    have : ikMatrix q qinv x (Fin.snoc y Y : Fin (m + 1) → R) (Fin.last m) j = 0 := by
      simp only [ikMatrix, Matrix.of_apply]
      refine Finset.prod_eq_zero (i := Fin.last m) (by simp [Ne.symm hj]) ?_
      simp only [Fin.snoc_last, h0, zero_mul]
    rw [this, mul_zero, zero_mul]

/-- The formula at the corner point `y_{m+1} = q ^ 2 x_{m+1}`, given it in size `m`. -/
private theorem lhs_eq_rhs_corner {R : Type*} [CommRing R] (q qinv : R) (hq : q * qinv = 1) {m : ℕ}
    (x : Fin (m + 1) → R) (y : Fin m → R)
    (IH : lhs q qinv (fun i => x i.castSucc) y = rhs q qinv (fun i => x i.castSucc) y) :
    lhs q qinv x (Fin.snoc y (q ^ 2 * x (Fin.last m)) : Fin (m + 1) → R) =
      rhs q qinv x (Fin.snoc y (q ^ 2 * x (Fin.last m)) : Fin (m + 1) → R) := by
  have h0 : q * x (Fin.last m) - qinv * (q ^ 2 * x (Fin.last m)) = 0 := by
    linear_combination (-(q * x (Fin.last m))) * hq
  have key : (∏ j : Fin m, (q * y j - qinv * x (Fin.last m))) *
      (∏ i : Fin m, (q * (q ^ 2 * x (Fin.last m)) - qinv * x i.castSucc)) *
      (∏ i : Fin m, ((x i.castSucc - x (Fin.last m)) * (q ^ 2 * x (Fin.last m) - y i))) =
      (∏ k : Fin m, ((q * x (Fin.last m) - qinv * y k) * (q * y k - qinv * x (Fin.last m)))) *
      ∏ i : Fin m, ((q * x i.castSucc - qinv * (q ^ 2 * x (Fin.last m))) *
        (q * (q ^ 2 * x (Fin.last m)) - qinv * x i.castSucc)) := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    linear_combination ((q * y i - qinv * x (Fin.last m)) *
      (q * (q ^ 2 * x (Fin.last m)) - qinv * x i.castSucc) *
      (y i * (x i.castSucc - x (Fin.last m)) +
        (q * x (Fin.last m) - qinv * y i) * q * x (Fin.last m))) * hq
  unfold lhs rhs at IH ⊢
  rw [partitionFn_snoc_corner q qinv hq, prod_Ioi_snoc, det_ikMatrix_corner q qinv x y _ h0,
    Fin.prod_univ_castSucc (f := x)]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]
  linear_combination ((q ^ 2 - qinv ^ 2) * x (Fin.last m) *
      (∏ j : Fin m, (q * y j - qinv * x (Fin.last m))) *
      (∏ i : Fin m, (q * (q ^ 2 * x (Fin.last m)) - qinv * x i.castSucc)) *
      (∏ i : Fin m, ((x i.castSucc - x (Fin.last m)) * (q ^ 2 * x (Fin.last m) - y i)))) * IH +
    ((q ^ 2 - qinv ^ 2) ^ (m + 1) * x (Fin.last m) * (∏ i : Fin m, x i.castSucc) *
      (ikMatrix q qinv (fun i => x i.castSucc) y).det) * key

private theorem natDegree_factor_le {K : Type*} [Field K] (q qinv a : K) (p : K[X]) {e : ℕ}
    (hp : p.natDegree ≤ e) :
    ((C q * C a - C qinv * p) * (C q * p - C qinv * C a)).natDegree ≤ 2 * e := by
  have h1 : (C q * C a - C qinv * p).natDegree ≤ e := by
    refine (natDegree_sub_le_of_le (m := 0) (n := e) ?_ ?_).trans (by omega)
    · rw [← C_mul, natDegree_C]
    · exact (natDegree_C_mul_le _ _).trans hp
  have h2 : (C q * p - C qinv * C a).natDegree ≤ e := by
    refine (natDegree_sub_le_of_le (m := e) (n := 0) ?_ ?_).trans (by omega)
    · exact (natDegree_C_mul_le _ _).trans hp
    · rw [← C_mul, natDegree_C]
  exact (natDegree_mul_le_of_le h1 h2).trans (by omega)

/-- Both sides have degree at most `2m` in the last column parameter. -/
private theorem natDegree_lhs_sub_rhs_le {K : Type*} [Field K] (q qinv : K) {m : ℕ}
    (x : Fin (m + 1) → K) (y : Fin m → K) :
    (lhs (C q) (C qinv) (fun i => C (x i)) (Fin.snoc (fun j => C (y j)) X : Fin (m + 1) → K[X]) -
      rhs (C q) (C qinv) (fun i => C (x i))
        (Fin.snoc (fun j => C (y j)) X : Fin (m + 1) → K[X])).natDegree ≤ 2 * m := by
  have hY : ∀ j : Fin (m + 1),
      ((Fin.snoc (fun j => C (y j)) X : Fin (m + 1) → K[X]) j).natDegree ≤
        if j = Fin.last m then 1 else 0 := by
    intro j
    induction j using Fin.lastCases with
    | last => simp
    | cast j => simp [Fin.castSucc_ne_last]
  have hL : (lhs (C q) (C qinv) (fun i => C (x i))
      (Fin.snoc (fun j => C (y j)) X : Fin (m + 1) → K[X])).natDegree ≤ 2 * m := by
    rw [lhs, prod_Ioi_snoc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
    refine (natDegree_mul_le_of_le (natDegree_partitionFn_snoc_X q qinv x y)
      (natDegree_mul_le_of_le (m := 0) (n := m) ?_ ?_)).trans (by omega)
    · refine (natDegree_prod_le _ _).trans ?_
      refine (Finset.sum_le_sum fun i _ => natDegree_prod_le _ _).trans ?_
      simp only [← C_sub, ← C_mul, natDegree_C, Finset.sum_const_zero, le_refl]
    · refine (natDegree_prod_le _ _).trans ?_
      refine (Finset.sum_le_sum (g := fun _ => 1) fun i _ => ?_).trans (by simp)
      rw [← C_sub]
      exact (natDegree_C_mul_le _ _).trans (natDegree_X_sub_C_le _)
  have hent : ∀ i j, ((ikMatrix (C q) (C qinv) (fun i => C (x i))
      (Fin.snoc (fun j => C (y j)) X : Fin (m + 1) → K[X])) i j).natDegree ≤
        2 * (if j = Fin.last m then 0 else 1) := by
    intro i j
    simp only [ikMatrix, Matrix.of_apply]
    refine (natDegree_prod_le _ _).trans ?_
    refine (Finset.sum_le_sum (g := fun k => 2 * (if k = Fin.last m then 1 else 0))
      fun k _ => natDegree_factor_le _ _ _ _ (hY k)).trans ?_
    rw [← Finset.mul_sum]
    by_cases hj : j = Fin.last m
    · subst hj
      simp
    · simp [hj, Ne.symm hj]
  have hdet : (ikMatrix (C q) (C qinv) (fun i => C (x i))
      (Fin.snoc (fun j => C (y j)) X : Fin (m + 1) → K[X])).det.natDegree ≤ 2 * m := by
    rw [det_apply']
    refine natDegree_sum_le_of_forall_le _ _ fun σ _ => ?_
    refine (natDegree_mul_le_of_le (m := 0) (n := 2 * m) (by simp) ?_).trans (by omega)
    refine (natDegree_prod_le _ _).trans ?_
    refine (Finset.sum_le_sum (g := fun i : Fin (m + 1) => 2 * (if i = Fin.last m then 0 else 1))
      fun i _ => hent _ _).trans ?_
    simp [Fin.sum_univ_castSucc, Fin.castSucc_ne_last]
    omega
  have hR : (rhs (C q) (C qinv) (fun i => C (x i))
      (Fin.snoc (fun j => C (y j)) X : Fin (m + 1) → K[X])).natDegree ≤ 2 * m := by
    have h1 : ((C q ^ 2 - C qinv ^ 2) ^ (m + 1) * ∏ i, C (x i) : K[X]) =
        C ((q ^ 2 - qinv ^ 2) ^ (m + 1) * ∏ i, x i) := by
      simp [map_prod]
    rw [rhs, h1]
    exact (natDegree_C_mul_le _ _).trans hdet
  exact (natDegree_sub_le _ _).trans (max_le hL hR)

/-- The formula for generic parameters, given it in size `m`. -/
private theorem lhs_eq_rhs_generic {K : Type*} [Field K] (q qinv : K) (hq : q * qinv = 1)
    {m : ℕ} (IH : ∀ x y : Fin m → K, lhs q qinv x y = rhs q qinv x y)
    (x : Fin (m + 1) → K) (y : Fin m → K) (hx : Function.Injective fun k => q ^ 2 * x k)
    (hy : Function.Injective y) (hxy : ∀ k j, q ^ 2 * x k ≠ y j) (Y : K) :
    lhs q qinv x (Fin.snoc y Y : Fin (m + 1) → K) =
      rhs q qinv x (Fin.snoc y Y : Fin (m + 1) → K) := by
  have hev : ∀ t : K, (lhs (C q) (C qinv) (fun i => C (x i))
      (Fin.snoc (fun j => C (y j)) X : Fin (m + 1) → K[X]) -
      rhs (C q) (C qinv) (fun i => C (x i))
        (Fin.snoc (fun j => C (y j)) X : Fin (m + 1) → K[X])).eval t =
      lhs q qinv x (Fin.snoc y t : Fin (m + 1) → K) -
        rhs q qinv x (Fin.snoc y t : Fin (m + 1) → K) := by
    intro t
    have hs : (fun j => evalRingHom t
        ((Fin.snoc (fun j => C (y j)) X : Fin (m + 1) → K[X]) j)) =
        (Fin.snoc y t : Fin (m + 1) → K) := by
      funext j
      induction j using Fin.lastCases with
      | last => simp
      | cast j => simp
    change evalRingHom t _ = _
    rw [map_sub, map_lhs, map_rhs, hs]
    simp only [coe_evalRingHom, eval_C]
  have hF := eq_zero_of_natDegree_lt_card_of_eval_eq_zero _
    (Function.Injective.sumElim hy hx fun a b => (hxy b a).symm) (fun r => ?_)
    ((natDegree_lhs_sub_rhs_le q qinv x y).trans_lt (by simp; omega))
  · have := hev Y
    rw [hF, eval_zero] at this
    exact (sub_eq_zero.mp this.symm)
  rcases r with j | k
  · rw [Sum.elim_inl, hev, lhs_eq_zero_of_eq q qinv x _ j (by simp),
      rhs_eq_zero_of_eq q qinv x _ j (by simp), sub_zero]
  · rw [Sum.elim_inr, hev, sub_eq_zero]
    by_cases hk : k = Fin.last m
    · subst hk
      exact lhs_eq_rhs_corner q qinv hq x y (IH _ _)
    · have hc := lhs_eq_rhs_corner q qinv hq (fun i => x (Equiv.swap k (Fin.last m) i)) y
        (IH _ _)
      beta_reduce at hc
      rw [lhs_perm q qinv hq, rhs_perm, Equiv.swap_apply_right, Equiv.Perm.sign_swap hk] at hc
      simpa using hc

private theorem partitionFn_zero {R : Type*} [CommRing R] (q qinv : R) (x y : Fin 0 → R) :
    partitionFn q qinv x y = 1 := by
  have hA : IsAlternatingSignMatrix (0 : Matrix (Fin 0) (Fin 0) ℤ) :=
    ⟨fun i => i.elim0, fun i => i.elim0, fun j => j.elim0, fun i => i.elim0, fun j => j.elim0⟩
  have hcard : Fintype.card (ASMatrix 0) = 1 :=
    Fintype.card_eq_one_iff.mpr ⟨⟨0, hA⟩, fun A => Subtype.ext (funext fun i => i.elim0)⟩
  simp [partitionFn, hcard]

/-- Polynomials in the row and column parameters of size `m + 1`. -/
private abbrev PolyRing (K : Type u) [CommRing K] (m : ℕ) : Type u :=
  MvPolynomial (Fin (m + 1) ⊕ Fin (m + 1)) K

/-- Rational functions in the row and column parameters of size `m + 1`. -/
private abbrev FracField (K : Type u) [CommRing K] (m : ℕ) : Type u :=
  FractionRing (PolyRing K m)

private theorem lhs_eq_rhs : ∀ (n : ℕ) {K : Type u} [CommRing K] [IsDomain K] (q qinv : K),
    q * qinv = 1 → ∀ x y : Fin n → K, lhs q qinv x y = rhs q qinv x y := by
  intro n
  induction n with
  | zero =>
    intro K _ _ q qinv _ x y
    simp [lhs, rhs, partitionFn_zero]
  | succ m ih =>
    intro K _ _ q qinv hq x y
    have hq0 : q ≠ 0 := left_ne_zero_of_mul_eq_one hq
    have hC : (MvPolynomial.C (q ^ 2) : PolyRing K m) ≠ 0 := fun h =>
      pow_ne_zero 2 hq0 (MvPolynomial.C_injective _ _ (h.trans (map_zero _).symm))
    have hinj := IsFractionRing.injective (PolyRing K m) (FracField K m)
    have hqL : algebraMap (PolyRing K m) (FracField K m) (MvPolynomial.C q) *
        algebraMap (PolyRing K m) (FracField K m) (MvPolynomial.C qinv) = 1 := by
      rw [← map_mul, ← map_mul, hq, map_one, map_one]
    have hgen := lhs_eq_rhs_generic _ _ hqL (ih _ _ hqL)
      (fun i => algebraMap (PolyRing K m) (FracField K m) (MvPolynomial.X (Sum.inl i)))
      (fun j => algebraMap (PolyRing K m) (FracField K m) (MvPolynomial.X (Sum.inr j.castSucc)))
      (fun a b h => by
        simp only [← map_pow, ← map_mul] at h
        have h' := mul_left_cancel₀ hC (hinj h)
        exact Sum.inl_injective (MvPolynomial.X_injective h'))
      (fun a b h => Fin.castSucc_injective _
        (Sum.inr_injective (MvPolynomial.X_injective (hinj h))))
      (fun k j h => by
        simp only [← map_pow, ← map_mul] at h
        have h' := congrArg (MvPolynomial.eval (Sum.elim (fun _ => (0 : K)) fun _ => 1))
          (hinj h)
        simp at h')
      (algebraMap (PolyRing K m) (FracField K m) (MvPolynomial.X (Sum.inr (Fin.last m))))
    have hsn : (Fin.snoc (fun j : Fin m => algebraMap (PolyRing K m) (FracField K m)
          (MvPolynomial.X (Sum.inr j.castSucc)))
        (algebraMap (PolyRing K m) (FracField K m) (MvPolynomial.X (Sum.inr (Fin.last m)))) :
          Fin (m + 1) → FracField K m) =
        fun j => algebraMap (PolyRing K m) (FracField K m) (MvPolynomial.X (Sum.inr j)) :=
      Fin.snoc_init_self
        (fun j => algebraMap (PolyRing K m) (FracField K m) (MvPolynomial.X (Sum.inr j)))
    rw [hsn] at hgen
    have hR : lhs (MvPolynomial.C q) (MvPolynomial.C qinv)
        (fun i => (MvPolynomial.X (Sum.inl i) : PolyRing K m))
        (fun j => MvPolynomial.X (Sum.inr j)) =
        rhs (MvPolynomial.C q) (MvPolynomial.C qinv) (fun i => MvPolynomial.X (Sum.inl i))
          (fun j => MvPolynomial.X (Sum.inr j)) := by
      apply hinj
      rw [map_lhs, map_rhs]
      exact hgen
    have := congrArg (MvPolynomial.eval (Sum.elim x y)) hR
    rw [map_lhs, map_rhs] at this
    simpa using this

end IzerginKorepin

/-- **Izergin–Korepin determinant formula.** For an integral domain $K$, elements
$q, \bar q \in K$ with $q \bar q = 1$ and row and column parameters $x, y \in K^n$,
$$Z_n(q, \bar q; x; y) \prod_{i < j} (x_i - x_j)(y_j - y_i)
  = (q^2 - \bar q^2)^n \Big(\prod_i x_i\Big) \det M,$$
where $Z_n$ is `partitionFn` and $M$ is the $n \times n$ matrix with entries
$M_{ij} = \prod_{k \ne j} (q x_i - \bar q y_k)(q y_k - \bar q x_i)$.

Source: A. G. Izergin, *Partition function of the six-vertex model in a finite volume*, Sov.
Phys. Dokl. 32 (1987), 878–879; V. E. Korepin, *Calculation of norms of Bethe wave functions*,
Comm. Math. Phys. 86 (1982), 391–418. -/
theorem partitionFn_mul_vandermonde {K : Type*} [CommRing K] [IsDomain K] (q qinv : K)
    (hq : q * qinv = 1) {n : ℕ} (x y : Fin n → K) :
    partitionFn q qinv x y *
        ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, ((x i - x j) * (y j - y i)) =
      (q ^ 2 - qinv ^ 2) ^ n * (∏ i, x i) *
        (Matrix.of fun i j : Fin n =>
          ∏ k ∈ Finset.univ.erase j, ((q * x i - qinv * y k) * (q * y k - qinv * x i))).det :=
  IzerginKorepin.lhs_eq_rhs n q qinv hq x y

end MathlibExt.Combinatorics.AlternatingSignMatrix
