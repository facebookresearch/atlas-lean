/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic

/-! # The rank profile of a specialized Jacobi–Trudi matrix

At a parameter $t$, the content diagonal numbered $-t$ counts the independent directions
lost by specialization. The proof compares lower bounds on nullity with the total degree
of the polynomial determinant, without constructing its Smith normal form.
-/

public noncomputable section
namespace Matrix.JacobiTrudi
open Polynomial Finset Module
open scoped Polynomial BigOperators Matrix

/-- **Jacobi–Trudi matrix with a polynomial number of ones.** For row lengths $\lambda_i$,
entry $(i,j)$ is zero if $k=\lambda_i+j-i<0$, and otherwise is the rising product
$X(X+1)\cdots(X+k-1)/k!$. In particular the entry for $k=0$ is one.

Source: R. P. Stanley, *The Smith normal form of a specialized Jacobi-Trudi matrix*,
European Journal of Combinatorics 62 (2017), 178–182,
[DOI](https://doi.org/10.1016/j.ejc.2016.12.008), read in
[arXiv:1508.04746v2](https://arxiv.org/pdf/1508.04746v2), pp. 1–2, (1.1). -/
@[expose] def specialization {n : ℕ} (lam : Fin n → ℕ) : Matrix (Fin n) (Fin n) ℚ[X] :=
  of fun i j ↦ if i.val ≤ lam i + j.val then
    let k := lam i + j.val - i.val
    C (k.factorial : ℚ)⁻¹ * ascPochhammer ℚ k else 0

private abbrev ev {n} (A : Matrix (Fin n) (Fin n) ℚ[X]) (t : ℚ) := A.map (evalRingHom t)

private abbrev Boxes {n} (lam : Fin n → ℕ) := (i : Fin n) × Fin (lam i)

private abbrev root {n} {lam : Fin n → ℕ} (b : Boxes lam) : ℚ := (b.1.val : ℚ) - b.2.val

private abbrev countBox {n} (lam : Fin n → ℕ) (t : ℚ) := Fintype.card {b : Boxes lam // root b = t}

private abbrev kidx {n} (lam : Fin n → ℕ) (i j : Fin n) := lam i + j.val - i.val

private def top {n} (lam : Fin n → ℕ) : Matrix (Fin n) (Fin n) ℚ := of fun i j ↦
  if i.val ≤ lam i + j.val then ((kidx lam i j).factorial : ℚ)⁻¹ else 0

private lemma deg_le {n} (lam : Fin n → ℕ) (i j) :
    ((specialization lam) i j).natDegree ≤ kidx lam i j := by
  simp only [specialization, of_apply]; split_ifs
  · exact (natDegree_C_mul_le ..).trans (ascPochhammer_natDegree ℚ _).le
  · simp

private lemma coeff_entry {n} (lam : Fin n → ℕ) (i j) :
    ((specialization lam) i j).coeff (kidx lam i j) = top lam i j := by
  simp only [specialization, top, of_apply]; split_ifs with h
  · rw [coeff_C_mul]; have H := monic_ascPochhammer ℚ (kidx lam i j)
    have val : (ascPochhammer ℚ (kidx lam i j)).coeff (kidx lam i j) = 1 := by
      have e := H.coeff_natDegree; rwa [ascPochhammer_natDegree] at e
    rw [val, mul_one]
  · simp

-- For nonzero permutation terms the offsets cancel in the sum of their degrees.

private lemma sum_kidx {n} (lam : Fin n → ℕ) (σ : Equiv.Perm (Fin n))
    (h : ∀ i, (σ i).val ≤ lam (σ i) + i.val) : ∑ i, kidx lam (σ i) i = ∑ i, lam i := by
  have e : (∑ i, kidx lam (σ i) i) + (∑ i, (σ i).val) = (∑ i, lam (σ i)) + (∑ i : Fin n,
    i.val) := by
    rw [← sum_add_distrib, ← sum_add_distrib]; apply sum_congr rfl; intro i _
    exact Nat.sub_add_cancel (h i)
  rw [Equiv.sum_comp σ Fin.val, Equiv.sum_comp σ lam] at e; omega

private lemma coeff_prod_top {ι} (S : Finset ι) (f : ι → ℚ[X]) (d : ι → ℕ)
    (h : ∀ i, (f i).natDegree ≤ d i) : (∏ i ∈ S, f i).coeff (∑ i ∈ S, d i) = ∏ i ∈ S,
      (f i).coeff (d i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih =>
    rw [prod_insert hi, sum_insert hi, prod_insert hi, coeff_mul_add_eq_of_natDegree_le (h i)
      ((natDegree_prod_le S f).trans (sum_le_sum fun j _ ↦ h j)), ih]

private lemma det_degree_data {n} (lam : Fin n → ℕ) :
    (specialization lam).det.natDegree ≤ ∑ i, lam i := by
  rw [det_apply']; apply natDegree_sum_le_of_forall_le; intro σ _
  by_cases h : ∀ i, (σ i).val ≤ lam (σ i) + i.val
  · have E := (natDegree_prod_le univ (fun i ↦ specialization lam (σ i) i)).trans
      (sum_le_sum fun i _ ↦ deg_le lam (σ i) i)
    rw [sum_kidx lam σ h] at E
    rw [← map_intCast (C : ℚ →+* ℚ[X]) (σ.sign : ℤ)]
    exact (natDegree_C_mul_le _ _).trans E
  · push Not at h; obtain ⟨i, h⟩ := h
    have zero : (∏ j, specialization lam (σ j) j) = 0 := prod_eq_zero (mem_univ i) (by simp
      [specialization, h.not_ge])
    simp [zero]

private lemma det_coeff {n} (lam : Fin n → ℕ) :
    (specialization lam).det.coeff (∑ i, lam i) = (top lam).det := by
  rw [det_apply', det_apply', finsetSum_coeff]; apply sum_congr rfl; intro σ _
  rw [← map_intCast (C : ℚ →+* ℚ[X]) (σ.sign : ℤ), coeff_C_mul]; congr 1
  by_cases h : ∀ i, (σ i).val ≤ lam (σ i) + i.val
  · rw [← sum_kidx lam σ h, coeff_prod_top univ _ _ (fun i ↦ deg_le lam (σ i) i)]
    simp only [coeff_entry]
  · push Not at h; obtain ⟨i, h⟩ := h
    rw [prod_eq_zero (f := fun j ↦ specialization lam (σ j) j) (mem_univ i)
      (show specialization lam (σ i) i = 0 by simp [specialization, h.not_ge]),
      prod_eq_zero (f := fun j ↦ top lam (σ j) j) (mem_univ i) (show top lam (σ i) i = 0 by simp
        [top, h.not_ge]), coeff_zero]

-- Scaling by the factorials of the shifted row lengths and reversing columns gives
-- a falling-factorial Vandermonde, including the zero entries above the degree.

private lemma top_ne {n} (lam : Fin n → ℕ) (anti : Antitone lam) : (top lam).det ≠ 0 := by
  let u (i : Fin n) := lam i + i.rev.val
  let x (i : Fin n) : ℚ := u i
  let D := diagonal (fun i : Fin n ↦ ((u i).factorial : ℚ))
  let V := of fun i j : Fin n ↦ (descPochhammer ℚ j.val).eval (x i)
  have val (i j : Fin n) : (D * top lam) i j = (descPochhammer ℚ j.rev.val).eval (x i) := by
    rw [diagonal_mul]; change _ * (if _ then _ else _) = _
    rw [show x i = (u i : ℚ) from rfl, descPochhammer_eval_eq_descFactorial]; split_ifs with le
    · have revI := i.isLt; have revJ := j.isLt
      have eq : u i - j.rev.val = kidx lam i j := by simp [u, kidx, Fin.val_rev]; omega
      have h : j.rev.val ≤ u i := by
        change _ ≤ lam i + (n - (i.val + 1))
        simp only [Fin.val_rev]; omega
      have fact := Nat.factorial_mul_descFactorial h
      rw [eq] at fact
      field_simp; exact_mod_cast (by simpa [Nat.mul_comm] using fact.symm)
    · have lt : u i < j.rev.val := by change lam i + (n - (i.val + 1)) < n - (j.val + 1); omega
      rw [Nat.descFactorial_eq_zero_iff_lt.mpr lt]; simp
  have inj : Function.Injective x := by
    apply StrictAnti.injective; intro i j h
    have lt : j.rev.val < i.rev.val := Fin.rev_lt_rev.mpr h
    have le := anti h.le; change (u j : ℚ) < u i; exact_mod_cast Nat.add_lt_add_of_le_of_lt le lt
  have vn : V.det ≠ 0 := by
    change (of (fun i j : Fin n ↦ ((descPochhammer ℚ j.val).eval (x i)))).det ≠ 0
    rw [← det_eval_matrixOfPolynomials_eq_det_vandermonde x _ (fun i ↦
      descPochhammer_natDegree ℚ _) (fun i ↦ monic_descPochhammer ℚ _)]
    exact det_vandermonde_ne_zero_iff.mpr inj
  have M : (D * top lam).submatrix id Fin.revPerm = V := by
    ext i j; change (D * top lam) i j.rev = _; rw [val, Fin.rev_rev]; rfl
  intro z; apply vn; rw [← M, det_permute', det_mul, z, mul_zero, mul_zero]

private lemma det_ne {n} (lam : Fin n → ℕ) (anti : Antitone lam) : (specialization lam).det ≠ 0 :=
  by
  intro z; apply top_ne lam anti; rw [← det_coeff, z, coeff_zero]

-- A constant rank normal form over the specialization field gives one factor of
-- X-t from each vanishing column. No Smith form over the polynomial ring is needed.

private lemma defect_le_mult {n} (A : Matrix (Fin n) (Fin n) ℚ[X]) (t : ℚ) (nz : A.det ≠ 0) :
    n - (ev A t).rank ≤ rootMultiplicity t A.det := by
  classical
  let T := ev A t
  obtain ⟨V, U, e, hV, hU, normal⟩ := T.exists_rank_normal_form
  let D := V.map (C : ℚ →+* ℚ[X]) * A * U.map (C : ℚ →+* ℚ[X])
  let B := D.submatrix e.symm e.symm
  have const_eval (M : Matrix (Fin n) (Fin n) ℚ) : ev (M.map (C : ℚ →+* ℚ[X])) t = M := by
    ext; simp [ev]
  have en : ev D t = (fromBlocks 1 0 0 0).submatrix e e := by
    rw [← normal]; change (evalRingHom t).mapMatrix D = _
    change (evalRingHom t).mapMatrix ((C.mapMatrix V * A) * C.mapMatrix U) = _
    rw [map_mul, map_mul]; change ev (V.map C) t * T * ev (U.map C) t = _
    rw [const_eval, const_eval]
  have right (j) (i : Fin T.rank ⊕ Fin (Fintype.card (Fin n) - T.rank)) : X - C t ∣ B i (.inr j) :=
    by
    apply dvd_iff_isRoot.mpr
    have eq := congrArg (fun M : Matrix (Fin n) (Fin n) ℚ ↦ M (e.symm i) (e.symm (.inr j))) en
    change (B i (.inr j)).eval t = 0; cases i <;> simpa [B, ev, submatrix_apply] using eq
  have dvd : (X - C t) ^ (Fintype.card (Fin n) - T.rank) ∣ B.det := by
    rw [det_apply']; apply dvd_sum; intro σ _; apply dvd_mul_of_dvd_right
    rw [Fintype.prod_sum_type]; apply dvd_mul_of_dvd_right
    have h := prod_dvd_prod_of_dvd (s := univ)
      (fun _ : Fin (Fintype.card (Fin n) - T.rank) ↦ X - C t)
      (fun j ↦ B (σ (.inr j)) (.inr j)) (fun j _ ↦ right j _)
    simpa using h
  have hu : IsUnit (C (V.det * U.det) : ℚ[X]) := ((V.isUnit_iff_isUnit_det.mp hV).mul
    (U.isUnit_iff_isUnit_det.mp hU)).map C
  have eq : B.det = A.det * C (V.det * U.det) := by
    rw [show B.det = D.det from det_submatrix_equiv_self e.symm D]; dsimp [D]
    rw [det_mul, det_mul, map_mul, (C.map_det V), (C.map_det U)]
    simp only [RingHom.mapMatrix_apply]; ring
  rw [eq] at dvd; apply (le_rootMultiplicity_iff nz).2
  simpa only [Fintype.card_fin] using (hu.dvd_mul_right).mp dvd

-- A row meets a given content diagonal at most once. The maps below identify its boxes
-- with the rows they occupy (indices here are zero based).

private lemma neg_card {n} (lam : Fin n → ℕ) (d : ℕ) :
    countBox lam (-(d : ℚ)) = (univ.filter fun i : Fin n ↦ i.val + d < lam i).card := by
  classical
  let S := univ.filter (fun i : Fin n ↦ i.val + d < lam i)
  let e : {b : Boxes lam // root b = -(d : ℚ)} ≃ S := {
    toFun := fun ⟨⟨i, j⟩, h⟩ ↦ ⟨i, by
      change (i.val : ℚ) - j.val = -d at h
      have e : j.val = i.val + d := by
        exact_mod_cast (show (j.val : ℚ) = (i.val : ℚ) + d by linarith)
      simp [S, ← e]⟩
    invFun := fun ⟨i, hi⟩ ↦ ⟨⟨i, ⟨i.val + d, by simpa [S] using hi⟩⟩, by simp [root]⟩
    left_inv := by
      rintro ⟨⟨i, j⟩, h⟩
      apply Subtype.ext; apply congrArg (Sigma.mk i); apply Fin.ext
      change i.val + d = j.val; change (i.val : ℚ) - j.val = -d at h
      exact_mod_cast (show (i.val : ℚ) + d = j.val by linarith)
    right_inv := by rintro ⟨i, hi⟩; rfl }
  exact (Fintype.card_congr e).trans (Fintype.card_coe S)

private lemma pos_card {n} (lam : Fin n → ℕ) (D : ℕ) :
    countBox lam (D : ℚ) = (univ.filter fun i : Fin n ↦ D ≤ i.val ∧ i.val < lam i + D).card := by
  classical
  let S := univ.filter (fun i : Fin n ↦ D ≤ i.val ∧ i.val < lam i + D)
  have nat_eq {i j : ℕ} (h : (i : ℚ) - j = D) : i = j + D := by
    exact_mod_cast (by linarith : (i : ℚ) = j + D)
  let e : {b : Boxes lam // root b = (D : ℚ)} ≃ S := {
    toFun := fun ⟨⟨i, j⟩, h⟩ ↦ ⟨i, by
      have he : i.val = j.val + D := nat_eq h
      have hj := j.isLt; simp only [S, mem_filter, mem_univ, true_and]; omega⟩
    invFun := fun ⟨i, hi⟩ ↦ by
      have hh := (mem_filter.mp hi).2
      refine ⟨⟨i, ⟨i.val - D, by omega⟩⟩, ?_⟩
      change (i.val : ℚ) - ((i.val - D : ℕ) : ℚ) = D
      rw [Nat.cast_sub hh.1]; ring
    left_inv := by
      rintro ⟨⟨i, j⟩, h⟩
      apply Subtype.ext; apply congrArg (Sigma.mk i); apply Fin.ext
      change i.val - D = j.val; have he : i.val = j.val + D := nat_eq h; omega
    right_inv := by rintro ⟨i, hi⟩; rfl }
  exact (Fintype.card_congr e).trans (Fintype.card_coe S)

private lemma negative_bound {n} (lam : Fin n → ℕ) (d : ℕ) :
    countBox lam (-(d : ℚ)) ≤ n - (ev (specialization lam) (-(d : ℚ))).rank := by
  classical
  let S := univ.filter (fun i : Fin n ↦ i.val + d < lam i)
  rw [neg_card]; change S.card ≤ _
  have r := (ev (specialization lam) (-(d : ℚ))).rank_le_card_of_support_subset Sᶜ (by
    intro i hi; by_contra bad; have mem : i ∈ S := by simpa using bad
    have h : i.val + d < lam i := (mem_filter.mp mem).2
    apply hi; funext j; change ((specialization lam i j).eval (-(d : ℚ))) = 0
    have pos : i.val ≤ lam i + j.val := by omega
    simp only [specialization, of_apply, ite_eq_left pos, eval_mul, eval_C]
    rw [ascPochhammer_eval_neg_natCast_of_lt (by omega : d < lam i + j.val - i.val), mul_zero])
  have c : S.card ≤ n := by simpa using S.card_le_univ
  rw [card_compl, Fintype.card_fin] at r; omega

-- For a positive integer parameter d+1, good rows agree with a falling-factorial
-- polynomial of degree d, even where the original index is negative.

private def rowPoly (u d : ℕ) : ℚ[X] := C (d.factorial : ℚ)⁻¹ * (descPochhammer ℚ d).comp (X + C
  (u : ℚ))

private lemma deg_row (u d) : (rowPoly u d).natDegree ≤ d := by
  apply (natDegree_C_mul_le ..).trans
  exact natDegree_comp_le.trans (by rw [descPochhammer_natDegree, natDegree_X_add_C, mul_one])

private lemma row_identity {n} (lam : Fin n → ℕ) (d : ℕ) (i j : Fin n)
    (good : i.val < lam i + (d + 1)) : ev (specialization lam) ((d + 1 : ℕ) : ℚ) i j =
      (rowPoly (lam i + d - i.val) d).eval (j.val : ℚ) := by
  let u := lam i + d - i.val
  have le : i.val ≤ lam i + d := by omega
  have E : (rowPoly u d).eval (j.val : ℚ) =
      (d.factorial : ℚ)⁻¹ * ((j.val + u).descFactorial d : ℕ) := by
    simp only [rowPoly, eval_mul, eval_C, eval_comp, eval_add, eval_X, ← Nat.cast_add,
      descPochhammer_eval_eq_descFactorial]
  rw [E]; simp only [ev, map_apply, specialization, of_apply, coe_evalRingHom]; split_ifs with h
  · let k := kidx lam i j
    have sum : j.val + u = d + k := by dsimp [u, k, kidx]; omega
    rw [eval_mul, eval_C, ← Nat.cast_ascFactorial, Nat.ascFactorial_eq_factorial_mul_choose, sum,
      Nat.descFactorial_eq_factorial_mul_choose, Nat.choose_symm_add (a:=d) (b:=k)]
    push_cast; dsimp [k, kidx]; field_simp
  · have lt : j.val + u < d := by dsimp [u]; omega
    simp [Nat.descFactorial_eq_zero_iff_lt.mpr lt]

-- Good rows are evaluations of low-degree polynomials in the column index. Factor
-- the entire matrix through their monomial coordinates plus one coordinate per other row.

private lemma positive_bound {n} (lam : Fin n → ℕ) (d : ℕ) :
    countBox lam ((d + 1 : ℕ) : ℚ) ≤ n - (ev (specialization lam) ((d + 1 : ℕ) : ℚ)).rank := by
  classical
  rw [pos_card]; let D := d + 1
  let S := univ.filter (fun i : Fin n ↦ i.val < lam i + D)
  let Cc := (univ.filter (fun i : Fin n ↦ D ≤ i.val ∧ i.val < lam i + D))
  change Cc.card ≤ _; by_cases small : n < D
  · have emp : Cc = ∅ := by apply eq_empty_iff_forall_notMem.mpr; intro i h; have :=
      (mem_filter.mp h).2.1; have := i.isLt; omega
    simp [emp]
  have le : D ≤ n := by omega
  let I := Fin D ⊕ ↥Sᶜ
  let A := ev (specialization lam) ((d + 1 : ℕ) : ℚ)
  let p (i : Fin n) := rowPoly (lam i + d - i.val) d
  let U : Matrix (Fin n) I ℚ := of fun i ↦ Sum.elim (fun k ↦ if i ∈ S then
    (p i).coeff k.val else 0) (fun v ↦ if i = v.val then 1 else 0)
  let V : Matrix I (Fin n) ℚ := of (Sum.elim (fun k j ↦ (j.val : ℚ) ^ k.val) (fun v j ↦ A v.val j))
  have fact : A = U * V := by
    ext i j; rw [Matrix.mul_apply, Fintype.sum_sum_type]; by_cases h : i ∈ S
    · have z : (∑ v : ↥Sᶜ, U i (.inr v) * V (.inr v) j) = 0 := by
        apply sum_eq_zero; intro v _; have ne : i ≠ v.val := fun e ↦ (mem_compl.mp v.property)
          (e ▸ h)
        simp [U, ne]
      rw [z, add_zero]; simp only [U, V, of_apply, Sum.elim_inl, ite_eq_left h]
      rw [Fin.sum_univ_eq_sum_range (fun k ↦ (p i).coeff k * (j.val : ℚ) ^ k)]
      exact (row_identity lam d i j (mem_filter.mp h).2).trans (eval_eq_sum_range'
        (Nat.lt_succ_of_le (deg_row ..)) _)
    · have mem : i ∈ Sᶜ := mem_compl.mpr h
      simp only [U, V, of_apply, Sum.elim_inl, Sum.elim_inr, ite_eq_right h, zero_mul,
        sum_const_zero, zero_add, ite_mul, one_mul]
      rw [sum_eq_single (⟨i, mem⟩ : ↥Sᶜ)]
      · simp
      · intro v _ ne; rw [ite_eq_right (fun e ↦ ne (Subtype.ext e.symm))]
      · simp
  have bound : A.rank ≤ D + (n - S.card) := by
    rw [fact]; exact (rank_mul_le_left _ _).trans (by simpa [I] using U.rank_le_card_width)
  let F := univ.filter (fun i : Fin n ↦ i.val < D)
  have cardF : F.card = D := by
    let e : Fin D ≃ F := {
      toFun := fun i ↦ ⟨i.castLE le, mem_filter.mpr ⟨mem_univ _, i.isLt⟩⟩
      invFun := fun v ↦ ⟨v.val.val, (mem_filter.mp v.property).2⟩
      left_inv := fun i ↦ rfl
      right_inv := fun v ↦ Subtype.ext rfl}
    simpa using (Fintype.card_congr e).symm
  have union : F ∪ Cc = S := by ext i; simp [F, Cc, S]; omega
  have disj : Disjoint F Cc := by
    apply Finset.disjoint_left.mpr; intro i h k
    exact (not_lt.mpr (mem_filter.mp k).2.1) (mem_filter.mp h).2
  have eq := card_union_of_disjoint disj; rw [union, cardF] at eq
  have sn : S.card ≤ n := by simpa using S.card_le_univ
  change Cc.card ≤ n - A.rank; omega

private lemma boxes_le {n} (lam : Fin n → ℕ) (t : ℚ) :
    countBox lam t ≤ n - (ev (specialization lam) t).rank := by
  classical
  by_cases empty : IsEmpty {b : Boxes lam // root b = t}
  · have := empty; simp [countBox]
  obtain ⟨⟨i, j⟩, eq⟩ := (not_isEmpty_iff.mp empty).some
  change (i.val : ℚ) - j.val = t at eq
  by_cases le : i.val ≤ j.val
  · have e : t = -((j.val - i.val : ℕ) : ℚ) := by rw [Nat.cast_sub le, ← eq]; ring
    rw [e]; exact negative_bound ..
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt (Nat.lt_of_not_ge le)
    have e : t = ((d + 1 : ℕ) : ℚ) := by rw [← eq, hd]; push_cast; ring
    rw [e]; exact positive_bound ..

/-- **Nullity and root multiplicity from a content diagonal.** For weakly decreasing row
lengths $\lambda_0,\ldots,\lambda_{n-1}$, specialize the Jacobi–Trudi matrix $J$ at a
rational $t$. The nullity $n-\operatorname{rank}J(t)$ and the multiplicity of $t$ in
$\det J(X)$ both equal the number of boxes $(i,j)$ with $j-i=-t$. The indices start at
zero, and rows of length zero may be included. A missing content gives a nonsingular matrix.

Source: R. P. Stanley, *The Smith normal form of a specialized Jacobi-Trudi matrix*,
European Journal of Combinatorics 62 (2017), 178–182,
[DOI](https://doi.org/10.1016/j.ejc.2016.12.008), read in
[arXiv:1508.04746v2](https://arxiv.org/pdf/1508.04746v2), p. 2, (1.1)–(1.2), Theorem 1.1
and Example 1.2. The rank profile is derived here as a consequence of the diagonal-hook factors
in the theorem. The size-zero case is proved here with the empty determinant convention. -/
theorem nullity_and_multiplicity {n} (lam : Fin n → ℕ) (anti : Antitone lam) (t : ℚ) :
    let J := specialization lam
    let b := Fintype.card {u : (i : Fin n) × Fin (lam i) // (u.1.val : ℚ) - u.2.val = t}
    n - (J.map (evalRingHom t)).rank = b ∧ rootMultiplicity t J.det = b := by
  classical
  let J := specialization lam; let B : Multiset ℚ := (univ : Finset (Boxes lam)).val.map root
  have count (x : ℚ) : B.count x = countBox lam x := by
    rw [Multiset.count_map]; change (univ.filter (fun b : Boxes lam ↦ x = root b)).card = _
    simp [countBox, Fintype.card_subtype, eq_comm]
  have le (x : ℚ) := (boxes_le lam x).trans (defect_le_mult J x (det_ne lam anti))
  -- Each box accounts for one rational root with multiplicity. Their number is
  -- already the degree bound, so there are neither spare roots nor spare multiplicities.
  have incl : B ≤ J.det.roots := by
    apply Multiset.le_iff_count.mpr; intro x; rw [count, count_roots]; exact le x
  have card : B.card = ∑ i, lam i := by simp [B, Fintype.card_sigma]
  have eq := Multiset.eq_of_le_of_card_le incl (J.det.card_roots'.trans
    ((det_degree_data lam).trans card.ge))
  have exactMult : rootMultiplicity t J.det = countBox lam t := by rw [← count_roots, ← eq, count]
  exact ⟨le_antisymm ((defect_le_mult J t (det_ne lam anti)).trans exactMult.le) (boxes_le lam t),
    exactMult⟩

end Matrix.JacobiTrudi
