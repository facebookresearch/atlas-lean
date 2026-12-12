/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.LinearAlgebra.Matrix.Notation
import MathlibExt.LinearAlgebra.Matrix.MMatrix
import Mathlib.Data.Fintype.EquivFin

/-!
# Factor width two and the signed comparison matrix

A positive semidefinite real Z-matrix has a strictly positive vector which it maps to a
nonnegative vector, even if it is singular or reducible. Scaling by this vector reduces the
construction of a width-two factorization to assigning diagonal mass to the incident edges.
-/

namespace Matrix

/-- **Signed comparison matrix.** Keep the diagonal and negate the absolute off-diagonal entries.

Source: E. G. Boman, D. Chen, O. Parekh and S. Toledo, *On factor width and symmetric H-matrices*,
Linear Algebra Appl. 405 (2005), 239–248,
[Definition 6, p. 242](https://www.cs.tau.ac.il//research/doron.chen/Pubs/factorwidth.pdf#page=4).
The source uses an absolute diagonal and imposes a separate nonnegative-diagonal condition.
The version keeping the original diagonal is used here. -/
@[expose] public def signedComparison {ι : Type*} [DecidableEq ι] (A : Matrix ι ι ℝ) :
    Matrix ι ι ℝ :=
  of fun i j ↦ if i = j then A i i else -|A i j|

namespace FactorWidth

-- Eliminate a positive pivot by a rectangular congruence. An isolated pivot, including a zero
-- diagonal, is not divided by: give its coordinate value one and recurse on the remaining block.
private lemma scale_fin (n : ℕ) (C : Matrix (Fin n) (Fin n) ℝ) (p : C.PosSemidef)
    (z : C.IsZMatrix) : ∃ x : Fin n → ℝ, (∀ i, 0 < x i) ∧ ∀ i, 0 ≤ (C *ᵥ x) i := by
  induction n with
  | zero => exact ⟨0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
  | succ n ih =>
    let d := C 0 0
    let b (i : Fin n) := C 0 i.succ
    let R := C.submatrix Fin.succ Fin.succ
    have hz (i) : b i ≤ 0 := z _ _ (Fin.succ_ne_zero i).symm
    have cs (i : Fin n) : C i.succ 0 = b i := p.isHermitian.isSymm.apply 0 i.succ
    have row (t : ℝ) (x : Fin n → ℝ) (i : Fin (n+1)) :
        (C *ᵥ Fin.cons t x) i = C i 0 * t + ∑ j : Fin n, C i j.succ * x j := by
      simp [mulVec, dotProduct, Fin.sum_univ_succ]
    by_cases isolated : ∀ i, b i = 0
    · obtain ⟨x, hx, cx⟩ := ih R (p.submatrix _) (fun i j h ↦ z _ _ (Fin.succ_injective _ |>.ne h))
      refine ⟨Fin.cons 1 x, Fin.forall_fin_succ.mpr ⟨zero_lt_one, hx⟩, ?_⟩
      intro k; refine Fin.cases ?_ (fun i ↦ ?_) k
      · rw [row]; change 0 ≤ d * 1 + ∑ j, b j * x j; simpa [isolated] using p.diag_nonneg (i := 0)
      · rw [row, cs, isolated, zero_mul, zero_add]; exact cx i
    · have hd : 0 < d := by
        refine lt_of_le_of_ne p.diag_nonneg ?_; intro he; apply isolated
        let v : Fin (n + 1) → ℝ := Pi.single 0 1
        have q : star v ⬝ᵥ (C *ᵥ v) = 0 := by simpa [v, mulVec_single_one, col_apply] using he.symm
        intro i; have h := congrFun (p.dotProduct_mulVec_zero_iff.mp q) i.succ
        simpa only [v, mulVec_single_one, col_apply, cs, Pi.zero_apply] using h
      let L : Matrix (Fin (n+1)) (Fin n) ℝ := of fun i j ↦ Fin.cases (-b j / d)
        (fun k ↦ (1 : Matrix (Fin n) (Fin n) ℝ) k j) i
      let S := Lᵀ * C * L
      have sp : S.PosSemidef := by simpa only [conjTranspose_eq_transpose_of_trivial]
                                    using p.conjTranspose_mul_mul_same L
      have col (i j) : (C * L) i j = C i 0 * (-b j / d) + C i j.succ := by
        rw [Matrix.mul_apply, Fin.sum_univ_succ]; simp [L, Matrix.one_apply, mul_ite]
      have top (j) : (C * L) 0 j = 0 := by
        rw [col]; change d * (-b j / d) + b j = 0; field_simp; ring
      have form (i j) : S i j = R i j - b i * b j / d := by
        change (Lᵀ * C * L) i j = _; rw [Matrix.mul_assoc, Matrix.mul_apply, Fin.sum_univ_succ, top]
        simp only [mul_zero, zero_add, transpose_apply]
        change (∑ k : Fin n, (1 : Matrix (Fin n) (Fin n) ℝ) k i * (C * L) k.succ j) = _
        simp only [Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
          Finset.mem_univ, ite_true]; rw [col, cs]; dsimp [R]; ring
      obtain ⟨x, hx, sx⟩ := ih S sp (fun i j h ↦ by
        rw [form]; exact sub_nonpos_of_le (le_trans (z _ _ (Fin.succ_injective _ |>.ne h))
          (div_nonneg (mul_nonneg_of_nonpos_of_nonpos (hz _) (hz _)) hd.le)))
      have pos : 0 < ∑ j, -b j / d * x j := by
        push Not at isolated; obtain ⟨j, hj⟩ := isolated
        exact Finset.sum_pos' (fun i _ ↦ mul_nonneg (div_nonneg (neg_nonneg.mpr (hz _)) hd.le)
          (hx i).le) ⟨j, Finset.mem_univ _,
            mul_pos (div_pos (neg_pos.mpr (lt_of_le_of_ne (hz _) hj)) hd) (hx _)⟩
      refine ⟨L *ᵥ x, ?_, ?_⟩
      · intro k; refine Fin.cases (motive := fun i ↦ 0 < (L *ᵥ x) i) pos (fun i ↦ ?_) k
        change 0 < ((1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ x) i; simpa using hx i
      · intro i; rw [mulVec_mulVec, mulVec, dotProduct]; induction i using Fin.cases with
        | zero => simp [top]
        | succ i =>
          have e (j) : (C * L) i.succ j = S i j := by rw [form, col, cs]; dsimp [R]; ring
          simp_rw [e]; exact sx i

private lemma scale {ι : Type*} [Fintype ι] (C : Matrix ι ι ℝ)
    (p : C.PosSemidef) (z : C.IsZMatrix) : ∃ x : ι → ℝ, (∀ i, 0 < x i) ∧ ∀ i, 0 ≤ (C *ᵥ x) i := by
  classical
  let e := Fintype.equivFin ι
  obtain ⟨x, hx, h⟩ := scale_fin _ (C.submatrix e.symm e.symm) (p.submatrix _) (fun i j n ↦
    z _ _ (e.symm.injective.ne n))
  refine ⟨x ∘ e, fun i ↦ hx _, fun i ↦ ?_⟩
  have eq := e.sum_comp (fun k ↦ C i (e.symm k) * x k)
  simpa [mulVec, dotProduct, submatrix_apply, ← eq] using h (e i)

private lemma quad_sum {ι : Type*} [Fintype ι] (C : Matrix ι ι ℝ) (x : ι → ℝ) :
    x ⬝ᵥ (C *ᵥ x) = ∑ i, ∑ j, C i j * (x i * x j) := by
  simp [mulVec, dotProduct, Finset.mul_sum, mul_left_comm]

-- For a vector with at most two nonzeros, changing the sign on just one coordinate of its
-- absolute value realizes the comparison of its outer product as another outer product.
private lemma atom {ι : Type*} [DecidableEq ι] (v : ι → ℝ)
    (s : Finset ι) (hs : s.card ≤ 2) (hv : ∀ i ∉ s, v i = 0) :
    (signedComparison (vecMulVec v v)).PosSemidef := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · have h : v = 0 := funext fun i ↦ hv i (by simp)
    rw [h]; convert (PosSemidef.zero : (0 : Matrix ι ι ℝ).PosSemidef) using 1
    ext i j; simp [signedComparison, vecMulVec]
  · let w (i) := if i = a then |v i| else -|v i|
    have card : (s.erase a).card ≤ 1 := by rw [Finset.card_erase_of_mem ha]; omega
    have eq : signedComparison (vecMulVec v v) = vecMulVec w (star w) := by
      ext i j; by_cases h : i = j
      · subst j; by_cases hi : i = a <;> simp [signedComparison, vecMulVec_apply, w, hi]
      · by_cases hi : i = a <;> by_cases hj : j = a
        · exact False.elim (h (hi.trans hj.symm))
        · subst i; simp [signedComparison, vecMulVec_apply, w, hj, Ne.symm hj, abs_mul]
        · subst j; simp [signedComparison, vecMulVec_apply, w, hi, abs_mul]
        · by_cases vi : v i = 0
          · simp [signedComparison, vecMulVec_apply, w, h, vi]
          by_cases vj : v j = 0
          · simp [signedComparison, vecMulVec_apply, w, h, vj]
          exfalso; apply h; apply Finset.card_le_one.mp card
          · exact Finset.mem_erase.mpr ⟨hi, by_contra fun hn ↦ vi (hv i hn)⟩
          · exact Finset.mem_erase.mpr ⟨hj, by_contra fun hn ↦ vj (hv j hn)⟩
    rw [eq]; exact posSemidef_vecMulVec_self_star _

-- Absolute values of sums on the off-diagonal are bounded by sums of absolute values.
-- Testing first on |x| handles cancellations between different columns supported on the same pair.
private lemma of_sum {ι β : Type*} [Finite ι] [Fintype β] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (sym : A.IsSymm) (v : β → ι → ℝ)
    (rep : A = ∑ k, vecMulVec (v k) (v k))
    (sparse : ∀ k, ∃ s : Finset ι, s.card ≤ 2 ∧ ∀ i ∉ s, v k i = 0) :
    (signedComparison A).PosSemidef := by
  classical
  let := Fintype.ofFinite ι
  have ap (i j) : A i j = ∑ k, v k i * v k j := by
    rw [rep]; simp [Matrix.sum_apply, vecMulVec_apply]
  apply PosSemidef.of_dotProduct_mulVec_nonneg
  · apply isHermitian_iff_isSymm.mpr; apply IsSymm.ext; intro i j
    by_cases h : i = j <;> simp [signedComparison, h, Ne.symm, sym.apply i j]
  intro x; rw [star_trivial, quad_sum]
  let y (i) := |x i|
  have pos (k) : 0 ≤ ∑ i, ∑ j, signedComparison (vecMulVec (v k) (v k)) i j * (y i * y j) := by
    obtain ⟨s, hs, hv⟩ := sparse k
    simpa only [star_trivial, quad_sum] using (atom (v k) s hs hv).dotProduct_mulVec_nonneg y
  have pair (i j) : (∑ k, signedComparison (vecMulVec (v k) (v k)) i j * (y i * y j)) ≤
      signedComparison A i j * (x i * x j) := by
    by_cases h : i = j
    · subst j; simp [signedComparison, vecMulVec_apply, y, ap, Finset.sum_mul]
    · simp only [signedComparison, of_apply, ite_eq_right h, vecMulVec_apply, ← Finset.sum_mul,
        Finset.sum_neg_distrib, ap]
      change -(∑ k, |v k i * v k j|) * (|x i| * |x j|) ≤ _
      rw [← abs_mul]; have h1 := Finset.abs_sum_le_sum_abs (fun k ↦ v k i * v k j) Finset.univ
      have h2 := le_abs_self (x i * x j)
      nlinarith [mul_le_mul_of_nonneg_right h1 (abs_nonneg (x i * x j)),
        mul_le_mul_of_nonneg_left h2 (abs_nonneg (∑ k, v k i * v k j))]
  have total := Finset.sum_nonneg (s := Finset.univ) (fun k _ ↦ pos k)
  rw [Finset.sum_comm] at total
  simp_rw [Finset.sum_comm (γ := β)] at total
  exact total.trans (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ pair i j)

-- For a diagonally dominant B, split each edge into two ordered copies. The signs of the two
-- coordinates encode the sign of its off-diagonal entry. Singletons supply the diagonal slack.
private lemma edges {ι : Type*} [Fintype ι] [DecidableEq ι] (B : Matrix ι ι ℝ) (sym : B.IsSymm)
    (dd : ∀ i, ∑ j, (if i = j then 0 else |B i j|) ≤ B i i) :
    ∃ v : (ι ⊕ (ι × ι)) → ι → ℝ, B = ∑ k, vecMulVec (v k) (v k) ∧
      ∀ k, ∃ s : Finset ι, s.card ≤ 2 ∧ ∀ i ∉ s, v k i = 0 := by
  classical
  let c (i j) := if i = j then 0 else B i j
  have cs (i j) : c i j = c j i := by by_cases h : i = j <;> simp [c, h, Ne.symm, sym.apply i j]
  let l (i j) := Real.sqrt (|c i j| / 2)
  let r (i j) := if 0 ≤ c i j then l i j else -l i j
  have ll (i j) : l i j * l i j = |c i j| / 2 := Real.mul_self_sqrt (by positivity)
  have rr (i j) : r i j * r i j = |c i j| / 2 := by dsimp [r]; split_ifs <;> simp [ll]
  have lr (i j) : l i j * r i j = c i j / 2 := by
    dsimp [r]; split_ifs with h <;> simp [ll, abs_of_nonneg, abs_of_neg, h, lt_of_not_ge]; ring
  let w (i j : ι) : ι → ℝ := Pi.single i (l i j) + Pi.single j (r i j)
  have eins (i j : ι) : (∑ a, ∑ b, w a b i * w a b j) =
      (if i = j then ∑ b, |c i b| else 0) + c i j := by
    simp only [w, Pi.add_apply, Pi.single_apply, add_mul, mul_add, Finset.sum_add_distrib,
      ite_mul, mul_ite, zero_mul, mul_zero, Finset.sum_ite_irrel, Finset.sum_const_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    by_cases h : i = j
    · subst j; simp [ll, rr, c, lr, mul_comm, cs, ← Finset.sum_div]
    · simp [h, lr, cs j i, mul_comm]
  let slack (i) := B i i - ∑ j, |c i j|
  have sl (i) : 0 ≤ slack i := sub_nonneg.mpr (by simpa [c, apply_ite abs] using dd i)
  let u (i : ι) : ι → ℝ := Pi.single i (Real.sqrt (slack i))
  let v := Sum.elim u (Function.uncurry w)
  refine ⟨v, ?_, ?_⟩
  · ext i j; simp only [Matrix.sum_apply, Fintype.sum_sum_type, Fintype.sum_prod_type, v,
      Sum.elim_inl, Sum.elim_inr, Function.uncurry_apply_pair, vecMulVec_apply, eins]
    simp only [u, Pi.single_apply, ite_mul, mul_ite, zero_mul, mul_zero]
    by_cases h : i = j
    · subst j; simp [Real.mul_self_sqrt (sl i), slack, c]
    · simp [c, h]
  · rintro (i | ⟨i,j⟩)
    · refine ⟨{i}, by simp, fun a ha ↦ ?_⟩
      have ne : a ≠ i := by simpa using ha
      simp [v, u, ne]
    · refine ⟨{i,j}, Finset.card_le_two, fun a ha ↦ ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
      simp [v, w, ha.1, ha.2]

private lemma scaled_edges {ι : Type*} [Finite ι] [DecidableEq ι] (A : Matrix ι ι ℝ)
    (sym : A.IsSymm) (p : (signedComparison A).PosSemidef) :
    ∃ k : ℕ, ∃ v : Fin k → ι → ℝ, A = ∑ j, vecMulVec (v j) (v j) ∧
      ∀ j, ∃ s : Finset ι, s.card ≤ 2 ∧ ∀ i ∉ s, v j i = 0 := by
  classical
  let := Fintype.ofFinite ι
  have hz : (signedComparison A).IsZMatrix := fun i j h ↦ by simp [signedComparison, h]
  obtain ⟨x, hx, hCx⟩ := scale _ p hz
  let B : Matrix ι ι ℝ := of fun i j ↦ x i * A i j * x j
  have bs : B.IsSymm := IsSymm.ext fun i j ↦ by dsimp [B]; rw [sym.apply i j]; ring
  have dd (i) : ∑ j, (if i = j then 0 else |B i j|) ≤ B i i := by
    have pair (j) : x i * (signedComparison A i j * x j) =
        (if j = i then B i i else 0) - (if i = j then 0 else |B i j|) := by
      by_cases h : i = j
      · subst j; simp [B, signedComparison]; ring
      · simp [B, signedComparison, h, Ne.symm h, abs_mul, abs_of_pos (hx i), abs_of_pos (hx j)]
        ring
    have e := mul_nonneg (hx i).le (hCx i)
    change 0 ≤ x i * ∑ j, signedComparison A i j * x j at e
    simp only [Finset.mul_sum, pair, Finset.sum_sub_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true] at e
    exact sub_nonneg.mp e
  obtain ⟨w, rep, hs⟩ := edges B bs dd
  let e := (Fintype.equivFin (ι ⊕ (ι × ι))).symm
  refine ⟨_, fun j i ↦ w (e j) i / x i, ?_, fun j ↦ ?_⟩
  · ext i j
    have h := congrFun (congrFun rep i) j
    simp only [Matrix.sum_apply, vecMulVec_apply] at h ⊢
    simp_rw [div_mul_div_comm]; rw [← Finset.sum_div, e.sum_comp (fun k ↦ w k i * w k j), ← h]
    change A i j = x i * A i j * x j / (x i * x j)
    field_simp [(hx i).ne', (hx j).ne']
  · obtain ⟨s, card, h⟩ := hs (e j)
    exact ⟨s, card, fun i hi ↦ by simp [h i hi]⟩

end FactorWidth

/-- **Factor width two and the comparison matrix.** A finite real symmetric matrix is a sum of
outer products of vectors with at most two nonzero coordinates each exactly when its signed
comparison matrix is positive semidefinite. The matrix can be singular or reducible.

Source: E. G. Boman, D. Chen, O. Parekh and S. Toledo, *On factor width and symmetric H-matrices*,
Linear Algebra Appl. 405 (2005), 239–248, [DOI](https://doi.org/10.1016/j.laa.2005.03.029),
[Theorem 9, pp. 242–243](https://www.cs.tau.ac.il//research/doron.chen/Pubs/factorwidth.pdf#page=4).
Definition 1 (p. 240) describes the columns of a rectangular factor. Lemma 5 and Definition 6
(p. 242) use an absolute diagonal in the comparison matrix and require nonnegative diagonals
separately for $H^+$. The unchanged-diagonal formulation and empty case are proved here. -/
public theorem exists_sum_twoSparse_outerProducts_iff {ι : Type*} [Finite ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (sym : A.IsSymm) :
    (∃ k : ℕ, ∃ v : Fin k → ι → ℝ, A = ∑ j, vecMulVec (v j) (v j) ∧
      ∀ j, ∃ s : Finset ι, s.card ≤ 2 ∧ ∀ i ∉ s, v j i = 0) ↔ (signedComparison A).PosSemidef := by
  constructor
  · rintro ⟨k, v, rep, sparse⟩; exact FactorWidth.of_sum A sym v rep sparse
  · exact FactorWidth.scaled_edges A sym

end Matrix
