/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Matrix.PosDef
public import MathlibExt.LinearAlgebra.Matrix.ComplexSVD
import Mathlib.Analysis.Convex.Birkhoff
import Mathlib.Algebra.Order.Rearrangement
import Mathlib.LinearAlgebra.Matrix.Vec
import Mathlib.Logic.Equiv.Fintype

/-!
# Absolute positivity under partial transpose on a qubit and a qudit

Test the partial transpose against a pure vector. The partial transpose of the corresponding
rank-one matrix has at most four nonzero eigenvalues. Pairing these against the eigenvalues of
the state in reverse order gives the minimum over its whole unitary orbit.
-/

namespace Matrix
namespace AbsolutePPT

open Matrix Complex Finset
open scoped Kronecker ComplexOrder

private abbrev M (ι : Type*) := Matrix ι ι ℂ
private abbrev K (n : ℕ) := Fin 2 × Fin n
private abbrev diag {ι : Type*} [DecidableEq ι] (l : ι → ℝ) : M ι := diagonal fun i ↦ (l i : ℂ)
private abbrev act {ι : Type*} [Fintype ι] [DecidableEq ι] (U : unitaryGroup ι ℂ) (A : M ι) :=
  Unitary.conjStarAlgAut ℂ _ U A

/-- **Partial transpose on the second factor.** Transpose each block whose row and column indices
belong to the second tensor factor, without conjugating its entries.

Source: R. Hildebrand, *Positive partial transpose from spectra*, Phys. Rev. A 76 (2007), 052325,
[DOI](https://doi.org/10.1103/PhysRevA.76.052325), read in
[arXiv:quant-ph/0502170v1, §1, p. 1](https://arxiv.org/pdf/quant-ph/0502170v1#page=1), for
finite factors. The same entry formula is defined here for arbitrary index types. -/
@[expose] public def partialTransposeRight {ι κ : Type*} (A : Matrix (ι × κ) (ι × κ) ℂ) :
    Matrix (ι × κ) (ι × κ) ℂ := of fun i j ↦ A (i.1, j.2) (j.1, i.2)

private abbrev witness {ι κ : Type*} (x : ι × κ → ℂ) := partialTransposeRight (vecMulVec x (star x))
private lemma pt_hermitian {ι κ : Type*} {A : M (ι × κ)} (h : A.IsHermitian) :
    (partialTransposeRight A).IsHermitian := by
  ext i j; exact h.apply (i.1, j.2) (j.1, i.2)

private lemma trace_witness {ι κ : Type*} [Fintype ι] [Fintype κ] (A : M (ι × κ)) (x : ι × κ → ℂ) :
    (A * witness x).trace = star x ⬝ᵥ (partialTransposeRight A *ᵥ x) := by
  simp only [trace, Matrix.mul_apply, diag_apply, witness, partialTransposeRight, of_apply,
    vecMulVec_apply, Pi.star_apply, dotProduct, mulVec, Fintype.sum_prod_type, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i _
  conv_rhs => rw [Finset.sum_comm]
  rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro k _
  rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro j _
  apply Finset.sum_congr rfl; intro l _; ring

private lemma weights_ds {ι : Type*} [Fintype ι] [DecidableEq ι] (U : unitaryGroup ι ℂ) :
    (of fun i j ↦ ‖U.val i j‖ ^ 2) ∈ doublyStochastic ℝ ι := by
  apply mem_doublyStochastic_iff_sum.mpr
  have prod (z : ℂ) : (z * star z).re = ‖z‖ ^ 2 :=
    (congrArg Complex.re (Complex.mul_conj z)).trans (by simp [Complex.sq_norm])
  refine ⟨fun _ _ ↦ sq_nonneg _, fun i ↦ ?_, fun j ↦ ?_⟩
  · have e := congrArg Complex.re (congrFun (congrFun (mem_unitaryGroup_iff.mp U.2) i) i)
    simpa only [of_apply, Matrix.mul_apply, Matrix.star_eq_conjTranspose, conjTranspose_apply,
      one_apply_eq, Complex.re_sum, prod, Complex.one_re] using e
  · have e := congrArg Complex.re (congrFun (congrFun (Unitary.coe_star_mul_self U) j) j)
    simpa only [of_apply, Matrix.mul_apply, Matrix.star_eq_conjTranspose, conjTranspose_apply,
      one_apply_eq, Complex.re_sum, mul_comm (star _), prod, Complex.one_re] using e

private lemma trace_diag {ι : Type*} [Fintype ι] [DecidableEq ι] (U : unitaryGroup ι ℂ)
    (a b : ι → ℝ) : ((act U (diag a) * diag b).trace).re =
      ∑ i, b i * ∑ j, ‖U.val i j‖ ^ 2 * a j := by
  have entry (i) : (act U (diag a) i i).re = ∑ j, ‖U.val i j‖ ^ 2 * a j := by
    unfold act; rw [Unitary.conjStarAlgAut_apply, Matrix.mul_apply]; simp only [mul_diagonal,
      Matrix.star_eq_conjTranspose, conjTranspose_apply, Complex.re_sum]
    apply Finset.sum_congr rfl; intro j _
    change ((U.val i j * (a j : ℂ)) * (starRingEnd ℂ) (U.val i j)).re = _
    rw [mul_right_comm, Complex.mul_conj, ← Complex.ofReal_mul, Complex.ofReal_re, Complex.sq_norm]
  simp only [trace, diag_apply, mul_diagonal, Complex.re_sum, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, entry, mul_comm]

private lemma lower {ι : Type*} [Fintype ι] [DecidableEq ι] (U : unitaryGroup ι ℂ) (a b : ι → ℝ)
    (opp : Antivary a b) : ∑ i, a i * b i ≤ ((act U (diag a) * diag b).trace).re := by
  let W : Matrix ι ι ℝ := of fun i j ↦ ‖U.val i j‖ ^ 2
  obtain ⟨c, hc, one, rep⟩ := exists_eq_sum_perm_of_mem_doublyStochastic (weights_ds U)
  rw [trace_diag]; change _ ≤ ∑ i, b i * (W *ᵥ a) i
  have decomp : W *ᵥ a = ∑ σ : Equiv.Perm ι, c σ • (a ∘ σ) := by
    rw [← show ∑ σ, c σ • σ.permMatrix ℝ = W from rep]
    simp only [sum_mulVec, smul_mulVec, permMatrix_mulVec]
  rw [decomp]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, Function.comp_apply]
  rw [Finset.sum_comm]; calc
    ∑ i, a i * b i = ∑ σ, c σ * ∑ i, a i * b i := by rw [← Finset.sum_mul, one, one_mul]
    _ ≤ ∑ σ, c σ * ∑ i, a (σ i) * b i := Finset.sum_le_sum fun σ _ ↦
      mul_le_mul_of_nonneg_left (opp.sum_mul_le_sum_comp_perm_mul (σ := σ)) (hc σ)
    _ = _ := by simp only [Finset.mul_sum]; apply Finset.sum_congr rfl; intro σ _
                apply Finset.sum_congr rfl; intro i _; ring

private lemma act_assoc {ι : Type*} [Fintype ι] [DecidableEq ι] (U V : unitaryGroup ι ℂ) (A : M ι) :
    act U (act V A) = act (U * V) A := by unfold act; rw [← Unitary.conjStarAlgAut_mul_apply]

private lemma paired {ι : Type*} [Fintype ι] [DecidableEq ι] (U V : unitaryGroup ι ℂ) (A B : M ι) :
    (act U A * act V B).trace = (act (V⁻¹ * U) A * B).trace := by
  have e : act U A = act V (act (V⁻¹ * U) A) := by rw [act_assoc]; simp
  rw [e, ← map_mul, Unitary.conjStarAlgAut_apply, trace_mul_cycle, Unitary.coe_star_mul_self]; simp

private lemma trace_orbit {ι : Type*} [Fintype ι] [DecidableEq ι] {A W : M ι} {a b : ι → ℝ}
    (S T : unitaryGroup ι ℂ) (sa : A = act S (diag a)) (tb : W = act T (diag b))
    (opp : Antivary a b) : (∀ U : unitaryGroup ι ℂ, 0 ≤ ((act U A * W).trace).re) ↔
      0 ≤ ∑ i, a i * b i := by
  rw [sa, tb]; constructor
  · intro h; specialize h (T * S⁻¹); rw [act_assoc, inv_mul_cancel_right, paired] at h
    simpa [trace_diag, Unitary.conjStarAlgAut_apply, trace, Matrix.diag_apply, mul_diagonal,
      diagonal_apply, Complex.re_sum] using h
  · intro h U; rw [act_assoc, paired]; exact h.trans (lower _ _ _ opp)

private lemma scalar_criterion (L C B A : ℝ) (hA : 0 ≤ A) (hAC : A ≤ C) :
    (∀ s t : ℝ, 0 ≤ t → t ≤ s → 0 ≤ A * s ^ 2 + (B - L) * s * t + C * t ^ 2) ↔
      L ≤ B + 2 * √(C * A) := by
  have hC := hA.trans hAC
  have asq := Real.sq_sqrt hA; have csq := Real.sq_sqrt hC
  rw [Real.sqrt_mul hC]; constructor
  · intro h; by_cases ha : A = 0
    · subst A; simp only [Real.sqrt_zero, mul_zero, add_zero]; by_contra! hn
      let s := (C + 1) / (L - B)
      have hp : 0 < L - B := by linarith
      specialize h (max 1 s) 1 zero_le_one (le_max_left ..)
      have high : C + 1 ≤ (L - B) * max 1 s := by
        calc C + 1 = (L - B) * s := by dsimp [s]; field_simp
             _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_right ..) hp.le
      nlinarith
    · have hpos : 0 < √A := Real.sqrt_pos.mpr (lt_of_le_of_ne hA (Ne.symm ha))
      have hs := h √C √A hpos.le (Real.sqrt_le_sqrt hAC)
      have hcpos : 0 < √C := lt_of_lt_of_le hpos (Real.sqrt_le_sqrt hAC)
      apply le_of_not_gt; intro bad
      have e := mul_pos (sub_pos.mpr bad) (mul_pos hcpos hpos)
      nlinarith [show A * C = √A ^ 2 * √C ^ 2 by rw [asq, csq]]
  · intro h s t ht hts; have hs := ht.trans hts
    have p := mul_nonneg (sub_nonneg.mpr h) (mul_nonneg hs ht)
    have sq := sq_nonneg (√A * s - √C * t)
    rw [← asq, ← csq]; nlinarith only [p, sq]

-- Acting on a vectorized test matrix turns a transposed pure projector into a transpose
-- sandwiched between the coefficient matrix and its entrywise conjugate.
private lemma witness_vec {ι κ : Type*} [Fintype ι] [Fintype κ] (X Z : Matrix κ ι ℂ) :
    witness X.vec *ᵥ Z.vec = ((X.map star) * Zᵀ * X).vec := by
  ext ⟨i, j⟩
  simp only [witness, partialTransposeRight, of_apply, vecMulVec_apply, Pi.star_apply, vec,
    mulVec, dotProduct, Fintype.sum_prod_type, Matrix.mul_apply, Finset.sum_mul, map_apply,
    transpose_apply]; rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro l _
  apply Finset.sum_congr rfl; intro k _; ring

private def localU {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (V : unitaryGroup ι ℂ) (U : unitaryGroup κ ℂ) : unitaryGroup (ι × κ) ℂ :=
  ⟨(V.val.map star) ⊗ₖ (U.val.map star), by
    apply mem_unitaryGroup_iff.mpr
    rw [Matrix.star_eq_conjTranspose, conjTranspose_kronecker, ← mul_kronecker_mul]
    rw [← Matrix.star_eq_conjTranspose, ← Matrix.star_eq_conjTranspose,
      mem_unitaryGroup_iff.mp (map_star_mem_unitaryGroup_iff.mpr V.2),
      mem_unitaryGroup_iff.mp (map_star_mem_unitaryGroup_iff.mpr U.2), one_kronecker_one]⟩

private lemma witness_cov {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (V : unitaryGroup ι ℂ) (U : unitaryGroup κ ℂ) (D : Matrix κ ι ℂ) :
    witness (U.val * D * V.valᴴ).vec = act (localU V U) (witness D.vec) := by
  let Q := localU V U
  have commute : witness (U.val * D * V.valᴴ).vec * Q.val = Q.val * witness D.vec := by
    apply ext_iff_mulVec.mpr; intro z; obtain ⟨Z, rfl⟩ := vec_bijective.surjective z
    rw [← mulVec_mulVec, ← mulVec_mulVec, witness_vec]
    change witness _ *ᵥ (((V.val.map star) ⊗ₖ (U.val.map star)) *ᵥ Z.vec) =
      ((V.val.map star) ⊗ₖ (U.val.map star)) *ᵥ _
    rw [kronecker_mulVec_vec, witness_vec, kronecker_mulVec_vec]; congr 1
    have adj : star (V.val.map star) = V.valᵀ := by ext i j; simp
    have left := mem_unitaryGroup_iff'.mp (map_star_mem_unitaryGroup_iff.mpr V.2)
    rw [adj] at left
    have right : (U.val.map star)ᵀ * U.val = 1 := mem_unitaryGroup_iff'.mp U.2
    change ((U.val * D * V.valᴴ).map star * ((U.val.map star) * Z * (V.val.map star)ᵀ)ᵀ *
      (U.val * D * V.valᴴ)) = _
    have m1 : (U.val * D * V.valᴴ).map star = U.val.map star * D.map star * V.valᵀ := by
      ext i j; simp [Matrix.mul_apply, Finset.sum_mul, mul_assoc]
    rw [m1, transpose_mul, transpose_mul, transpose_transpose]
    calc _ = U.val.map star * D.map star * (V.valᵀ * V.val.map star) * Zᵀ *
            ((U.val.map star)ᵀ * U.val) * D * V.valᴴ := by simp only [Matrix.mul_assoc]
         _ = _ := by
           rw [left, right, Matrix.mul_one, Matrix.mul_one]; simp only [Matrix.mul_assoc]; rfl
  unfold act; rw [Unitary.conjStarAlgAut_apply, ← commute]; change _ = (_ * Q.val) * star Q.val
  rw [Matrix.mul_assoc _ Q.val, mem_unitaryGroup_iff.mp Q.2, Matrix.mul_one]

-- Four active slots of the canonical Schmidt vector; all other eigenvalues are zero.
private abbrev I (k : ℕ) := K (k + 2)
private abbrev A₀ {k : ℕ} : I k := (0, 0)
private abbrev B₀ {k : ℕ} : I k := (0, 1)
private abbrev C₀ {k : ℕ} : I k := (1, 0)
private abbrev D₀ {k : ℕ} : I k := (1, 1)
private def canon {k : ℕ} (s t : ℝ) (i : I k) : ℂ :=
  if i = A₀ then s else if i = D₀ then t else 0
private def wt {k : ℕ} (s t : ℝ) (i : I k) : ℝ :=
  if i = C₀ then -(s * t) else if i = D₀ then t ^ 2 else
    if i = B₀ then s * t else if i = A₀ then s ^ 2 else 0

private lemma pure_reduce {k : ℕ} (x : I k → ℂ) : ∃ (s t : ℝ) (U : unitaryGroup (I k) ℂ),
    0 ≤ t ∧ t ≤ s ∧ witness x = act U (witness (canon s t : I k → ℂ)) := by
  let X : Matrix (Fin (k + 2)) (Fin 2) ℂ := of fun i j ↦ x (j, i)
  obtain ⟨U, V, σ, hn, ha, -, hX⟩ := exists_unitaryGroup_rectangularDiagonal_antitone _ _ X
  let D : Matrix (Fin (k + 2)) (Fin 2) ℂ := of fun i j ↦ if i.val = j.val then (σ j : ℂ) else 0
  have c : D.vec = canon (σ 0) (σ 1) := by
    ext ⟨i, j⟩; have z : (j.val = 0) ↔ j = 0 := by rw [Fin.ext_iff]; simp
    have o : (j.val = 1) ↔ j = 1 := by rw [Fin.ext_iff]; simp
    fin_cases i <;> simp [canon, D, vec, A₀, D₀, z, o]
  refine ⟨σ 0, σ 1, localU V U, hn _, ha (by decide : (0 : Fin 2) ≤ 1), ?_⟩
  change witness X.vec = _; rw [hX]; exact (witness_cov V U D).trans (by rw [c])

private noncomputable abbrev half : ℂ := ((1 / Real.sqrt 2 : ℝ) : ℂ)
private lemma twice_half : half * half + half * half = 1 := by
  have h : (√2 : ℝ) ≠ 0 := by positivity
  norm_cast; field_simp; nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

private noncomputable def mix {k : ℕ} : M (I k) := of fun i j ↦
  if i = B₀ then (if j = B₀ then half else 0) + (if j = C₀ then half else 0)
  else if i = C₀ then (if j = B₀ then half else 0) - (if j = C₀ then half else 0)
  else if i = j then 1 else 0

private lemma mix_sym (k : ℕ) : (mix : M (I k))ᴴ = mix := by
  ext i j; change star (mix j i) = mix i j
  by_cases ib : i = B₀ <;> by_cases ic : i = C₀ <;>
    by_cases jb : j = B₀ <;> by_cases jc : j = C₀ <;>
    simp_all [mix, B₀, C₀, half, eq_comm]

private lemma mix_mul {k : ℕ} (X : M (I k)) (i j : I k) : ((mix : M (I k)) * X) i j =
    if i = B₀ then half * X B₀ j + half * X C₀ j
    else if i = C₀ then half * X B₀ j - half * X C₀ j else X i j := by
  rw [Matrix.mul_apply]; by_cases ib : i = B₀ <;> by_cases ic : i = C₀ <;>
    simp [mix, ib, ic, ite_mul, add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib]

private noncomputable def mixer (k : ℕ) : unitaryGroup (I k) ℂ := ⟨mix, by
  apply mem_unitaryGroup_iff.mpr; rw [Matrix.star_eq_conjTranspose, mix_sym]; ext i j
  rw [mix_mul, Matrix.one_apply]; by_cases ib : i = B₀ <;> by_cases ic : i = C₀ <;>
    by_cases jb : j = B₀ <;> by_cases jc : j = C₀ <;>
    simp_all [mix, B₀, C₀, eq_comm] <;> simpa [half] using twice_half.symm⟩

private lemma canon_row {k : ℕ} (s t : ℝ) (i j : I k) : witness (canon s t : I k → ℂ) i j =
    if i = A₀ then (if j = A₀ then (s ^ 2 : ℝ) else 0 : ℂ)
    else if i = D₀ then (if j = D₀ then (t ^ 2 : ℝ) else 0 : ℂ)
    else if i = B₀ then (if j = C₀ then (s * t : ℝ) else 0 : ℂ)
    else if i = C₀ then (if j = B₀ then (s * t : ℝ) else 0 : ℂ) else 0 := by
  obtain ⟨i, x⟩ := i; obtain ⟨j, y⟩ := j
  fin_cases i <;> fin_cases j <;> by_cases x0 : x = 0 <;> by_cases x1 : x = 1 <;>
    by_cases y0 : y = 0 <;> by_cases y1 : y = 1 <;>
    simp_all [witness, partialTransposeRight, vecMulVec_apply, canon, A₀, B₀, C₀, D₀,
      pow_two, mul_comm]

private lemma canon_diag {k : ℕ} (s t : ℝ) :
    witness (canon s t : I k → ℂ) = act (mixer k) (diag (wt s t)) := by
  let H := mixer k
  have eq : witness (canon s t : I k → ℂ) * H.val = H.val * diag (wt s t) := by
    change witness (canon s t : I k → ℂ) * mix = mix * diag (wt s t)
    have row (X : M (I k)) (i j : I k) : (witness (canon s t : I k → ℂ) * X) i j =
        if i = A₀ then (s ^ 2 : ℝ) * X A₀ j else if i = D₀ then (t ^ 2 : ℝ) * X D₀ j
        else if i = B₀ then (s * t : ℝ) * X C₀ j
        else if i = C₀ then (s * t : ℝ) * X B₀ j else 0 := by
      rw [Matrix.mul_apply]; simp_rw [canon_row]
      simp only [ite_mul, zero_mul, Finset.sum_ite_irrel, Finset.sum_ite_eq', Finset.mem_univ,
        ite_true, Finset.sum_const_zero]
    have ab : (A₀ : I k) ≠ B₀ := by simp [A₀, B₀]
    have ac : (A₀ : I k) ≠ C₀ := by simp [A₀, C₀]
    have ad : (A₀ : I k) ≠ D₀ := by simp [A₀, D₀]
    have bc : (B₀ : I k) ≠ C₀ := by simp [B₀, C₀]
    have bd : (B₀ : I k) ≠ D₀ := by simp [B₀, D₀]
    have cd : (C₀ : I k) ≠ D₀ := by simp [C₀, D₀]
    have cases4 (p : I k) : p = A₀ ∨ p = B₀ ∨ p = C₀ ∨ p = D₀ ∨
        (p ≠ A₀ ∧ p ≠ B₀ ∧ p ≠ C₀ ∧ p ≠ D₀) := by tauto
    ext i j; rw [row, mul_diagonal]
    rcases cases4 i with rfl | rfl | rfl | rfl | ⟨ia, ib, ic, id⟩ <;>
      rcases cases4 j with rfl | rfl | rfl | rfl | ⟨ja, jb, jc, jd⟩
    all_goals simp only [mix, wt, of_apply, ite_true, ite_false, Ne.symm ab,
      Ne.symm ac, Ne.symm ad, Ne.symm bc, Ne.symm bd, Ne.symm cd, *, zero_add, add_zero, sub_zero,
      zero_sub, mul_zero, zero_mul, one_mul, mul_one, Complex.ofReal_neg, Complex.ofReal_zero]
    all_goals first | (solve | ring) | (split_ifs <;> grind)
  unfold act; rw [Unitary.conjStarAlgAut_apply, ← eq]; change _ = (_ * H.val) * star H.val
  rw [Matrix.mul_assoc _ H.val, mem_unitaryGroup_iff.mp H.2, Matrix.mul_one]

-- Relabel the four active Schmidt directions by the four extremal eigenvalue positions.
private abbrev N (k : ℕ) := Fintype.card (I k)
private def idx {k : ℕ} (i : Fin 4) : Fin (N k) :=
  ⟨![0, N k - 3, N k - 2, N k - 1] i, by
    have p : 4 ≤ N k := by simp [N, I, K]; omega
    fin_cases i <;> simp⟩
private def slot {k : ℕ} : Fin 4 → I k := ![C₀, D₀, B₀, A₀]

private lemma ordering (k : ℕ) : ∃ e : I k ≃ Fin (N k), ∀ j, e (slot j) = idx j := by
  let e := Fintype.equivFin (I k)
  have dist : 4 ≤ N k := by simp [N, I, K]; omega
  have fi : Function.Injective (fun j : Fin 4 ↦ e (slot j)) := by
    apply e.injective.comp; intro i j h; fin_cases i <;> fin_cases j <;>
      simp_all [slot, A₀, B₀, C₀, D₀]
  have gi : Function.Injective (idx (k := k)) := by
    intro i j h; have hh := congrArg Fin.val h
    fin_cases i <;> fin_cases j <;> simp [idx] at * <;> omega
  obtain ⟨σ, h⟩ := Equiv.Perm.exists_extending_pair _ _ fi gi
  exact ⟨e.trans σ, h⟩

private lemma order_wt {k : ℕ} {s t : ℝ} (ht : 0 ≤ t) (hs : t ≤ s) (e : I k ≃ Fin (N k))
    (ord : ∀ j, e (slot j) = idx j) : Monotone ((wt s t) ∘ e.symm) := by
  have big : 4 ≤ N k := by simp [N, I, K]; omega
  have atslot (i : Fin (N k)) (j : Fin 4) : e.symm i = slot j ↔ i.val = (idx (k := k) j).val := by
    rw [Equiv.symm_apply_eq, ord, Fin.ext_iff]
  have weight (i : Fin (N k)) : wt s t (e.symm i) =
      if i.val = 0 then -(s * t) else if i.val = N k - 3 then t ^ 2
      else if i.val = N k - 2 then s * t
      else if i.val = N k - 1 then s ^ 2 else 0 := by
    unfold wt; rw [show C₀ = slot (k := k) 0 from rfl, show D₀ = slot (k := k) 1 from rfl,
      show B₀ = slot (k := k) 2 from rfl, show A₀ = slot (k := k) 3 from rfl]
    simp only [atslot]; rfl
  intro i j hij; change wt s t (e.symm i) ≤ wt s t (e.symm j)
  rw [weight, weight]; have hij' := Fin.le_iff_val_le_val.mp hij
  have h0 := mul_nonneg (ht.trans hs) ht
  have h1 := mul_le_mul_of_nonneg_right hs ht
  have h2 := mul_le_mul_of_nonneg_left hs (ht.trans hs)
  split_ifs <;> first | omega | nlinarith [sq_nonneg s, sq_nonneg t]

private lemma weight_sum {k : ℕ} (s t : ℝ) (l : Fin (N k) → ℝ) (e : I k ≃ Fin (N k))
    (ord : ∀ j, e (slot j) = idx j) : ∑ i, l (e i) * wt s t i =
      l (idx 3) * s ^ 2 + (l (idx 2) - l (idx 0)) * s * t + l (idx 1) * t ^ 2 := by
  classical
  have split (i : I k) : wt s t i =
      (if i = slot 0 then -(s * t) else 0) + (if i = slot 1 then t ^ 2 else 0) +
      (if i = slot 2 then s * t else 0) + (if i = slot 3 then s ^ 2 else 0) := by
    by_cases c : i = C₀ <;> by_cases d : i = D₀ <;> by_cases b : i = B₀ <;> by_cases a : i = A₀ <;>
      simp_all [slot, wt, A₀, B₀, C₀, D₀]
  simp only [split, mul_add, mul_ite, mul_zero, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, ord]; ring

private lemma relabel {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ι → ℝ) (σ : Equiv.Perm ι) :
    ∃ U : unitaryGroup ι ℂ, diag a = act U (diag (a ∘ σ)) := by
  let Q := σ⁻¹.permMatrix ℂ
  have hq : Q ∈ unitaryGroup ι ℂ := by
    apply mem_unitaryGroup_iff.mpr; simp [Q, Matrix.star_eq_conjTranspose, ← permMatrix_mul]
  refine ⟨⟨Q, hq⟩, ?_⟩
  unfold act; rw [Unitary.conjStarAlgAut_apply]; change _ = Q * _ * star Q
  apply ext_iff_mulVec.mpr; intro x
  simp [Q, Matrix.star_eq_conjTranspose, ← mulVec_mulVec, permMatrix_mulVec, mulVec_diagonal,
    funext_iff, Function.comp_def]

private lemma spectral {k : ℕ} {R : M (I k)} (hR : R.IsHermitian) (e : I k ≃ Fin (N k)) :
    ∃ S : unitaryGroup (I k) ℂ, R = act S (diag (hR.eigenvalues₀ ∘ e)) := by
  let f : Fin (N k) ≃ I k := Fintype.equivOfCardEq (Fintype.card_fin _)
  obtain ⟨U, h⟩ := relabel hR.eigenvalues (e.trans f)
  refine ⟨hR.eigenvectorUnitary * U, ?_⟩
  have l : hR.eigenvalues ∘ (e.trans f) = hR.eigenvalues₀ ∘ e := by
    funext i; simp [IsHermitian.eigenvalues, f, Function.comp_def]
  calc R = act hR.eigenvectorUnitary (diag hR.eigenvalues) := hR.spectral_theorem
       _ = _ := by rw [h, l, act_assoc]

private lemma iff_quad {k : ℕ} {R : M (I k)} (hR : R.IsHermitian) :
    (∀ U : unitaryGroup (I k) ℂ, (partialTransposeRight (act U R)).PosSemidef) ↔
    ∀ x : I k → ℂ, ∀ U : unitaryGroup (I k) ℂ, 0 ≤ ((act U R * witness x).trace).re := by
  constructor
  · intro h x U; rw [trace_witness]
    exact (Complex.nonneg_iff.mp ((h U).dotProduct_mulVec_nonneg x)).1
  · intro h U
    have herm := pt_hermitian (show (act U R).IsHermitian by
      unfold act; rw [Unitary.conjStarAlgAut_apply]; exact isHermitian_mul_mul_conjTranspose _ hR)
    refine PosSemidef.of_dotProduct_mulVec_nonneg herm fun x ↦ Complex.nonneg_iff.mpr ⟨?_, ?_⟩
    · rw [← trace_witness]; exact h x U
    · exact (herm.im_star_dotProduct_mulVec_self x).symm

private lemma aligned_iff {k : ℕ} (R : M (I k)) (hR : R.IsHermitian) (l : Fin (N k) → ℝ)
    (hl : Antitone l) (nn : ∀ i, 0 ≤ l i) (e : I k ≃ Fin (N k)) (ord : ∀ j, e (slot j) = idx j)
    (S : unitaryGroup (I k) ℂ) (spec : R = act S (diag (l ∘ e))) :
    (∀ U : unitaryGroup (I k) ℂ, (partialTransposeRight (act U R)).PosSemidef) ↔
      l (idx 0) ≤ l (idx 2) + 2 * √(l (idx 1) * l (idx 3)) := by
  have opp (s t : ℝ) (ht : 0 ≤ t) (ts : t ≤ s) : Antivary (l ∘ e) (wt s t) := by
    have h := hl.antivary (order_wt ht ts e ord)
    intro i j q; exact h (i := e i) (j := e j) (by simpa [Function.comp_def] using q)
  rw [iff_quad hR, ← scalar_criterion _ _ _ _ (nn _) (hl (by change N k - 3 ≤ N k - 1; omega))]
  constructor
  · intro all s t ht ts; rw [← weight_sum s t l e ord]
    exact (trace_orbit S (mixer k) spec (canon_diag s t) (opp s t ht ts)).mp (all (canon s t))
  · intro cond x; obtain ⟨s, t, U, ht, ts, hx⟩ := pure_reduce x
    have w : witness x = act (U * mixer k) (diag (wt s t)) := by rw [hx, canon_diag, act_assoc]
    apply (trace_orbit S _ spec w (opp _ _ ht ts)).mpr
    simpa only [Function.comp_apply, weight_sum s t l e ord] using cond s t ht ts

/-- **Absolute PPT criterion for a qubit and a qudit.** Write the eigenvalues of a positive
semidefinite operator on $\mathbb C^2\otimes\mathbb C^n$, $n\ge 2$, as
$\lambda_1\ge\cdots\ge\lambda_{2n}$. Every unitary conjugate has positive semidefinite partial
transpose if and only if $\lambda_1\le\lambda_{2n-1}+2\sqrt{\lambda_{2n-2}\lambda_{2n}}$.
No normalization is required, so this includes density matrices, also when singular.

Source: R. Hildebrand, *Positive partial transpose from spectra*, Phys. Rev. A 76 (2007), 052325,
[DOI](https://doi.org/10.1103/PhysRevA.76.052325), read in
[arXiv:quant-ph/0502170v1, §4, Corollary 2, p. 5](https://arxiv.org/pdf/quant-ph/0502170v1#page=5).
Lemmas 1–3 (pp. 2–3) give the pure-witness spectra and the extremal trace pairing. -/
public theorem qubit_qudit_iff {n : ℕ} (hn : 2 ≤ n)
    {R : Matrix (Fin 2 × Fin n) (Fin 2 × Fin n) ℂ} (hR : R.PosSemidef) :
    (∀ U : unitaryGroup (Fin 2 × Fin n) ℂ,
      (partialTransposeRight (U.val * R * U.valᴴ)).PosSemidef) ↔
      let m := Fintype.card (Fin 2 × Fin n)
      let l := hR.isHermitian.eigenvalues₀
      l ⟨0, by simp; omega⟩ ≤ l ⟨m - 2, by simp [m]; omega⟩ +
        2 * √(l ⟨m - 3, by simp [m]; omega⟩ * l ⟨m - 1, by simp [m]; omega⟩) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  obtain ⟨e, ord⟩ := ordering k; obtain ⟨S, spec⟩ := spectral hR.isHermitian e
  have nn (i : Fin (N k)) : 0 ≤ hR.isHermitian.eigenvalues₀ i := by
    let f : Fin (N k) ≃ I k := Fintype.equivOfCardEq (Fintype.card_fin _)
    simpa [IsHermitian.eigenvalues, f] using hR.eigenvalues_nonneg (f i)
  have lb : 4 ≤ N k := by simp [N, I, K]; omega
  have i0 : idx (k := k) 0 = ⟨0, by omega⟩ := rfl
  have i1 : idx (k := k) 1 = ⟨N k - 3, by omega⟩ := rfl
  have i2 : idx (k := k) 2 = ⟨N k - 2, by omega⟩ := rfl
  have i3 : idx (k := k) 3 = ⟨N k - 1, by omega⟩ := rfl
  have result := aligned_iff R hR.isHermitian _ hR.isHermitian.eigenvalues₀_antitone nn e ord S spec
  rw [i0, i1, i2, i3] at result
  simpa only [act, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using result

end AbsolutePPT
end Matrix
