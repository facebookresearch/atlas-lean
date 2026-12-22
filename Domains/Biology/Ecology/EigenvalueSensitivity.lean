/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Analysis.Normed.Module.Alternating.Basic
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.ImplicitFunction.Bivariate
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd
import Mathlib.Topology.Instances.Matrix

/-!
# Eigenvalue sensitivity in matrix population models

For a population projection matrix `A` with a simple real eigenvalue `λ`, right eigenvector `w`
and left eigenvector `v`, Caswell (1978) showed that `λ` depends differentiably on the entries
of `A` with sensitivity `∂λ/∂a_ij = v_i w_j / ⟨v, w⟩`. Simplicity of `λ` (multiplicity one as
a root of the characteristic polynomial) also forces `⟨v, w⟩ ≠ 0`. Matrices are written as
functions `Fin n → Fin n → ℝ` so that the sup norm measures perturbations of the entries.
Elasticities, which rescale these sensitivities, are treated in
`Domains.Biology.Ecology.MatrixPopulationElasticity`.

Sources: H. Caswell, "A general formula for the sensitivity of population growth rate to
changes in life history parameters", Theor. Popul. Biol. 14 (1978) 215–230; J. R. Magnus,
"On differentiating eigenvalues and eigenvectors", Econometric Theory 1 (1985) 179–191,
Theorem 2, eq. (17).
-/

@[expose] public section

namespace WantedExt.Biology.Ecology.EigenvalueSensitivityWanted

open Matrix Polynomial Filter Topology

variable {n : ℕ}

/-- `lam` is a **simple eigenvalue** of the matrix with entries `a`: a root of multiplicity
exactly one of its characteristic polynomial. -/
def IsSimpleEigenvalue (a : Fin n → Fin n → ℝ) (lam : ℝ) : Prop :=
  (Matrix.of a).charpoly.rootMultiplicity lam = 1

/-- Evaluating the characteristic polynomial of `M` at `t` gives the determinant of `t • 1 - M`. -/
private theorem eval_charpoly_eq_det (M : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    M.charpoly.eval t = (Matrix.scalar (Fin n) t - M).det := by
  rw [Matrix.charpoly, ← coe_evalRingHom, RingHom.map_det]
  congr 1
  ext i j
  simp [Matrix.charmatrix_apply, Matrix.scalar_apply, Matrix.diagonal_apply, apply_ite]

/-- The characteristic polynomial is nonzero. -/
private theorem charpoly_ne_zero (M : Matrix (Fin n) (Fin n) ℝ) : M.charpoly ≠ 0 :=
  M.charpoly_monic.ne_zero

/-- A simple eigenvalue is a root of the characteristic polynomial. -/
private theorem eval_eq_zero_of_simple {a : Fin n → Fin n → ℝ} {lam : ℝ}
    (hsimple : IsSimpleEigenvalue a lam) :
    (Matrix.of a).charpoly.eval lam = 0 := by
  have hp0 := charpoly_ne_zero (Matrix.of a)
  unfold IsSimpleEigenvalue at hsimple
  have hpos : 0 < (Matrix.of a).charpoly.rootMultiplicity lam := by omega
  exact ((rootMultiplicity_pos hp0).mp hpos).eq_zero

/-- The characteristic polynomial has nonzero derivative at a simple eigenvalue. -/
private theorem deriv_eval_ne_zero_of_simple {a : Fin n → Fin n → ℝ} {lam : ℝ}
    (hsimple : IsSimpleEigenvalue a lam) :
    ((Matrix.of a).charpoly.derivative.eval lam) ≠ 0 := by
  have hp0 := charpoly_ne_zero (Matrix.of a)
  unfold IsSimpleEigenvalue at hsimple
  have hroot : (Matrix.of a).charpoly.IsRoot lam :=
    (rootMultiplicity_pos hp0).mp (by omega)
  intro h0
  have hderiv : (Matrix.of a).charpoly.derivative.IsRoot lam := h0
  have hlt := (one_lt_rootMultiplicity_iff_isRoot hp0).mpr ⟨hroot, hderiv⟩
  omega

/-- Determinant bound: `|det| ≤ n! ∏ ‖rows‖`. -/
private theorem det_bound (m : Fin n → Fin n → ℝ) :
    ‖Matrix.detRowAlternating m‖ ≤ (Nat.factorial n : ℝ) * ∏ i, ‖m i‖ := by
  have hdet : Matrix.detRowAlternating m = Matrix.det (Matrix.of m) := rfl
  rw [hdet, Matrix.det_apply']
  calc ‖∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, Matrix.of m (σ i) i‖
      ≤ ∑ σ : Equiv.Perm (Fin n),
          ‖((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, Matrix.of m (σ i) i‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _σ : Equiv.Perm (Fin n), ∏ i, ‖m i‖ := by
        apply Finset.sum_le_sum
        intro σ _
        have hsign : ‖(((Equiv.Perm.sign σ : ℤ) : ℝ))‖ = 1 := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
        calc ‖((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, Matrix.of m (σ i) i‖
            = ‖∏ i, Matrix.of m (σ i) i‖ := by rw [norm_mul, hsign, one_mul]
          _ ≤ ∏ i, ‖m i‖ := by
              calc ‖∏ i, Matrix.of m (σ i) i‖ ≤ ∏ i, ‖Matrix.of m (σ i) i‖ :=
                    Finset.norm_prod_le _ _
                _ ≤ ∏ i, ‖m (σ i)‖ := by
                    apply Finset.prod_le_prod₀ (fun i _ => norm_nonneg _)
                    intro i _
                    exact norm_le_pi_norm _ i
                _ = ∏ i, ‖m i‖ := Equiv.prod_comp σ (fun j => ‖m j‖)
    _ = (Nat.factorial n : ℝ) * ∏ i, ‖m i‖ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
          nsmul_eq_mul]

/-- The determinant as a continuous alternating map of the rows. -/
private noncomputable def detCont : (Fin n → ℝ) [⋀^(Fin n)]→L[ℝ] ℝ :=
  Matrix.detRowAlternating.mkContinuous _ det_bound

private theorem det_eq_detCont (v : Fin n → Fin n → ℝ) :
    detCont v = Matrix.det (Matrix.of v) := by
  simp only [detCont, Matrix.det, AlternatingMap.coe_mkContinuous]
  rfl

private theorem of_updateRow (a : Fin n → Fin n → ℝ) (k : Fin n) (r : Fin n → ℝ) :
    (Matrix.of a).updateRow k r = Matrix.of (Function.update a k r) := rfl

/-- Expanding a row-updated determinant along the updated row gives adjugate entries. -/
private theorem det_updateRow_eq (A : Matrix (Fin n) (Fin n) ℝ) (k : Fin n)
    (r : Fin n → ℝ) :
    (A.updateRow k r).det = ∑ l, r l * Matrix.adjugate A l k := by
  rw [← Matrix.cramer_transpose_apply, Matrix.cramer_eq_adjugate_mulVec,
    ← Matrix.adjugate_transpose, Matrix.mulVec_apply_eq_sum]
  apply Finset.sum_congr rfl
  intro l _
  rw [Matrix.transpose_apply, mul_comm]

/-- Jacobi's formula as an explicit continuous linear map. -/
private noncomputable def jacobiCLM (A : Matrix (Fin n) (Fin n) ℝ) :
    (Fin n → Fin n → ℝ) →L[ℝ] ℝ :=
  ∑ k, ∑ l, (Matrix.adjugate A l k) •
    ((ContinuousLinearMap.proj l : (Fin n → ℝ) →L[ℝ] ℝ) ∘L
      (ContinuousLinearMap.proj k : (Fin n → Fin n → ℝ) →L[ℝ] (Fin n → ℝ)))

private theorem jacobiCLM_apply (A : Matrix (Fin n) (Fin n) ℝ)
    (H : Fin n → Fin n → ℝ) :
    jacobiCLM A H = ∑ k, ∑ l, H k l * Matrix.adjugate A l k := by
  simp [jacobiCLM, smul_eq_mul, mul_comm]

/-- Jacobi's formula: the derivative of the determinant is the adjugate pairing. -/
private theorem hasFDerivAt_det (a : Fin n → Fin n → ℝ) :
    HasFDerivAt (fun M => Matrix.det (Matrix.of M)) (jacobiCLM (Matrix.of a)) a := by
  have hrow : ∀ i : Fin n, HasFDerivAt
      ⇑(ContinuousLinearMap.proj i : (Fin n → Fin n → ℝ) →L[ℝ] (Fin n → ℝ))
      (ContinuousLinearMap.proj i : (Fin n → Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) a :=
    fun i => ContinuousLinearMap.hasFDerivAt
      (ContinuousLinearMap.proj i : (Fin n → Fin n → ℝ) →L[ℝ] (Fin n → ℝ))
  have hmain := HasFDerivAt.multilinear_comp detCont.toContinuousMultilinearMap hrow
  have hfun : (fun M : Fin n → Fin n → ℝ =>
      detCont.toContinuousMultilinearMap (fun i =>
        (ContinuousLinearMap.proj i : (Fin n → Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) M)) =
      (fun M => Matrix.det (Matrix.of M)) := by
    funext M
    have hM : (fun i => (ContinuousLinearMap.proj i :
        (Fin n → Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) M) = M := by
      funext i
      rfl
    change detCont _ = _
    rw [det_eq_detCont, hM]
  have hderiv : (∑ i, detCont.toContinuousMultilinearMap.toContinuousLinearMap
      (fun j => (ContinuousLinearMap.proj j : (Fin n → Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) a) i ∘L
      (ContinuousLinearMap.proj i : (Fin n → Fin n → ℝ) →L[ℝ] (Fin n → ℝ))) =
      jacobiCLM (Matrix.of a) := by
    ext H
    simp only [sum_apply,
      ContinuousLinearMap.comp_apply,
      ContinuousMultilinearMap.toContinuousLinearMap_apply, ContinuousLinearMap.proj_apply]
    rw [jacobiCLM_apply]
    apply Finset.sum_congr rfl
    intro k _
    have hrow : detCont.toContinuousMultilinearMap (Function.update a k (H k)) =
        ((Matrix.of a).updateRow k (H k)).det := by
      change detCont _ = _
      rw [det_eq_detCont, of_updateRow]
    rw [hrow, det_updateRow_eq]
  rw [hfun, hderiv] at hmain
  exact hmain

/-- Scalar matrices as a continuous linear map of the scalar. -/
private noncomputable def scalarCLM : ℝ →L[ℝ] (Fin n → Fin n → ℝ) :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.pi fun j =>
    if i = j then ContinuousLinearMap.id ℝ ℝ else 0

private theorem scalarCLM_apply (t : ℝ) (i j : Fin n) :
    scalarCLM t i j = if i = j then t else 0 := by
  simp only [scalarCLM, ContinuousLinearMap.pi_apply]
  split_ifs <;> simp

private theorem scalarCLM_eq (t : ℝ) :
    Matrix.of (scalarCLM t) = Matrix.scalar (Fin n) t := by
  ext i j
  simp [scalarCLM_apply, Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.of_apply]

/-- The line `tI - b` of matrices, natively in the entries. -/
private noncomputable def lineMat (b : Fin n → Fin n → ℝ) (t : ℝ) :
    Fin n → Fin n → ℝ :=
  scalarCLM t - b

private theorem of_lineMat (b : Fin n → Fin n → ℝ) (t : ℝ) :
    Matrix.of (lineMat b t) = Matrix.scalar (Fin n) t - Matrix.of b := by
  have hsub : Matrix.of (scalarCLM t - b) =
      Matrix.of (scalarCLM t) - Matrix.of b := rfl
  rw [show lineMat b t = scalarCLM t - b from rfl, hsub, scalarCLM_eq]

/-- The eigenvalue equation `det (tI - b)`, as a function of entries and scalar. -/
private noncomputable def eigFun (b : Fin n → Fin n → ℝ) (t : ℝ) : ℝ :=
  Matrix.det (Matrix.of (lineMat b t))

private theorem eigFun_eq_charpoly (b : Fin n → Fin n → ℝ) (t : ℝ) :
    eigFun b t = (Matrix.of b).charpoly.eval t := by
  rw [eigFun, eval_charpoly_eq_det, of_lineMat]

/-- The partial derivative in the matrix entries. -/
private noncomputable def partCLM1 (b : Fin n → Fin n → ℝ) (t : ℝ) :
    (Fin n → Fin n → ℝ) →L[ℝ] ℝ :=
  -(jacobiCLM (Matrix.of (lineMat b t)))

/-- The trace of the adjugate along the line. -/
private noncomputable def adjTrace (b : Fin n → Fin n → ℝ) (t : ℝ) : ℝ :=
  ∑ k, Matrix.adjugate (Matrix.of (lineMat b t)) k k

/-- The partial derivative in the scalar. -/
private noncomputable def partCLM2 (b : Fin n → Fin n → ℝ) (t : ℝ) : ℝ →L[ℝ] ℝ :=
  adjTrace b t • ContinuousLinearMap.id ℝ ℝ

private theorem hasFDerivAt_part1 (b : Fin n → Fin n → ℝ) (t : ℝ) :
    HasFDerivAt (fun b => eigFun b t) (partCLM1 b t) b := by
  have hline : HasFDerivAt (fun b : Fin n → Fin n → ℝ => scalarCLM t - b)
      (-(ContinuousLinearMap.id ℝ (Fin n → Fin n → ℝ))) b :=
    (ContinuousLinearMap.hasFDerivAt
      (ContinuousLinearMap.id ℝ (Fin n → Fin n → ℝ))).const_sub (scalarCLM t)
  have hcomp := HasFDerivAt.comp (x := b) (hasFDerivAt_det (lineMat b t)) hline
  have hderiv : (jacobiCLM (Matrix.of (lineMat b t))).comp
      (-(ContinuousLinearMap.id ℝ (Fin n → Fin n → ℝ))) = partCLM1 b t := by
    ext H
    simp [partCLM1]
  rw [hderiv] at hcomp
  exact hcomp

private theorem partCLM2_apply (b : Fin n → Fin n → ℝ) (t τ : ℝ) :
    partCLM2 b t τ = adjTrace b t * τ := by
  simp [partCLM2, smul_eq_mul]

private theorem hasFDerivAt_part2 (b : Fin n → Fin n → ℝ) (t : ℝ) :
    HasFDerivAt (fun t => eigFun b t) (partCLM2 b t) t := by
  have hline : HasFDerivAt (fun t : ℝ => lineMat b t) scalarCLM t :=
    scalarCLM.hasFDerivAt.sub_const _
  have hcomp := HasFDerivAt.comp (x := t) (hasFDerivAt_det (lineMat b t)) hline
  have hderiv : (jacobiCLM (Matrix.of (lineMat b t))).comp scalarCLM =
      partCLM2 b t := by
    apply ContinuousLinearMap.ext
    intro τ
    simp only [ContinuousLinearMap.comp_apply, jacobiCLM_apply, partCLM2_apply,
      scalarCLM_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      ite_true, ← Finset.mul_sum, adjTrace, mul_comm]
  rw [hderiv] at hcomp
  exact hcomp

private theorem continuous_adjugate_entry (l k : Fin n) :
    Continuous (fun M : Fin n → Fin n → ℝ =>
      Matrix.adjugate (Matrix.of M) l k) :=
  ((Continuous.matrixOf continuous_id).matrix_adjugate).matrix_elem l k

private theorem continuous_lineMat :
    Continuous (fun bt : (Fin n → Fin n → ℝ) × ℝ => lineMat bt.1 bt.2) :=
  Continuous.sub (scalarCLM.continuous.comp continuous_snd) continuous_fst

private theorem continuous_adjTrace :
    Continuous (fun bt : (Fin n → Fin n → ℝ) × ℝ => adjTrace bt.1 bt.2) := by
  simp only [adjTrace]
  apply continuous_finsetSum _ (fun k _ => ?_)
  exact (continuous_adjugate_entry k k).comp continuous_lineMat

private theorem continuous_partCLM1 : Continuous (↿partCLM1 :
    ((Fin n → Fin n → ℝ) × ℝ) → ((Fin n → Fin n → ℝ) →L[ℝ] ℝ)) := by
  have hfun : (↿partCLM1 : ((Fin n → Fin n → ℝ) × ℝ) →
      ((Fin n → Fin n → ℝ) →L[ℝ] ℝ)) = fun bt : (Fin n → Fin n → ℝ) × ℝ =>
      -∑ k, ∑ l, Matrix.adjugate (Matrix.of (lineMat bt.1 bt.2)) l k •
        (((ContinuousLinearMap.proj l : (Fin n → ℝ) →L[ℝ] ℝ) ∘L
          (ContinuousLinearMap.proj k :
            (Fin n → Fin n → ℝ) →L[ℝ] (Fin n → ℝ)))) := by
    funext ⟨b, t⟩
    rfl
  rw [hfun]
  apply Continuous.neg
  apply continuous_finsetSum _ (fun k _ => ?_)
  apply continuous_finsetSum _ (fun l _ => ?_)
  have hsmul : (fun a : (Fin n → Fin n → ℝ) × ℝ =>
        Matrix.adjugate (Matrix.of (lineMat a.1 a.2)) l k •
          (((ContinuousLinearMap.proj l : (Fin n → ℝ) →L[ℝ] ℝ) ∘L
            (ContinuousLinearMap.proj k :
              (Fin n → Fin n → ℝ) →L[ℝ] (Fin n → ℝ))))) =
      (fun a : (Fin n → Fin n → ℝ) × ℝ =>
        Matrix.adjugate (Matrix.of (lineMat a.1 a.2)) l k) •
        (fun _ : (Fin n → Fin n → ℝ) × ℝ =>
          ((ContinuousLinearMap.proj l : (Fin n → ℝ) →L[ℝ] ℝ) ∘L
            (ContinuousLinearMap.proj k :
              (Fin n → Fin n → ℝ) →L[ℝ] (Fin n → ℝ)))) := rfl
  rw [hsmul]
  apply Continuous.smul _ continuous_const
  exact (continuous_adjugate_entry l k).comp continuous_lineMat

private theorem continuous_partCLM2 : Continuous (↿partCLM2 :
    ((Fin n → Fin n → ℝ) × ℝ) → (ℝ →L[ℝ] ℝ)) := by
  have hfun : (↿partCLM2 : ((Fin n → Fin n → ℝ) × ℝ) → (ℝ →L[ℝ] ℝ)) =
      fun bt : (Fin n → Fin n → ℝ) × ℝ =>
      adjTrace bt.1 bt.2 • ContinuousLinearMap.id ℝ ℝ := by
    funext ⟨b, t⟩
    rfl
  rw [hfun]
  exact Continuous.smul continuous_adjTrace continuous_const

/-- The right kernel is spanned by `w` when a principal minor is invertible. -/
private theorem mem_span_of_mulVec_eq_zero {m : ℕ}
    (B : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (k : Fin (m + 1))
    (hS : (B.submatrix k.succAbove k.succAbove).det ≠ 0)
    (w : Fin (m + 1) → ℝ) (hw0 : B *ᵥ w = 0) (hw : w ≠ 0)
    (u : Fin (m + 1) → ℝ) (hu0 : B *ᵥ u = 0) : ∃ c : ℝ, u = c • w := by
  classical
  have key : ∀ u : Fin (m + 1) → ℝ, B *ᵥ u = 0 →
      (B.submatrix k.succAbove k.succAbove) *ᵥ (u ∘ k.succAbove) =
        -(u k) • (fun i' => B (k.succAbove i') k) := by
    intro u hu0
    funext i'
    have h0 : (B *ᵥ u) (k.succAbove i') = 0 := by rw [hu0]; rfl
    rw [Matrix.mulVec_apply_eq_sum,
      Fin.sum_univ_succAbove (fun j => B (k.succAbove i') j * u j) k] at h0
    rw [Matrix.mulVec_apply_eq_sum]
    simp only [Matrix.submatrix_apply, Function.comp_apply, Pi.smul_apply,
      smul_eq_mul]
    have hsum : (∑ j', B (k.succAbove i') (k.succAbove j') * u (k.succAbove j')) =
        -(B (k.succAbove i') k * u k) := by linarith [h0]
    rw [hsum]
    ring
  have hwk : w k ≠ 0 := by
    intro hcon
    have hSw : (B.submatrix k.succAbove k.succAbove) *ᵥ (w ∘ k.succAbove) = 0 := by
      rw [key w hw0]
      simp [hcon]
    have hwtilde : w ∘ k.succAbove = 0 :=
      Matrix.eq_zero_of_mulVec_eq_zero hS hSw
    apply hw
    funext j
    by_cases hj : j = k
    · rw [hj]
      exact hcon
    · obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq hj
      exact congrFun hwtilde j'
  have hSu := key u hu0
  have hSw := key w hw0
  set c0 : ℝ := u k / w k with hc0
  have hdiff : (B.submatrix k.succAbove k.succAbove) *ᵥ
      ((u ∘ k.succAbove) - c0 • (w ∘ k.succAbove)) = 0 := by
    have hfield : c0 * w k = u k := div_mul_cancel₀ _ hwk
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, hSu, hSw, smul_smul, mul_neg, hfield,
      sub_self]
  have htilde : (u ∘ k.succAbove) - c0 • (w ∘ k.succAbove) = 0 :=
    Matrix.eq_zero_of_mulVec_eq_zero hS hdiff
  have htilde' : u ∘ k.succAbove = c0 • (w ∘ k.succAbove) := sub_eq_zero.mp htilde
  refine ⟨c0, ?_⟩
  funext j
  by_cases hj : j = k
  · rw [hj]
    change u k = c0 • w k
    rw [hc0, smul_eq_mul, div_mul_cancel₀ _ hwk]
  · obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq hj
    exact congrFun htilde' j'

/-- The left kernel is spanned by `v` when a principal minor is invertible. -/
private theorem mem_span_of_vecMul_eq_zero {m : ℕ}
    (B : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (k : Fin (m + 1))
    (hS : (B.submatrix k.succAbove k.succAbove).det ≠ 0)
    (v : Fin (m + 1) → ℝ) (hv0 : v ᵥ* B = 0) (hv : v ≠ 0)
    (x : Fin (m + 1) → ℝ) (hx0 : x ᵥ* B = 0) : ∃ c : ℝ, x = c • v := by
  have hvec : ∀ x : Fin (m + 1) → ℝ, x ᵥ* B = Bᵀ *ᵥ x := by
    intro x
    funext j
    simp [Matrix.vecMul_apply_eq_sum, Matrix.mulVec_apply_eq_sum,
      Matrix.transpose_apply, mul_comm]
  have hBT : (Bᵀ.submatrix k.succAbove k.succAbove).det ≠ 0 := by
    have hsub : Bᵀ.submatrix k.succAbove k.succAbove =
        (B.submatrix k.succAbove k.succAbove)ᵀ := by
      ext i j
      simp [Matrix.submatrix_apply, Matrix.transpose_apply]
    rw [hsub, Matrix.det_transpose]
    exact hS
  have hv0' : Bᵀ *ᵥ v = 0 := by rw [← hvec]; exact hv0
  have hx0' : Bᵀ *ᵥ x = 0 := by rw [← hvec]; exact hx0
  exact mem_span_of_mulVec_eq_zero Bᵀ k hBT v hv0' hv x hx0'

private theorem lineMat_mulVec_eq_zero {m : ℕ} (a : Fin (m + 1) → Fin (m + 1) → ℝ)
    (lam : ℝ) (w : Fin (m + 1) → ℝ) (hAw : Matrix.of a *ᵥ w = lam • w) :
    Matrix.of (lineMat a lam) *ᵥ w = 0 := by
  rw [of_lineMat, Matrix.sub_mulVec, hAw]
  funext i
  simp [Pi.smul_apply, smul_eq_mul, Pi.sub_apply]

private theorem lineMat_vecMul_eq_zero {m : ℕ} (a : Fin (m + 1) → Fin (m + 1) → ℝ)
    (lam : ℝ) (v : Fin (m + 1) → ℝ) (hvA : v ᵥ* Matrix.of a = lam • v) :
    v ᵥ* Matrix.of (lineMat a lam) = 0 := by
  rw [of_lineMat, Matrix.vecMul_sub, hvA]
  funext j
  simp [Pi.smul_apply, smul_eq_mul, Pi.sub_apply]

/-- The adjugate is rank one: a scalar multiple of `w` outer `v`. -/
private theorem adjugate_eq_smul {m : ℕ} (B : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (k : Fin (m + 1)) (hS : (B.submatrix k.succAbove k.succAbove).det ≠ 0)
    (hdet : B.det = 0)
    (w v : Fin (m + 1) → ℝ) (hw : w ≠ 0) (hv : v ≠ 0)
    (hw0 : B *ᵥ w = 0) (hv0 : v ᵥ* B = 0) :
    ∃ d : ℝ, ∀ i j, B.adjugate i j = d * w i * v j := by
  classical
  have hcol : ∀ j, ∃ c : ℝ, (fun i => B.adjugate i j) = c • w := by
    intro j
    apply mem_span_of_mulVec_eq_zero B k hS w hw0 hw
    funext i
    rw [Matrix.mulVec_apply_eq_sum]
    have hzero : (B * B.adjugate) i j = 0 := by
      rw [Matrix.mul_adjugate, hdet]
      simp
    rw [Matrix.mul_apply] at hzero
    exact hzero
  have hrow : ∀ i, ∃ e : ℝ, (fun j => B.adjugate i j) = e • v := by
    intro i
    apply mem_span_of_vecMul_eq_zero B k hS v hv0 hv
    funext j
    rw [Matrix.vecMul_apply_eq_sum]
    have hzero : (B.adjugate * B) i j = 0 := by
      rw [Matrix.adjugate_mul, hdet]
      simp
    rw [Matrix.mul_apply] at hzero
    exact hzero
  choose cj hcj using hcol
  choose ei hei using hrow
  have h1 : ∀ i j, B.adjugate i j = cj j * w i := by
    intro i j
    have hcon := congrFun (hcj j) i
    simpa [Pi.smul_apply, smul_eq_mul] using hcon
  have h2 : ∀ i j, B.adjugate i j = ei i * v j := by
    intro i j
    have hcon := congrFun (hei i) j
    simpa [Pi.smul_apply, smul_eq_mul] using hcon
  obtain ⟨istar, histar⟩ := Function.ne_iff.mp hw
  refine ⟨ei istar / w istar, fun i j => ?_⟩
  have h3 : cj j * w istar = ei istar * v j := by
    rw [← h1 istar j, h2 istar j]
  have hcj_eq : cj j = ei istar * v j / w istar := by
    rw [eq_div_iff_mul_eq histar]
    exact h3
  rw [h1 i j, hcj_eq]
  ring

/-- **Caswell's sensitivity formula** (Caswell 1978; Magnus 1985, Theorem 2, eq. (17)). Let
`lam` be a simple real eigenvalue of `A = (a_ij)` with nonzero right eigenvector `w`
(`A w = lam w`) and nonzero left eigenvector `v` (`vᵀ A = lam vᵀ`). Then `⟨v, w⟩ ≠ 0`, and
there is a function `Λ` of the entries, with `Λ(A) = lam`, that is differentiable at `A`, whose
value at every matrix near `A` is a root of that matrix's characteristic polynomial, and whose
partial derivative in the entry `a_ij` is `v_i w_j / ⟨v, w⟩`.

Sources: H. Caswell, "A general formula for the sensitivity of population growth rate to changes
in life history parameters", Theor. Popul. Biol. 14 (1978) 215–230,
doi:10.1016/0040-5809(78)90025-4 (restated in H. de Kroon, J. van Groenendael and J. Ehrlén,
"Elasticities: a review of methods and model limitations", Ecology 81 (2000) 607–618);
J. R. Magnus, "On differentiating eigenvalues and eigenvectors", Econometric Theory 1 (1985)
179–191, Theorem 2, eq. (17). -/
public theorem eigenvalue_sensitivity (a : Fin n → Fin n → ℝ) (lam : ℝ)
    (hsimple : IsSimpleEigenvalue a lam) (w v : Fin n → ℝ) (hw : w ≠ 0) (hv : v ≠ 0)
    (hAw : Matrix.of a *ᵥ w = lam • w) (hvA : v ᵥ* Matrix.of a = lam • v) :
    v ⬝ᵥ w ≠ 0 ∧
      ∃ Λ : (Fin n → Fin n → ℝ) → ℝ, Λ a = lam ∧ DifferentiableAt ℝ Λ a ∧
        (∀ᶠ b in 𝓝 a, (Matrix.of b).charpoly.eval (Λ b) = 0) ∧
        ∀ i j, fderiv ℝ Λ a (Pi.single i (Pi.single j (1 : ℝ))) = v i * w j / (v ⬝ᵥ w)
    := by
  by_cases hn0 : n = 0
  · subst hn0
    exact absurd (funext fun i => Fin.elim0 i) hw
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn0
    have hdet : (Matrix.of (lineMat a lam)).det = 0 := by
      rw [of_lineMat, ← eval_charpoly_eq_det]
      exact eval_eq_zero_of_simple hsimple
    have hBw : Matrix.of (lineMat a lam) *ᵥ w = 0 :=
      lineMat_mulVec_eq_zero a lam w hAw
    have hvB : v ᵥ* Matrix.of (lineMat a lam) = 0 :=
      lineMat_vecMul_eq_zero a lam v hvA
    have htrace_eq : adjTrace a lam =
        ((Matrix.of a).charpoly.derivative).eval lam := by
      have hpoly : HasDerivAt (fun t => eigFun a t)
          (((Matrix.of a).charpoly.derivative).eval lam) lam := by
        have h := Polynomial.hasDerivAt ((Matrix.of a).charpoly) lam
        simpa [eigFun_eq_charpoly] using h
      have hjac : HasDerivAt (fun t => eigFun a t) (adjTrace a lam) lam := by
        have h := hasFDerivAt_iff_hasDerivAt.mp (hasFDerivAt_part2 a lam)
        simpa [partCLM2_apply] using h
      rw [← hjac.deriv]
      exact hpoly.deriv
    have hadj_ne0 : adjTrace a lam ≠ 0 := by
      rw [htrace_eq]
      exact deriv_eval_ne_zero_of_simple hsimple
    obtain ⟨k, hk⟩ :
        ∃ k, Matrix.adjugate (Matrix.of (lineMat a lam)) k k ≠ 0 := by
      by_contra hcon
      push Not at hcon
      apply hadj_ne0
      simp [adjTrace, hcon]
    have hminor : ((Matrix.of (lineMat a lam)).submatrix
        k.succAbove k.succAbove).det ≠ 0 := by
      intro hdet0
      apply hk
      have hadj := Matrix.adjugate_fin_succ_eq_det_submatrix
        (Matrix.of (lineMat a lam)) k k
      rw [hadj, hdet0, mul_zero]
    obtain ⟨d, hd⟩ := adjugate_eq_smul (Matrix.of (lineMat a lam)) k hminor
      hdet w v hw hv hBw hvB
    have htrace : adjTrace a lam = d * (v ⬝ᵥ w) := by
      have hterm : ∀ k, Matrix.adjugate (Matrix.of (lineMat a lam)) k k =
          d * (w k * v k) := fun k => by rw [hd k k]; ring
      simp only [adjTrace, hterm, ← Finset.mul_sum]
      congr 1
      change (∑ k, w k * v k) = ∑ i, v i * w i
      apply Finset.sum_congr rfl
      intro k _
      exact mul_comm _ _
    have hdot_ne : v ⬝ᵥ w ≠ 0 := by
      intro hcon
      apply hadj_ne0
      rw [htrace, hcon, mul_zero]
    have hd_ne : d ≠ 0 := by
      intro hcon
      apply hadj_ne0
      rw [htrace, hcon, zero_mul]
    have df1 : ∀ᶠ v in 𝓝 (a, lam),
        HasFDerivAt (eigFun · v.2) (partCLM1 v.1 v.2) v.1 :=
      Filter.Eventually.of_forall (fun v => hasFDerivAt_part1 v.1 v.2)
    have df2 : ∀ᶠ v in 𝓝 (a, lam),
        HasFDerivAt (eigFun v.1 ·) (partCLM2 v.1 v.2) v.2 :=
      Filter.Eventually.of_forall (fun v => hasFDerivAt_part2 v.1 v.2)
    have cf1 : ContinuousAt ↿partCLM1 (a, lam) := continuous_partCLM1.continuousAt
    have cf2 : ContinuousAt ↿partCLM2 (a, lam) := continuous_partCLM2.continuousAt
    have if2 : (partCLM2 a lam).IsInvertible := by
      apply ContinuousLinearMap.IsInvertible.of_inverse
        (g := (adjTrace a lam)⁻¹ • ContinuousLinearMap.id ℝ ℝ)
      · apply ContinuousLinearMap.ext
        intro τ
        simp only [ContinuousLinearMap.comp_apply, partCLM2_apply, smul_apply,
          ContinuousLinearMap.id_apply, smul_eq_mul]
        rw [← mul_assoc, mul_inv_cancel₀ hadj_ne0, one_mul]
      · apply ContinuousLinearMap.ext
        intro τ
        simp only [ContinuousLinearMap.comp_apply, partCLM2_apply, smul_apply,
          ContinuousLinearMap.id_apply, smul_eq_mul]
        rw [← mul_assoc, inv_mul_cancel₀ hadj_ne0, one_mul]
    set Λ : (Fin (m + 1) → Fin (m + 1) → ℝ) → ℝ :=
      implicitFunctionOfBivariate df1 df2 cf1 cf2 if2
    have hΛa : Λ a = lam := by
      have hiff := eventually_apply_eq_iff_implicitFunctionOfBivariate
        df1 df2 cf1 cf2 if2
      exact (Filter.Eventually.self_of_nhds hiff).mp rfl
    have hΛdiff : DifferentiableAt ℝ Λ a :=
      (hasStrictFDerivAt_implicitFunctionOfBivariate df1 df2 cf1 cf2 if2).differentiableAt
    have hΛroot : ∀ᶠ b in 𝓝 a, (Matrix.of b).charpoly.eval (Λ b) = 0 := by
      have hev := eventually_apply_implicitFunctionOfBivariate df1 df2 cf1 cf2 if2
      have h0 : eigFun a lam = 0 := by
        rw [eigFun_eq_charpoly]
        exact eval_eq_zero_of_simple hsimple
      filter_upwards [hev] with b hb
      rw [eigFun_eq_charpoly] at hb
      rw [h0] at hb
      exact hb
    have hΛderiv : ∀ i j, fderiv ℝ Λ a (Pi.single i (Pi.single j (1 : ℝ))) =
        v i * w j / (v ⬝ᵥ w) := by
      intro i j
      have hstrict := hasStrictFDerivAt_implicitFunctionOfBivariate
        df1 df2 cf1 cf2 if2
      have hfderiv : fderiv ℝ Λ a =
          (-(partCLM2 a lam).inverse ∘L partCLM1 a lam) :=
        hstrict.hasFDerivAt.fderiv
      have hf1 : partCLM1 a lam (Pi.single i (Pi.single j (1 : ℝ))) =
          -Matrix.adjugate (Matrix.of (lineMat a lam)) j i := by
        have h1 : partCLM1 a lam (Pi.single i (Pi.single j (1 : ℝ))) =
            -∑ k, ∑ l, ((Pi.single i (Pi.single j (1 : ℝ)) :
              Fin (m + 1) → Fin (m + 1) → ℝ)) k l *
              Matrix.adjugate (Matrix.of (lineMat a lam)) l k := by
          simp [partCLM1, jacobiCLM_apply]
        rw [h1]
        congr 1
        rw [Fintype.sum_eq_single i]
        · have hEi : ((Pi.single i (Pi.single j (1 : ℝ)) :
              Fin (m + 1) → Fin (m + 1) → ℝ)) i = Pi.single j (1 : ℝ) :=
            Pi.single_eq_same _ _
          rw [hEi, Fintype.sum_eq_single j]
          · rw [Pi.single_eq_same, one_mul]
          · intro l hl
            rw [Pi.single_eq_of_ne hl, zero_mul]
        · intro k hk
          have hEk : ((Pi.single i (Pi.single j (1 : ℝ)) :
              Fin (m + 1) → Fin (m + 1) → ℝ)) k = 0 :=
            Pi.single_eq_of_ne hk _
          rw [hEk]
          simp
      have hinv : ∀ y, (partCLM2 a lam).inverse y = y / adjTrace a lam := by
        intro y
        have hval : partCLM2 a lam (y / adjTrace a lam) = y := by
          rw [partCLM2_apply, mul_comm, div_mul_cancel₀ _ hadj_ne0]
        calc (partCLM2 a lam).inverse y
            = (partCLM2 a lam).inverse
              (partCLM2 a lam (y / adjTrace a lam)) := by rw [hval]
          _ = y / adjTrace a lam :=
            ContinuousLinearMap.IsInvertible.inverse_apply_self if2 _
      rw [hfderiv]
      change -((partCLM2 a lam).inverse
          (partCLM1 a lam (Pi.single i (Pi.single j (1 : ℝ))))) = _
      rw [hf1, hinv, hd j i, htrace]
      field_simp
    exact ⟨hdot_ne, Λ, hΛa, hΛdiff, hΛroot, hΛderiv⟩


end WantedExt.Biology.Ecology.EigenvalueSensitivityWanted
