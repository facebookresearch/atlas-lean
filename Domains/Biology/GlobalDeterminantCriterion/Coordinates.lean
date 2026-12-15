/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Biophysics.MultistationarityDegreeCriterion
public import Mathlib.Analysis.Calculus.FDeriv.Linear
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Pi
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.LinearAlgebra.Matrix.Nondegenerate
public import Mathlib.Data.Matrix.Block

/-!
# Coordinates on a conservation class and the determinant of `M(x)`

For a row-reduced conservation matrix `W` with pivots `piv`, the non-pivot coordinates
parametrize the affine space `W x = c`. In these coordinates the species-formation rate gives a
vector field `classField` on `ℝ^s`, `s` the number of non-pivot indices, and `det M(x)` is the
Jacobian determinant of `classField`. A nonzero `det M(x)` makes `x` nondegenerate.

## References

* C. Conradi, E. Feliu, M. Mincheva and C. Wiuf, "Identifying parameter regions for
  multistationarity", PLoS Computational Biology 13 (2017) e1005751, arXiv:1608.03993, main
  text, the definition of `φ_c` and `M(x)` before Theorem 1.
-/

@[expose] public section

noncomputable section

open Matrix Function

namespace WantedExt.Biology.Biophysics.MultistationarityDegreeCriterionWanted

variable {n ℓ d : ℕ}

/-- `i` is a pivot index. -/
abbrev IsPivot (piv : Fin d → Fin n) (i : Fin n) : Prop := ∃ k, piv k = i

/-- The non-pivot indices. -/
abbrev NonPivot (piv : Fin d → Fin n) : Type := {i : Fin n // ¬ IsPivot piv i}

/-- The constant part of `classPoint`: `c k` at the pivot `piv k`, zero elsewhere. -/
def classBase (piv : Fin d → Fin n) (c : Fin d → ℝ) : Fin n → ℝ := fun i => by
  classical
  exact if h : IsPivot piv i then c h.choose else 0

/-- The matrix of the linear part of `classPoint`: row `piv k` is `-W k`, restricted to the
non-pivot columns, and the other rows are the unit rows. -/
def classMat (W : Matrix (Fin d) (Fin n) ℝ) (piv : Fin d → Fin n) :
    Matrix (Fin n) (NonPivot piv) ℝ := fun i j => by
  classical
  exact if h : IsPivot piv i then -W h.choose j else if i = j.1 then 1 else 0

/-- The point of the affine space `W x = c` with non-pivot coordinates `y`. -/
def classPoint (W : Matrix (Fin d) (Fin n) ℝ) (piv : Fin d → Fin n) (c : Fin d → ℝ)
    (y : NonPivot piv → ℝ) : Fin n → ℝ :=
  classBase piv c + classMat W piv *ᵥ y

/-- The species-formation rate on the class `W x = c`, in non-pivot coordinates. -/
def classField (G : ReactionSystem n ℓ) (W : Matrix (Fin d) (Fin n) ℝ) (piv : Fin d → Fin n)
    (c : Fin d → ℝ) (y : NonPivot piv → ℝ) : NonPivot piv → ℝ :=
  fun j => G.f (classPoint W piv c y) j

variable {W : Matrix (Fin d) (Fin n) ℝ} {piv : Fin d → Fin n}

theorem choose_eq_of_injective (hinj : Injective piv) (k : Fin d) (h : IsPivot piv (piv k)) :
    h.choose = k :=
  hinj h.choose_spec

theorem classBase_nonPivot (c : Fin d → ℝ) (j : NonPivot piv) : classBase piv c j = 0 := by
  simp [classBase, j.2]

theorem classBase_piv (hinj : Injective piv) (c : Fin d → ℝ) (k : Fin d) :
    classBase piv c (piv k) = c k := by
  have h : IsPivot piv (piv k) := ⟨k, rfl⟩
  simp only [classBase, h, dite_true, choose_eq_of_injective hinj k h]

theorem classMat_nonPivot (i j : NonPivot piv) :
    classMat W piv i j = if i = j then 1 else 0 := by
  simp [classMat, i.2, Subtype.ext_iff]

theorem classMat_piv (hinj : Injective piv) (k : Fin d) (j : NonPivot piv) :
    classMat W piv (piv k) j = -W k j := by
  have h : IsPivot piv (piv k) := ⟨k, rfl⟩
  simp only [classMat, h, dite_true, choose_eq_of_injective hinj k h]

theorem classPoint_nonPivot (c : Fin d → ℝ) (y : NonPivot piv → ℝ) (j : NonPivot piv) :
    classPoint W piv c y j = y j := by
  simp only [classPoint, Pi.add_apply, classBase_nonPivot, zero_add, mulVec, dotProduct]
  simp [classMat_nonPivot]

theorem classPoint_piv (hinj : Injective piv) (c : Fin d → ℝ) (y : NonPivot piv → ℝ)
    (k : Fin d) : classPoint W piv c y (piv k) = c k - ∑ j : NonPivot piv, W k j * y j := by
  simp only [classPoint, Pi.add_apply, classBase_piv hinj, mulVec, dotProduct,
    classMat_piv hinj, neg_mul, Finset.sum_neg_distrib, sub_eq_add_neg]

/-- A sum over all indices splits into the pivots and the non-pivots. -/
theorem sum_eq_sum_piv_add_sum_nonPivot (hinj : Injective piv) (F : Fin n → ℝ) :
    ∑ i, F i = ∑ k, F (piv k) + ∑ j : NonPivot piv, F j := by
  rw [← Fintype.sum_subtype_add_sum_subtype (IsPivot piv) F]
  congr 1
  let e : Fin d ≃ {x // IsPivot piv x} := Equiv.ofBijective (fun k => ⟨piv k, k, rfl⟩)
    ⟨fun a b h => hinj (congrArg Subtype.val h), fun ⟨_, k, hk⟩ => ⟨k, Subtype.ext hk⟩⟩
  exact (Fintype.sum_equiv e (fun k => F (piv k)) (fun a => F a) (fun k => rfl)).symm

/-- The entries of `W` in the pivot columns form the identity matrix. -/
theorem W_piv {N : Matrix (Fin n) (Fin ℓ) ℝ} (hW : IsRowReducedConservation N W piv)
    (k k' : Fin d) : W k (piv k') = if k = k' then 1 else 0 := by
  split_ifs with h
  · subst h; exact hW.2.2.2.2.1 k
  · exact hW.2.2.2.2.2.2 k' k h

theorem injective_piv {N : Matrix (Fin n) (Fin ℓ) ℝ} (hW : IsRowReducedConservation N W piv) :
    Injective piv :=
  hW.2.2.2.1.injective

/-- `classPoint` lies on the affine space `W x = c`. -/
theorem mulVec_classPoint {N : Matrix (Fin n) (Fin ℓ) ℝ} (hW : IsRowReducedConservation N W piv)
    (c : Fin d → ℝ) (y : NonPivot piv → ℝ) : W *ᵥ classPoint W piv c y = c := by
  have hinj := injective_piv hW
  ext k
  simp only [mulVec, dotProduct]
  rw [sum_eq_sum_piv_add_sum_nonPivot hinj]
  simp only [W_piv hW, classPoint_piv hinj, classPoint_nonPivot, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  ring

/-- A point of the affine space `W x = c` is `classPoint` of its non-pivot coordinates. -/
theorem classPoint_eq {N : Matrix (Fin n) (Fin ℓ) ℝ} (hW : IsRowReducedConservation N W piv)
    {c : Fin d → ℝ} {x : Fin n → ℝ} (hx : W *ᵥ x = c) :
    classPoint W piv c (fun j => x j) = x := by
  have hinj := injective_piv hW
  ext i
  by_cases hi : IsPivot piv i
  · obtain ⟨k, rfl⟩ := hi
    rw [classPoint_piv hinj, ← hx]
    simp only [mulVec, dotProduct]
    rw [sum_eq_sum_piv_add_sum_nonPivot hinj]
    simp only [W_piv hW, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    ring
  · exact classPoint_nonPivot c _ ⟨i, hi⟩

/-- A continuous linear map on `ℝⁿ`, evaluated through the images of the unit vectors. -/
theorem clm_apply_eq_sum {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (L : (ι → ℝ) →L[ℝ] (κ → ℝ)) (w : ι → ℝ) (i : κ) :
    L w i = ∑ m, L (Pi.single m 1) i * w m := by
  conv_lhs => rw [← Finset.univ_sum_single w]
  rw [map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun m _ => ?_
  have : Pi.single m (w m) = w m • (Pi.single m 1 : ι → ℝ) := by
    ext j; simp [Pi.single_apply]
  rw [this, map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]

/-- **A nonzero `det M(x)` makes `x` nondegenerate.** If `W N = 0` and `det M(x) ≠ 0`, then no
nonzero vector of `im N` lies in the kernel of the Jacobian of `f` at `x`.

Source: derived here; the source states the equivalence of the two conditions at equilibria. -/
theorem ReactionSystem.nondegenerate_of_det_M_ne_zero (G : ReactionSystem n ℓ)
    (hWN : W * G.N = 0) (x : Fin n → ℝ) (h : (G.M W piv x).det ≠ 0) : G.Nondegenerate x := by
  classical
  intro u hu
  apply Matrix.eq_zero_of_mulVec_eq_zero h
  ext i
  have key : (G.M W piv x *ᵥ (G.N *ᵥ u)) i = 0 := by
    by_cases hi : ∃ k, piv k = i
    · have hrow : (G.M W piv x) i = W hi.choose := by
        ext j; simp only [ReactionSystem.M, hi, dite_true]
      have := congrFun (congrArg (fun A => A *ᵥ u) hWN) hi.choose
      simp only [← Matrix.mulVec_mulVec, Matrix.zero_mulVec, Pi.zero_apply] at this
      rw [← this]
      simp only [mulVec, hrow]
    · have hrow : (G.M W piv x) i = fun j => fderiv ℝ G.f x (Pi.single j 1) i := by
        ext j; simp only [ReactionSystem.M, hi, dite_false]
      change ∑ j, G.M W piv x i j * (G.N *ᵥ u) j = 0
      rw [hrow]
      dsimp only
      rw [← clm_apply_eq_sum, hu, Pi.zero_apply]
  simpa using key

/-- The Jacobian matrix of `classField` at `y`. -/
def classJac (G : ReactionSystem n ℓ) (W : Matrix (Fin d) (Fin n) ℝ) (piv : Fin d → Fin n)
    (c : Fin d → ℝ) (y : NonPivot piv → ℝ) : Matrix (NonPivot piv) (NonPivot piv) ℝ :=
  fun i j => fderiv ℝ (classField G W piv c) y (Pi.single j 1) i

/-- The species-formation rate of an admissible system is `C¹`. -/
theorem ReactionSystem.contDiff_f {G : ReactionSystem n ℓ} (hG : G.Admissible) :
    ContDiff ℝ 1 G.f := by
  have : G.f = fun x => (Matrix.mulVecLin G.N).toContinuousLinearMap (G.v x) := rfl
  rw [this]
  exact (ContinuousLinearMap.contDiff _).comp hG.1

/-- The linear part of `classPoint`, as a continuous linear map. -/
def classLin (W : Matrix (Fin d) (Fin n) ℝ) (piv : Fin d → Fin n) :
    (NonPivot piv → ℝ) →L[ℝ] (Fin n → ℝ) :=
  LinearMap.toContinuousLinearMap (Matrix.mulVecLin (classMat W piv))

theorem hasFDerivAt_classPoint (c : Fin d → ℝ) (y : NonPivot piv → ℝ) :
    HasFDerivAt (classPoint W piv c) (classLin W piv) y :=
  ((classLin W piv).hasFDerivAt (x := y)).const_add (classBase piv c)

/-- Restriction of a vector of `ℝⁿ` to the non-pivot coordinates. -/
def restrictNonPivot (piv : Fin d → Fin n) : (Fin n → ℝ) →L[ℝ] (NonPivot piv → ℝ) :=
  ContinuousLinearMap.pi fun j : NonPivot piv =>
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) j.1

theorem hasFDerivAt_classField {G : ReactionSystem n ℓ} {c : Fin d → ℝ} {y : NonPivot piv → ℝ}
    (hf : DifferentiableAt ℝ G.f (classPoint W piv c y)) :
    HasFDerivAt (classField G W piv c)
      ((restrictNonPivot piv).comp ((fderiv ℝ G.f (classPoint W piv c y)).comp (classLin W piv)))
      y :=
  (restrictNonPivot piv).hasFDerivAt.comp y (hf.hasFDerivAt.comp y (hasFDerivAt_classPoint c y))

theorem classJac_apply {G : ReactionSystem n ℓ} {c : Fin d → ℝ} {y : NonPivot piv → ℝ}
    (hf : DifferentiableAt ℝ G.f (classPoint W piv c y)) (i j : NonPivot piv) :
    classJac G W piv c y i j =
      fderiv ℝ G.f (classPoint W piv c y) (fun m => classMat W piv m j) i := by
  classical
  simp only [classJac, (hasFDerivAt_classField hf).fderiv]
  simp only [ContinuousLinearMap.comp_apply, restrictNonPivot, ContinuousLinearMap.pi_apply,
    ContinuousLinearMap.proj_apply, classLin, LinearMap.coe_toContinuousLinearMap',
    Matrix.mulVecLin_apply]
  rw [Matrix.mulVec_single_one]
  rfl

/-- `W` annihilates the columns of `classMat`. -/
theorem W_mul_classMat {N : Matrix (Fin n) (Fin ℓ) ℝ} (hW : IsRowReducedConservation N W piv) :
    W * classMat W piv = 0 := by
  have hinj := injective_piv hW
  ext k j
  simp only [Matrix.mul_apply, Matrix.zero_apply]
  rw [sum_eq_sum_piv_add_sum_nonPivot hinj]
  simp only [W_piv hW, classMat_piv hinj, classMat_nonPivot, ite_mul, one_mul, zero_mul,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

/-- The column operations that clear the pivot rows of `M(x)`: column `piv k` is the unit column
and column `j`, for a non-pivot `j`, is column `j` of `classMat`. -/
def colOps (W : Matrix (Fin d) (Fin n) ℝ) (piv : Fin d → Fin n) : Matrix (Fin n) (Fin n) ℝ :=
  fun i l => by
    classical
    exact if hl : IsPivot piv l then (if i = l then 1 else 0) else classMat W piv i ⟨l, hl⟩

theorem colOps_of_isPivot {i l : Fin n} (hl : IsPivot piv l) :
    colOps W piv i l = if i = l then 1 else 0 := by
  unfold colOps; rw [dite_eq_left_iff.mpr (fun h => absurd hl h)]

theorem colOps_of_not_isPivot {i l : Fin n} (hl : ¬ IsPivot piv l) :
    colOps W piv i l = classMat W piv i ⟨l, hl⟩ := by
  simp [colOps, hl]

theorem det_colOps : (colOps W piv).det = 1 := by
  classical
  let e := (Equiv.sumCompl (IsPivot piv)).symm
  rw [← Matrix.det_reindex_self e]
  have h : reindex e e (colOps W piv) =
      fromBlocks 1 (toBlocks₁₂ (reindex e e (colOps W piv))) 0 1 := by
    ext (a | a) (b | b)
    · simp only [e, reindex_apply, submatrix_apply, Equiv.symm_symm, Equiv.sumCompl_apply_inl,
        fromBlocks_apply₁₁, Matrix.one_apply]
      rw [colOps_of_isPivot b.2]
      by_cases hab : a = b
      · simp [hab]
      · have : (a : Fin n) ≠ b := fun h => hab (Subtype.ext h)
        simp [hab, this]
    · rfl
    · have hab : (a : Fin n) ≠ b := fun h => a.2 (h ▸ b.2)
      simp only [e, reindex_apply, submatrix_apply, Equiv.symm_symm, Equiv.sumCompl_apply_inl,
        Equiv.sumCompl_apply_inr, fromBlocks_apply₂₁, Matrix.zero_apply]
      rw [colOps_of_isPivot b.2]
      simp [hab]
    · simp only [e, reindex_apply, submatrix_apply, Equiv.symm_symm, Equiv.sumCompl_apply_inr,
        fromBlocks_apply₂₂]
      rw [colOps_of_not_isPivot b.2, classMat_nonPivot, Matrix.one_apply]
  rw [h, det_fromBlocks_zero₂₁, det_one, det_one, mul_one]

/-- **`det M(x)` is the Jacobian determinant of the system on the class.** At the point `x` of the
affine space `W x = c` with non-pivot coordinates `y`, where `f` is differentiable, `det M(x)`
equals the determinant of the Jacobian matrix of `classField` at `y`.

Source: derived here; the source defines `M(x)` as the Jacobian matrix of `φ_c`. -/
theorem det_M_classPoint {N : Matrix (Fin n) (Fin ℓ) ℝ} {G : ReactionSystem n ℓ}
    (hW : IsRowReducedConservation N W piv) {c : Fin d → ℝ} {y : NonPivot piv → ℝ}
    (hf : DifferentiableAt ℝ G.f (classPoint W piv c y)) :
    (G.M W piv (classPoint W piv c y)).det = (classJac G W piv c y).det := by
  classical
  have hinj := injective_piv hW
  set x := classPoint W piv c y with hx
  have h1 : (G.M W piv x * colOps W piv).det = (G.M W piv x).det := by
    rw [det_mul, det_colOps, mul_one]
  rw [← h1]
  let e := (Equiv.sumCompl (IsPivot piv)).symm
  rw [← Matrix.det_reindex_self e]
  have hrowP : ∀ a : {i // IsPivot piv i}, G.M W piv x a = W a.2.choose := by
    intro a; ext j; simp only [ReactionSystem.M, a.2, dite_true]
  have hrowN : ∀ a : NonPivot piv,
      G.M W piv x a = fun j => fderiv ℝ G.f x (Pi.single j 1) a := by
    intro a; ext j; simp only [ReactionSystem.M, a.2, dite_false]
  have h : reindex e e (G.M W piv x * colOps W piv) =
      fromBlocks 1 0 (toBlocks₂₁ (reindex e e (G.M W piv x * colOps W piv)))
        (classJac G W piv c y) := by
    ext (a | a) (b | b)
    · simp only [e, reindex_apply, submatrix_apply, Equiv.symm_symm, Equiv.sumCompl_apply_inl,
        fromBlocks_apply₁₁, Matrix.mul_apply, colOps_of_isPivot b.2, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true, hrowP]
      obtain ⟨ka, hka⟩ := a.2
      obtain ⟨kb, hkb⟩ := b.2
      have : a.2.choose = ka := hinj (a.2.choose_spec.trans hka.symm)
      rw [this, ← hkb, W_piv hW, Matrix.one_apply]
      by_cases hab : ka = kb
      · have : a = b := Subtype.ext (hka.symm.trans (hab ▸ hkb))
        simp [hab, this]
      · have : a ≠ b := fun h => hab (hinj (by rw [hka, hkb, h]))
        simp [hab, this]
    · simp only [e, reindex_apply, submatrix_apply, Equiv.symm_symm, Equiv.sumCompl_apply_inl,
        Equiv.sumCompl_apply_inr, fromBlocks_apply₁₂, Matrix.zero_apply, Matrix.mul_apply,
        colOps_of_not_isPivot b.2, hrowP]
      exact congrFun (congrFun (W_mul_classMat hW) a.2.choose) b
    · rfl
    · simp only [e, reindex_apply, submatrix_apply, Equiv.symm_symm, Equiv.sumCompl_apply_inr,
        fromBlocks_apply₂₂, Matrix.mul_apply, colOps_of_not_isPivot b.2, hrowN]
      rw [classJac_apply hf, ← clm_apply_eq_sum]
  rw [h, det_fromBlocks_zero₁₂, det_one, one_mul]

end WantedExt.Biology.Biophysics.MultistationarityDegreeCriterionWanted
