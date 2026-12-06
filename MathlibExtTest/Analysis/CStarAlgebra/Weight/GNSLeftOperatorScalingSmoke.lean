/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.CStarAlgebra.Weight.GNSLeftOperator
public import MathlibExt.Analysis.CStarAlgebra.Weight.Scaling
public import Mathlib.Analysis.CStarAlgebra.CStarMatrix
public import Mathlib.Algebra.Order.Module.PositiveLinearMap
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

/-!
# Matrix-trace GNS left action and weight scaling

The weight comes from the positive trace functional on two-by-two complex
C-star matrices, with their existing operator norm. Positivity and
faithfulness are proved on the actual canonical positive cone. The left
action tests use the nonzero off-diagonal vector i E₀₁ and multiplication
by E₁₀; scaling is evaluated through the nonnegative scalar action.
-/

@[expose] public section
noncomputable section

open CStarAlgebra.ScalarWeight
open scoped ComplexOrder NNReal ENNReal Matrix

namespace MathlibExtTest.WeightMatrixTrace

abbrev M := CStarMatrix (Fin 2) (Fin 2) ℂ

def traceLinear : M →ₗ[ℂ] ℂ where
  toFun a := Matrix.trace (CStarMatrix.ofMatrix.symm a)
  map_add' a b := by
    change Matrix.trace (CStarMatrix.ofMatrix.symm a + CStarMatrix.ofMatrix.symm b) = _
    exact Matrix.trace_add _ _
  map_smul' c a := by
    change Matrix.trace (c • CStarMatrix.ofMatrix.symm a) =
      c • Matrix.trace (CStarMatrix.ofMatrix.symm a)
    exact Matrix.trace_smul _ _

theorem trace_positive_definite (a : M) (ha : 0 ≤ a) :
    0 ≤ traceLinear a ∧ ((traceLinear a).re = 0 → a = 0) := by
  rw [StarOrderedRing.nonneg_iff] at ha
  induction ha using AddSubmonoid.closure_induction with
  | mem a ha =>
      obtain ⟨r, rfl⟩ := ha
      have hp : (0 : ℂ) ≤ traceLinear (star r * r) := by
        change (0 : ℂ) ≤ Matrix.trace
          ((CStarMatrix.ofMatrix.symm r)ᴴ * CStarMatrix.ofMatrix.symm r)
        exact (Matrix.posSemidef_conjTranspose_mul_self
          (CStarMatrix.ofMatrix.symm r)).trace_nonneg
      refine ⟨hp, ?_⟩
      intro hreal
      have hzero : Matrix.trace
          ((CStarMatrix.ofMatrix.symm r)ᴴ * CStarMatrix.ofMatrix.symm r) = 0 := by
        apply Complex.ext
        · exact hreal
        · exact (Complex.nonneg_iff.mp hp).2.symm
      have hr : CStarMatrix.ofMatrix.symm r = 0 :=
        Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp hzero
      have hr' : r = 0 := by
        apply CStarMatrix.ext
        intro i j
        exact congrFun (congrFun hr i) j
      simp [hr']
  | zero =>
      constructor
      · simp
      · intro _
        rfl
  | add a b ha hb hpa hpb =>
      constructor
      · simpa only [map_add] using add_nonneg hpa.1 hpb.1
      · intro hzero
        have hrea := (Complex.nonneg_iff.mp hpa.1).1
        have hreb := (Complex.nonneg_iff.mp hpb.1).1
        have hsum : (traceLinear a).re + (traceLinear b).re = 0 := by
          simpa only [map_add, Complex.add_re] using hzero
        have ha0 : (traceLinear a).re = 0 := by linarith
        have hb0 : (traceLinear b).re = 0 := by linarith
        simp [hpa.2 ha0, hpb.2 hb0]

def traceFunctional : M →ₚ[ℂ] ℂ :=
  PositiveLinearMap.mk₀ traceLinear fun a ha => (trace_positive_definite a ha).1

def traceWeight : Weight M where
  value a := ENNReal.ofReal ((traceFunctional (a : M)).re)
  zero_value := by
    change ENNReal.ofReal ((traceFunctional 0).re) = 0
    simp
  add_value a b := by
    change ENNReal.ofReal ((traceFunctional ((a : M) + (b : M))).re) = _
    rw [map_add, Complex.add_re]
    exact ENNReal.ofReal_add
      (Complex.nonneg_iff.mp (traceFunctional.map_nonneg a.property)).1
      (Complex.nonneg_iff.mp (traceFunctional.map_nonneg b.property)).1
  smul_value r a := by
    change ENNReal.ofReal ((traceFunctional ((r : ℝ) • (a : M))).re) = _
    rw [PositiveLinearMap.map_smul_of_tower]
    rw [Complex.smul_re, smul_eq_mul]
    simpa only [ENNReal.ofReal_coe_nnreal] using
      (ENNReal.ofReal_mul (p := (r : ℝ))
        (q := (traceFunctional (a : M)).re) r.property)

theorem traceWeight_faithful (a : PositiveElement M)
    (h : traceWeight.value a = 0) : (a : M) = 0 := by
  have hp := trace_positive_definite (a : M) a.property
  apply hp.2
  change ENNReal.ofReal ((traceLinear (a : M)).re) = 0 at h
  exact le_antisymm (ENNReal.ofReal_eq_zero.mp h) (Complex.nonneg_iff.mp hp.1).1

theorem traceWeight_value_lt_top (a : PositiveElement M) : traceWeight.value a < ⊤ := by
  change ENNReal.ofReal ((traceFunctional (a : M)).re) < ⊤
  exact ENNReal.ofReal_lt_top

def finiteMatrix (a : M) : traceWeight.finiteStarSquareSubalgebra :=
  ⟨a, traceWeight_value_lt_top (leftSquare a), traceWeight_value_lt_top (rightSquare a)⟩

private def offDiagonal : M := CStarMatrix.ofMatrix !![0, Complex.I; 0, 0]
private def reverseUnit : M := CStarMatrix.ofMatrix !![0, 0; 1, 0]
private def diagonalImage : M := CStarMatrix.ofMatrix !![0, 0; 0, Complex.I]

private def v : traceWeight.finiteSquareSubmodule :=
  ⟨offDiagonal, traceWeight_value_lt_top (leftSquare offDiagonal)⟩

private def w : traceWeight.finiteSquareSubmodule :=
  ⟨diagonalImage, traceWeight_value_lt_top (leftSquare diagonalImage)⟩

private theorem v_ne_zero : v ≠ 0 := by
  intro h
  have hentry := congrArg (fun x : traceWeight.finiteSquareSubmodule => (x : M) 0 1) h
  simp [v, offDiagonal] at hentry

private theorem left_action_value : traceWeight.finiteSquareLeftMul reverseUnit v = w := by
  apply Subtype.ext
  apply CStarMatrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Weight.finiteSquareLeftMul_apply, reverseUnit, v, offDiagonal,
      w, diagonalImage, CStarMatrix.mul_apply, Fin.sum_univ_two]

private theorem off_diagonal_weight : traceWeight.value (leftSquare offDiagonal) = 1 := by
  have hvalue : traceFunctional (star offDiagonal * offDiagonal) =
      Matrix.trace ((CStarMatrix.ofMatrix.symm offDiagonal)ᴴ *
        CStarMatrix.ofMatrix.symm offDiagonal) := rfl
  change ENNReal.ofReal ((traceFunctional (star offDiagonal * offDiagonal)).re) = 1
  rw [hvalue]
  norm_num [offDiagonal, Matrix.trace, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Fin.sum_univ_two, Complex.star_def]

-- The completed left action moves a nonzero off-diagonal GNS vector to i E₁₁.
example : traceWeight.gnsMap v ≠ 0 ∧
    traceWeight.gnsLeftMul reverseUnit (traceWeight.gnsMap v) = traceWeight.gnsMap w := by
  constructor
  · intro h
    apply v_ne_zero
    apply traceWeight.gnsMap_injective traceWeight_faithful
    simpa only [map_zero] using h
  · calc
      traceWeight.gnsLeftMul reverseUnit (traceWeight.gnsMap v) =
          traceWeight.gnsMap (traceWeight.finiteSquareLeftMul reverseUnit v) :=
        traceWeight.gnsLeftMul_gnsMap reverseUnit v
      _ = traceWeight.gnsMap w := congrArg traceWeight.gnsMap left_action_value

-- The operator bound is consumed on the same nonzero pre-GNS vector.
example : traceWeight.preGNSLinearEquiv.symm v ≠ 0 ∧
    ‖traceWeight.preGNSLeftMulLinear reverseUnit (traceWeight.preGNSLinearEquiv.symm v)‖ ≤
      ‖reverseUnit‖ * ‖traceWeight.preGNSLinearEquiv.symm v‖ := by
  constructor
  · intro h
    apply v_ne_zero
    calc
      v = traceWeight.preGNSLinearEquiv (traceWeight.preGNSLinearEquiv.symm v) :=
        (traceWeight.preGNSLinearEquiv.apply_symm_apply v).symm
      _ = traceWeight.preGNSLinearEquiv 0 := congrArg traceWeight.preGNSLinearEquiv h
      _ = 0 := map_zero _
  · exact traceWeight.preGNSLeftMulLinear_norm_le reverseUnit _

-- This value uses MulAction NNReal rather than naming Weight.scale.
example (r : NNReal) : (r • traceWeight).value (leftSquare offDiagonal) = (r : ENNReal) := by
  change (r : ENNReal) * traceWeight.value (leftSquare offDiagonal) = (r : ENNReal)
  rw [off_diagonal_weight, mul_one]

example : ((3 : NNReal) • ((2 : NNReal) • traceWeight)).value
    (leftSquare offDiagonal) = 6 := by
  change (3 : ENNReal) * ((2 : ENNReal) * traceWeight.value (leftSquare offDiagonal)) = 6
  rw [off_diagonal_weight]
  norm_num

example : ((0 : NNReal) • traceWeight).value (leftSquare offDiagonal) = 0 := by
  change (0 : ENNReal) * traceWeight.value (leftSquare offDiagonal) = 0
  exact zero_mul _

end MathlibExtTest.WeightMatrixTrace
end
