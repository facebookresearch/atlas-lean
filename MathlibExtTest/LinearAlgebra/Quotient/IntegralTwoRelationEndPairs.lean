/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Quotient.FiniteMatrixRelationTensorPresentation
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum

/-!
# Original integral two-relation presentation and ordered End pairs

The actual matrix relation diag(8,4) presents an original finite coefficient
quotient of Z^2. The upper coefficient matrix has entry2 and relation matrix
entry1; the lower coefficient matrix has entry1 and relation matrix entry2.
Their actual squares with diag(8,4) give original relation End pairs.

Both pairs are square-zero, but their ordered coefficient products act
differently on the original coordinate generators. All matrix maps and
relation equations are actual native linear maps, not desired quotient outcomes.

Source: derived here.
-/

@[expose] public noncomputable section

open scoped Matrix
open MathlibExt.FiniteRelationCoefficient

namespace MathlibExtTest.IntegralTwoRelationEndPairs

/-- **The original finite free coefficient module has two integer coordinates.**
The module is \(V=\mathbb Z^2\), with actual coordinate index \(\operatorname{Fin}(2)\).

Source: derived here. -/
abbrev V := Fin 2 → ℤ

/-- **The original finite relation matrix is diag(8,4).**
The actual matrix is \(A=\left(\begin{smallmatrix}8&0\\0&4\end{smallmatrix}\right)\).

Source: derived here. -/
def relationMatrix : Matrix (Fin 2) (Fin 2) ℤ := !![8,0;0,4]

/-- **The original actual relation map is the native integral matrix map.**
The map \(A_\ell:V\to V\) sends \((x,y)\) to \((8x,4y)\).

**Context.** The actual finite matrix and both original finite free
relation/generator modules are retained by native Matrix.toLin'.

Source: derived here. -/
abbrev A : V →ₗ[ℤ] V := matrixRelation relationMatrix

/-- **The original upper coefficient matrix has the actual entry two.**
The matrix is \(b=\left(\begin{smallmatrix}0&2\\0&0\end{smallmatrix}\right)\).

Source: derived here. -/
def upperCoefficient : Matrix (Fin 2) (Fin 2) ℤ := !![0,2;0,0]

/-- **The original upper relation matrix has the actual entry one.**
The matrix is \(d=\left(\begin{smallmatrix}0&1\\0&0\end{smallmatrix}\right)\).

Source: derived here. -/
def upperRelation : Matrix (Fin 2) (Fin 2) ℤ := !![0,1;0,0]

/-- **The original lower coefficient matrix has the actual entry one.**
The matrix is \(c=\left(\begin{smallmatrix}0&0\\1&0\end{smallmatrix}\right)\).

Source: derived here. -/
def lowerCoefficient : Matrix (Fin 2) (Fin 2) ℤ := !![0,0;1,0]

/-- **The original lower relation matrix has the actual entry two.**
The matrix is \(e=\left(\begin{smallmatrix}0&0\\2&0\end{smallmatrix}\right)\).

Source: derived here. -/
def lowerRelation : Matrix (Fin 2) (Fin 2) ℤ := !![0,0;2,0]

/-- **The actual upper matrices give an original relation End pair.**
The pair \(x=(b,d)\) satisfies the actual matrix equation \(bA=Ad\).

**Context.** The concrete integral matrices verify the original
relation square, and native matrix multiplication retains the linear composition order.

Source: derived here. -/
def upperPair : relationEndPairs A :=
  ⟨(upperCoefficient.toLin',upperRelation.toLin'), by
    change upperCoefficient.toLin'.comp relationMatrix.toLin' =
      relationMatrix.toLin'.comp upperRelation.toLin'
    rw [← Matrix.toLin'_mul, ← Matrix.toLin'_mul]
    exact congrArg Matrix.toLin' (by decide : upperCoefficient * relationMatrix =
      relationMatrix * upperRelation)⟩

/-- **The actual lower matrices give an original relation End pair.**
The pair \(y=(c,e)\) satisfies the actual matrix equation \(cA=Ae\).

**Context.** The integral relation entries make the original square
true before quotienting, without a desired coefficient action being assumed.

Source: derived here. -/
def lowerPair : relationEndPairs A :=
  ⟨(lowerCoefficient.toLin',lowerRelation.toLin'), by
    change lowerCoefficient.toLin'.comp relationMatrix.toLin' =
      relationMatrix.toLin'.comp lowerRelation.toLin'
    rw [← Matrix.toLin'_mul, ← Matrix.toLin'_mul]
    exact congrArg Matrix.toLin' (by decide : lowerCoefficient * relationMatrix =
      relationMatrix * lowerRelation)⟩

/-- **The original first coordinate generator is explicit.**
The vector is \(g_0=(1,0)\in V\).

Source: derived here. -/
def gen0 : V := ![1,0]

/-- **The original second coordinate generator is explicit.**
The vector is \(g_1=(0,1)\in V\).

Source: derived here. -/
def gen1 : V := ![0,1]

/-- **The actual upper coefficient sends the original second generator to twice the first.**
One has \(b(g_1)=2g_0\).

**Context.** The native linear coefficient map is the original
matrix with upper entry two, on the actual coordinate generator.

Source: derived here. -/
theorem upper_gen1 : coefficientEnd upperPair gen1 = (2 : ℤ) • gen0 := by
  funext i
  fin_cases i <;> norm_num [coefficientEnd,upperPair,upperCoefficient,gen0,gen1,
    Matrix.toLin'_apply,Matrix.mulVec,dotProduct,Fin.sum_univ_two]

/-- **The actual lower coefficient sends the original first generator to the second.**
One has \(c(g_0)=g_1\).

Source: derived here. -/
theorem lower_gen0 : coefficientEnd lowerPair gen0 = gen1 := by
  funext i
  fin_cases i <;> norm_num [coefficientEnd,lowerPair,lowerCoefficient,gen0,gen1,
    Matrix.toLin'_apply,Matrix.mulVec,dotProduct,Fin.sum_univ_two]

/-- **The actual upper coefficient kills the original first generator.**
One has \(b(g_0)=0\).

Source: derived here. -/
theorem upper_gen0 : coefficientEnd upperPair gen0 = 0 := by
  funext i
  fin_cases i <;> norm_num [coefficientEnd,upperPair,upperCoefficient,gen0,
    Matrix.toLin'_apply,Matrix.mulVec,dotProduct,Fin.sum_univ_two]

/-- **The actual upper relation End pair is square-zero.**
One has \(x^2=0\) in the original relation-pair subring.

**Context.** Both original upper matrices are square-zero, and
native matrix power preserves the actual coefficient/relation End powers.

Source: derived here. -/
theorem upperPair_sq_zero : upperPair ^ 2 = 0 := by
  apply Subtype.ext
  apply Prod.ext
  · change upperCoefficient.toLin' ^ 2 = 0
    simpa only [Matrix.toLin'_pow,map_zero] using
      congrArg Matrix.toLin' (by decide : upperCoefficient ^ 2 = 0)
  · change upperRelation.toLin' ^ 2 = 0
    simpa only [Matrix.toLin'_pow,map_zero] using
      congrArg Matrix.toLin' (by decide : upperRelation ^ 2 = 0)

/-- **The actual lower relation End pair is square-zero.**
One has \(y^2=0\) in the original relation-pair subring.

**Context.** The original lower coefficient and relation matrices
are both square-zero before any quotient or tensor comparison.

Source: derived here. -/
theorem lowerPair_sq_zero : lowerPair ^ 2 = 0 := by
  apply Subtype.ext
  apply Prod.ext
  · change lowerCoefficient.toLin' ^ 2 = 0
    simpa only [Matrix.toLin'_pow,map_zero] using
      congrArg Matrix.toLin' (by decide : lowerCoefficient ^ 2 = 0)
  · change lowerRelation.toLin' ^ 2 = 0
    simpa only [Matrix.toLin'_pow,map_zero] using
      congrArg Matrix.toLin' (by decide : lowerRelation ^ 2 = 0)

/-- **The original integral two-relation matrix map is injective.**
The actual relation map \((x,y)\mapsto(8x,4y)\) is injective on \(\mathbb Z^2\).

**Context.** The two original nonzero integer coefficients cancel
coordinatewise, before any tensor or quotient action is considered.

Source: derived here. -/
theorem original_A_injective : Function.Injective A := by
  intro v w h
  funext i
  fin_cases i
  · have h0 := congrFun h 0
    have h0' : (8 : ℤ) * v 0 = 8 * w 0 := by
      simpa [A,matrixRelation,relationMatrix,Matrix.toLin'_apply,Matrix.mulVec,
        dotProduct,Fin.sum_univ_two] using h0
    exact mul_left_cancel₀ (by decide : (8 : ℤ) ≠ 0) h0'
  · have h1 := congrFun h 1
    have h1' : (4 : ℤ) * v 1 = 4 * w 1 := by
      simpa [A,matrixRelation,relationMatrix,Matrix.toLin'_apply,Matrix.mulVec,
        dotProduct,Fin.sum_univ_two] using h1
    exact mul_left_cancel₀ (by decide : (4 : ℤ) ≠ 0) h1'

end MathlibExtTest.IntegralTwoRelationEndPairs
