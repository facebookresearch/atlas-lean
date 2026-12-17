/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.ZMod.Basic

/-!
# Right-multiplication fixed points over a noncommutative matrix ring

Let $R=M_2(\mathbf F_2)$ and $T=E_{12}$. The matrix $U=1+T$ satisfies
$U^2=1$. Right multiplication $S(X)=XU$ is linear on the left regular
$R$-module, and its actual fixed submodule is $\ker(X\mapsto XT)$.
This submodule contains the nonzero matrix $T$, excludes $E_{11}$, and
the nonzero coefficient map $\beta(X)=XT$ commutes with $S$.

Source: derived here.
-/

@[expose] public section

namespace NoncommMatrixRightInvolution

/-- **The noncommutative coefficient ring.** Let
$R=M_2(\mathbf F_2)$ with matrix multiplication and its left regular module.

Source: derived here. -/
abbrev R := Matrix (Fin 2) (Fin 2) (ZMod 2)

/-- **The upper matrix unit.** The matrix $T=E_{12}$ has its sole nonzero
entry in row $0$, column $1$.

Source: derived here. -/
def T : R := fun i j => if i = 0 ∧ j = 1 then 1 else 0

/-- **The first diagonal matrix unit.** The matrix $P=E_{11}$ has its sole
nonzero entry in row $0$, column $0$.

Source: derived here. -/
def P : R := fun i j => if i = 0 ∧ j = 0 then 1 else 0

/-- **The transvection matrix.** Set $U=1+E_{12}$ in $M_2(\mathbf F_2)$.

Source: derived here. -/
def U : R := 1 + T

/-- **The upper matrix unit is a nonzero square-zero operator.** In $R$,
$T^2=0$ and $T\ne0$.

Source: derived here. -/
lemma T_square_zero_and_nonzero : T * T = 0 ∧ T ≠ 0 := by decide

/-- **The transvection is an involution.** In $R$, $U^2=1$.

Source: derived here. -/
lemma U_square : U * U = 1 := by decide

/-- **The transvection commutes with its nilpotent part.** The original
matrices satisfy $UT=T$ and $TU=T$.

Source: derived here. -/
lemma U_T_and_T_U : U * T = T ∧ T * U = T := by decide

/-- **The matrix ring is noncommutative.** Its original matrix units satisfy
$PT=T$ and $TP=0$, and $T$ is nonzero.

Source: derived here. -/
lemma matrix_noncommutative_witness : P * T = T ∧ T * P = 0 ∧ P * T ≠ T * P := by
  decide

/-- **Right multiplication is linear on the left regular module.** For
$A\in R$, the map $r_A:R\to R$, $X\mapsto XA$, satisfies
$r_A(rX)=r\,r_A(X)$ without commutativity of $R$.

Source: derived here. -/
def rightMul (A : R) : R →ₗ[R] R where
  toFun X := X * A
  map_add' X Y := add_mul X Y A
  map_smul' r X := mul_assoc r X A

/-- **Right-multiplication composition reverses matrix order.** For
$A,B\in R$, $r_A\circ r_B=r_{BA}$.

Source: derived here. -/
lemma rightMul_comp (A B : R) : (rightMul A).comp (rightMul B) = rightMul (B * A) := by
  apply LinearMap.ext
  intro X
  exact mul_assoc X B A

/-- **The transvection defines a linear involution.** On the original left
$R$-module, $S=r_U$ satisfies $S\circ S=\operatorname{id}_R$.

Source: derived here. -/
lemma rightMul_U_involution : (rightMul U).comp (rightMul U) = LinearMap.id := by
  rw [rightMul_comp, U_square]
  apply LinearMap.ext
  intro X
  exact mul_one X

/-- **The actual fixed submodule is a native kernel.** Put
$E=\ker(r_T)\subseteq R$ using the original coefficient map $r_T(X)=XT$.

Source: derived here. -/
def E : Submodule R R := LinearMap.ker (rightMul T)

/-- **Kernel membership is exactly the involution fixed-point condition.**
For $X\in R$, $X\in E$ if and only if $S(X)=X$.

Source: derived here. -/
lemma mem_E_iff_fixed (X : R) : X ∈ E ↔ rightMul U X = X := by
  constructor
  · intro h
    change X * T = 0 at h
    change X * (1 + T) = X
    rw [mul_add, mul_one, h, add_zero]
  · intro h
    change X * T = 0
    have hh : X + X * T = X + 0 := by
      simpa only [rightMul, U, mul_add, mul_one, add_zero] using h
    exact add_left_cancel hh

/-- **The fixed submodule is nonzero and proper.** The original vectors
satisfy $T\in E$, $T\ne0$, and $P\notin E$.

Source: derived here. -/
lemma fixed_submodule_nonzero_and_proper : T ∈ E ∧ T ≠ 0 ∧ P ∉ E := by
  change T * T = 0 ∧ T ≠ 0 ∧ ¬ P * T = 0
  decide

/-- **The coefficient operator commutes with the group involution.** For
$\beta=r_T$ and $S=r_U$, $S\circ\beta=\beta\circ S$ on the original module.

Source: derived here. -/
lemma coefficient_involution_square :
    (rightMul U).comp (rightMul T) = (rightMul T).comp (rightMul U) := by
  rw [rightMul_comp, rightMul_comp, U_T_and_T_U.1, U_T_and_T_U.2]

/-- **The coefficient map is nonzero and kills a genuine fixed vector.**
The original values are $\beta(1)=T\ne0$ and $\beta(T)=0$.

Source: derived here. -/
lemma coefficient_values : rightMul T 1 = T ∧ T ≠ 0 ∧ rightMul T T = 0 := by
  change 1 * T = T ∧ T ≠ 0 ∧ T * T = 0
  decide

end NoncommMatrixRightInvolution
