/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ShortComplex.PreadditiveSplitSequenceExactCoefficientKernels
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Fin.VecNotation
public meta import Mathlib.Tactic.FinCases

/-!
# Actual split kernel diagrams over a noncommutative integral matrix ring

Let R=M₂(ℤ). On left R-modules, the original split row R→R×R→R uses
first inclusion and second projection. Its actual retraction and section give
coherent source splitting over any source category. A right multiplication
coefficient on the original left module is R-linear even though R is noncommutative.
Two off-diagonal matrix coefficients have different ordered products; original
row and split-kernel data retain this order without a commutative-ring hypothesis.

Source: derived here.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.ShortComplex

namespace MathlibExtTest.MatrixRingSplitCoefficientKernel

/-- **The original coefficient ring is the noncommutative integral two-by-two matrix ring.**
Use R=Matrix(Fin2)(Fin2)ℤ with native multiplication. No commutative-ring
instance is assumed by the original left-module or general preadditive
split-kernel coefficient API.

Source: derived here.
-/
abbrev R := Matrix (Fin 2) (Fin 2) ℤ

/-- **The original first map includes the first left-module coordinate.**
For x∈R, f(x)=(x,0) in R×R. Native coordinatewise addition and left
scalar multiplication give R-linearity, preserving the original noncommutative
coefficient ring and actual module action order.

Source: derived here.
-/
def f : R →ₗ[R] R × R where
  toFun x := (x,0)
  map_add' _ _ := rfl
  map_smul' _ _ := by simp

/-- **The original last map reads the second left-module coordinate.**
For (x,y)∈R×R, g(x,y)=y. Native linearity over arbitrary Ring R
retains original matrix order and requires no commutative coefficient hypothesis.

Source: derived here.
-/
def g : R × R →ₗ[R] R := LinearMap.snd R R R

/-- **The original first retraction reads the first left-module coordinate.**
For (x,y), r(x,y)=x. This is the actual native first coordinate linear map
on the original left R-module, with no expected kernel or projector model.

Source: derived here.
-/
def r : R × R →ₗ[R] R := LinearMap.fst R R R

/-- **The original last section inserts the second left-module coordinate.**
For y∈R, s(y)=(0,y). It is R-linear by the original left module action
and retains actual matrix coefficient order, without an expected direct-sum
isomorphism or splitting outcome supplied as data.

Source: derived here.
-/
def s : R →ₗ[R] R × R where
  toFun y := (0,y)
  map_add' _ _ := rfl
  map_smul' _ _ := by simp

/-- **The original matrix-module row is a native short complex.**
Use ofHom f,ofHom g and the actual equation g(fx)=0. Its three original
left R-modules are retained, with no assumed exactness or comparison-isomorphism
field and no commutative scalar-ring premise.

Source: derived here.
-/
abbrev S : ShortComplex (ModuleCat.{0} R) :=
  ShortComplex.mk (ModuleCat.ofHom f) (ModuleCat.ofHom g) (by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    rfl)

/-- **The actual original matrix-module row has a native coordinate splitting.**
The actual r,s satisfy f;r=id, s;g=id and r;f+g;s=id componentwise
on R×R. Native Splitting therefore applies to the original left modules
without a commutative coefficient or expected kernel/decomposition premise.

Source: derived here.
-/
def originalSplitting : S.Splitting where
  r := ModuleCat.ofHom r
  s := ModuleCat.ofHom s
  f_r := by apply ModuleCat.hom_ext; apply LinearMap.ext; intro x; rfl
  s_g := by apply ModuleCat.hom_ext; apply LinearMap.ext; intro x; rfl
  id := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    cases x
    rfl

/-- **Right multiplication is an actual left-R-linear coefficient endomorphism.**
For a∈R, uₐ(x)=x*a. Associativity gives uₐ(b*x)=b*uₐ(x), so this
is left-R-linear without CommRing R. Its original right coefficient action
retains multiplication order and does not use an expected End-map factory.

Source: derived here.
-/
def rightCoefficient (a : R) : R →ₗ[R] R where
  toFun x := x * a
  map_add' x y := add_mul x y a
  map_smul' b x := mul_assoc b x a

/-- **Original right-coefficient composition has the actual ordered matrix product.**
For a,b∈R, u_b∘u_a(x)=(x*a)*b=x*(a*b). The original order is a*b;
no commuting coefficient or expected ring-action transport assumption is supplied.

Source: derived here.
-/
theorem rightCoefficient_comp (a b : R) :
    (rightCoefficient b).comp (rightCoefficient a) = rightCoefficient (a * b) := by
  apply LinearMap.ext
  intro x
  exact mul_assoc x a b

/-- **The original off-diagonal first matrix coefficient is E₀₁.**
Let a(i,j)=1 exactly when (i,j)=(0,1), otherwise0. Native matrix data
make the original ordered-product control concrete without a commuting
coefficient or opaque equality outcome premise.

Source: derived here.
-/
def a : R := ![![0,1],![0,0]]

/-- **The original off-diagonal second matrix coefficient is E₁₀.**
Let b(i,j)=1 exactly at(1,0), otherwise0. It is an actual original
matrix coefficient in the same noncommutative ring as a, with no alternative
model or expected product value assumed.

Source: derived here.
-/
def b : R := ![![0,0],![1,0]]

/-- **The actual ordered products of the off-diagonal coefficients differ.**
For a=E₀₁,b=E₁₀, a*b has(0,0)=1 whereas b*a has(0,0)=0.
Evaluating the original native matrices proves a*b≠b*a, retaining the actual
coefficient order rather than assuming scalar centrality or commutation.

Source: derived here.
-/
theorem a_mul_b_ne_b_mul_a : a * b ≠ b * a := by
  intro h
  have h00 := congrArg (fun m : R => m 0 0) h
  have h10 : (a * b) 0 0 = 1 := by decide
  have h01 : (b * a) 0 0 = 0 := by decide
  rw [h10,h01] at h00
  exact (by decide : (1 : ℤ) ≠ 0) h00

/-- **The actual left-linear right coefficients also have distinct ordered composites.**
For the original rightCoefficient a,b, their two native LinearMap.comp orders
are unequal, because evaluation at original matrix identity recovers a*b and
b*a. This noncommutative control coexists with the original coordinate split
kernel row, whose general API assumes only a preadditive category.

Source: derived here.
-/
theorem rightCoefficient_compositions_ne :
    (rightCoefficient b).comp (rightCoefficient a) ≠
      (rightCoefficient a).comp (rightCoefficient b) := by
  intro h
  rw [rightCoefficient_comp, rightCoefficient_comp] at h
  have hab := congrArg (fun u : R →ₗ[R] R => u 1) h
  apply a_mul_b_ne_b_mul_a
  change (1 : R) * (a * b) = 1 * (b * a) at hab
  simpa only [one_mul] using hab

end MathlibExtTest.MatrixRingSplitCoefficientKernel
